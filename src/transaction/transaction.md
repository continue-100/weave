# Transaction Cryptography

Weave uses a MimbleWimble-inspired transaction model over the Ristretto group of Curve25519. The whole transaction can be verified by checking that commitments sum to zero (minus fees) and that the accompanying signature proves knowledge of the blinding factors without ever revealing the values.

## 1. ECC Generators

Two generators are used:

- $G$ — the standard Ristretto basepoint (`RISTRETTO_BASEPOINT_POINT`). Used for blinding factors.
- $H$ — a nothing-up-my-sleeve generator, deterministically derived as

$$H = \operatorname{Ristretto}(H_{\operatorname{blake3}}(\texttt{"weave/pedersen/h"}))$$

Since the discrete log of $H$ with respect to $G$ is unknown, $H$ acts as an independent second generator.

Both generators are exposed as `Point::g()` and `Point::h()`.

## 2. Pedersen Commitments

A Pedersen commitment hides a value $v$ using a random blinding factor $r$:

$$\boxed{C(v, r) = r \cdot G + v \cdot H}$$

### Properties

- **Perfectly hiding:** given $C$, no information about $v$ is revealed (without $r$, the commitment is uniformly random).
- **Computationally binding:** a committer cannot open $C$ to a different $(v', r')$ unless they can compute $\log_G H$.
- **Additively homomorphic:** $C(v_1, r_1) + C(v_2, r_2) = C(v_1 + v_2, r_1 + r_2)$.

The `Value` type is a `u128` with checked arithmetic (overflow/underflow detection).

## 3. Schnorr Signatures

Proves knowledge of a private key $x$ for a public key $X = x \cdot G$.

### Construction

Given a message $m$, private key $x$, and a random nonce $k$:

1. Compute the nonce public key: $R = k \cdot G$.
2. Compute the Fiat–Shamir challenge:

   $$e = H_{\operatorname{blake3}}(\texttt{"weave/schnorr"} \;\|\; m)$$

3. Compute the response scalar:

   $$s = k + e \cdot x$$

   The signature is the pair $(s, R)$.

```rust
fn build_schnorr(message, private_key, nonce) -> (s, R)
```

### Verification

Given $m$, a signature $(s, R)$, and a public key $X$:

$$s \cdot G \stackrel{?}{=} R + e \cdot X$$

```rust
fn verify_schnorr(message, (s, R), X) -> Result<()>
```

This is a standard **Schnorr $\Sigma$-protocol** made non-interactive via the Fiat–Shamir heuristic, using blake3 as the random oracle.

The challenge tag `b"weave/schnorr"` domain-separates transaction signatures from any other Schnorr proofs the protocol may use elsewhere.

## 4. Structure

A `Transaction` has three components:

```rust
pub struct Transaction {
    ins:  HashSet<Input>,   // Pedersen commitments to input amounts
    outs: HashSet<Output>,  // (commitment, value) for each output coin
    kernel: Kernel,         // Excess public key + signature + fee
}
```

- **`Input(Point)`** — a Pedersen commitment $C_i$ for a coin being spent.
- **`Output(RevealedPoint)`** — a pair $(C, v)$: the Pedersen commitment $C$ and its value $v$ for a coin being created. Carrying the value alongside the commitment lets recipients know the amount without needing the blinding factor.
- **`Kernel`** — carries the fee, the excess public key (explained below), and a Schnorr signature over the kernel data.

`RevealedPoint` is a convenience type bundling a commitment with its value:

```rust
pub struct RevealedPoint(pub Point, pub Scalar);
```

The first element is the Pedersen commitment $C = r \cdot G + v \cdot H$; the second is the value $v$. This lets recipients verify the amount without discovering the blinding factor $r$.

## 5. Verification

A transaction is verified in two steps.

### 5.1 Balance Equation

Let the fee amount be $f$.

$$\sum C_{\text{outs}} - \sum C_{\text{ins}} - f \cdot H \stackrel{?}{=} X_{\text{excess}}$$

where $X_{\text{excess}}$ is the kernel's `excess` field.

**Why this works:** If every output $C_o = r_o \cdot G + v_o \cdot H$ and every input $C_i = r_i \cdot G + v_i \cdot H$, then the left-hand side expands to:

$$
\begin{aligned}
&\sum (r_o \cdot G + v_o \cdot H) - \sum (r_i \cdot G + v_i \cdot H) - f \cdot H \\
&= \Big(\sum r_o - \sum r_i\Big) \cdot G + \Big(\sum v_o - \sum v_i - f\Big) \cdot H
\end{aligned}
$$

If the values balance ($\sum v_o = \sum v_i - f$), the $H$ term vanishes, leaving:

$$X_{\text{excess}} = \Big(\sum r_o - \sum r_i\Big) \cdot G$$

Thus the kernel excess is a public key whose discrete log is the *net blinding factor* — the sum of all output blinds minus the sum of all input blinds. The prover must know this scalar to produce a valid signature.

Balance is checked by summing only the commitment portion of each output (the $C$ in each $(C, v)$ pair) against the inputs and fee:

```rust
self.outs.sum() - self.ins.sum() - Scalar::from(fee) * Point::h()
    == self.kernel.excess
```

### 5.2 Signature

The kernel carries a Schnorr signature $(s, R)$ over the message:

$$m = \;X_{\text{excess}} \;\|\; R \;\|\; \text{fee} \;\|\; \text{version}\;$$

Verifying $s \cdot G = R + e \cdot X_{\text{excess}}$ proves that the signer knew the discrete log of $X_{\text{excess}}$. Since finding that scalar requires knowing the blinding factors, this signature **binds the blinded amounts to real value sums**.

Without this signature, anyone could forge a transaction by picking an arbitrary $X_{\text{excess}}$ and claiming the values balance.

## 6. Slate

Transactions are constructed interactively between a **Sender** (Alice) and a **Receiver** (Bob) using a `Slate`.

The protocol uses signature aggregation: both parties produce partial signatures over the same challenge, and the final signature is the sum of the two partial signatures.

### Notation

| Symbol | Meaning |
| -------- | --------- |
| $r_s$, $r_r$ | Blinding factors of sender/receiver outputs |
| $k_s$, $k_r$ | Schnorr nonces of sender/receiver |
| $R_s = k_s \cdot G$, $R_r = k_r \cdot G$ | Nonce public keys |
| $X_s = r_s \cdot G$, $X_r = r_r \cdot G$ | Partial excess public keys |
| $X = X_s + X_r$ | Full excess public key |
| $R = R_s + R_r$ | Full nonce public key |

### Round 1: Sender Creates Slate (`Slate::new`)

Alice has a set of owned UTXOs she wants to spend. For each input coin with blinding $r_i$, and a change output with blinding $r_{\text{change}}$:

1. Compute the sender's partial blinding excess:

   $$r_s = \sum r_{\text{inputs}} - r_{\text{change}}$$

2. Pick a random Schnorr nonce $k_s$.

3. Construct the slate:

```txt
Slate {
    ins:               [Input(C_i) for each input],
    change:            C_change = commit(change_value, r_change),
    part_excess_pubkey: X_s = r_s * G,
    schnorr_nonce:      R_s = k_s * G,
    receiver_additions: None,
    fee:                FEE,
}
```

Alice retains $\text{SenderSecrets} \{r_s, k_s, \text{change}_\text{out}\}$ locally, never transmitted.

### Round 2: Receiver Responds (`Slate::response`)

Bob receives the slate and decides how much to ask for ($v_{\text{ask}}$):

1. Generate a blinding $r_r$, create the ask output: $\texttt{Output::from}(v_{\text{ask}}, r_r) = (C_{\text{ask}}, v_{\text{ask}})$ where $C_{\text{ask}} = \texttt{commit}(v_{\text{ask}}, r_r)$.
2. Compute his partial excess and nonce keys: $X_r = r_r \cdot G$, $R_r = k_r \cdot G$.
3. Form the **combined** challenge message:

   $$m = X_s + X_r \;\|\; R_s + R_r \;\|\; \text{fee}$$

4. Produce a Schnorr signature over $m$ using his private key $r_r$ and nonce $k_r$:

   $$e = H_{\operatorname{blake3}}(\texttt{"weave/schnorr"} \;\|\; m)$$
   $$s_r = k_r + e \cdot r_r$$

   This partial signature proves Bob controls the blinding factor for his output.

5. Return the `ReceiverSlate`:

```yaml
ReceiverSlate {
    ask:                (C_ask, v_ask),
    part_excess_pubkey: X_r,
    part_nonce_pubkey:  R_r,
    part_schnorr_scalar: s_r,
}
```

Bob retains $\text{ReceiverSecrets} (r_r, k_r, \text{ask}_\text{out})$.

### Round 3: Sender Confirms (`Slate::confirm`)

Alice receives Bob's response and completes the transaction:

1. She reconstructs the combined challenge $m$ (using $X_s + X_r$ and $R_s + R_r$) and checks:

   $$s_r \cdot G \stackrel{?}{=} R_r + e \cdot X_r$$

   This proves Bob's output is honestly blinded.

2. Creates her own partial signature over the same combined message $m$:

   $$s_s = k_s + e \cdot r_s$$

3. Aggregates the two signatures:

   $$
   \begin{aligned}
   R &= R_s + R_r \\
   s &= s_s + s_r
   \end{aligned}
   $$

4. Collect the outputs (Bob's ask + her change) and build the final transaction

```yaml
Transaction {
    ins:    [original inputs],
    outs:   [(C_ask, v_ask), (C_change, v_change)],
    kernel: Kernel {
        fee:              fee,
        excess:           X_s + X_r,
        excess_signature: (R, s_bytes),
    },
}
```

The final kernel signature $(s, R)$ verifies against $X = X_s + X_r$ under the same challenge $m$:

$$s \cdot G = R + e \cdot X$$

### Slate Properties

- **Atomicity:** Neither party can complete a transaction alone. Alice cannot finalize without Bob's partial excess and signature; Bob cannot extract funds because the change output's blinding is known only to Alice.
- **Blinding separation:** Each party knows only their own blinding factors. The total excess $X = X_s + X_r$ is the sum of both, but neither learns the other's secrets.
- **Signature aggregation:** The final signature is a standard single-party Schnorr signature — indistinguishable from one produced by a single signer who knew the combined private key $r_s + r_r$. This keeps the kernel compact.

```mermaid
sequenceDiagram
    participant Alice as Sender (Alice)
    participant Bob as Receiver (Bob)

    Alice->>Alice: Slate::new(inputs, change_value)
    Note over Alice: Computes r_s, k_s, X_s, R_s
    Alice->>Bob: Slate {ins, change, X_s, R_s}

    Bob->>Bob: Slate::response(ask_value)
    Note over Bob: Computes r_r, k_r, X_r, R_r, s_r
    Bob->>Alice: ReceiverSlate {C_ask, X_r, R_r, s_r}

    Alice->>Alice: Slate::confirm(sender_secrets)
    Note over Alice: Verifies s_r, builds s_s<br/>Aggregates R=R_s+R_r, s=s_s+s_r
    Note over Alice: X = X_s + X_r
    Alice->>Alice: Transaction {ins, outs: [(C_ask, v_ask), (C_change, v_change)], kernel}
    Note over Alice: tx.verify() checks balance + signature
```

## 7. PointShare

The `PointShare` mechanism provides a lossy compression scheme for transmitting sets of Pedersen commitments across the network. The first two bytes of a point's compressed 32-byte form define a bucket index ($2^{16}$ buckets total).

- If a bucket has a single occupant, only the 2-byte bucket ID is transmitted.
- On collision (two points share the same bucket), the full 32-byte compressed form is sent for each colliding point.
- The receiver recovers points by cross-referencing received bucket IDs against their known point store.

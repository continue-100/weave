# MimbleWimble Atomic Coins
>
> A MimbleWimble-inspired transaction algebra for non-hiding unique but fungible coins, preserving kernel aggregation and cut-through without range proofs.
>
## A Transaction

$G$ is a universally known generator denoting a single coin.
Suppose Alice owns a coin,
$$
C_A := r_A G
$$
And Bob wants it to be his,
$$
C_B := r_B G
$$
They create an excess,
$$
X_{A \to B} := C_B - C_A
$$
Then provide a BLS PoK $\sigma_X$ for the point $(r_B - r_A)G$, and a PoK for $C_A$ — $\sigma_A$. Both use a distinct domain-separated `HashToCurve` generator $H_I, H_X \in \mathbb{G}_2$ so that $\sigma_A$ and $\sigma_X$ cannot be linearly combined across roles or transactions to forge future PoKs.

## Aggregation

To send multiple coins to various owners, a transaction,
$$
T := (I := \{C_i\}, O := \{C'_i\}, \sum \sigma_X, \sum \sigma_I)
$$
To verify $T$,

- $|I| \stackrel{?}{=} |O|$
- Verify the PoKs.

## Cut-through

Say a coin makes its way $A \to B \to C$.
$$
T_{A \to B} + T_{B \to C} = T_{A \to C} = (I = \{C_A\}, O = \{C_C\}, \dots)
$$
$B$'s intermediate coin $C_B$ vanishes from the net UTxO transition, while the excesses sum homomorphically: $(C_B - C_A) + (C_C - C_B) = C_C - C_A$.

## Exclusivity certificate

One can make the transaction even more lossy:
$$
T := (S_I := \sum_{C_i \in I} C_i, S_O := \sum_{C'_i \in O} C'_i, \dots)
$$
This throws away the ability to check $|I| \stackrel{?}{=} |O|$, and thus scarcity. This construction only ensures exclusivity.
Tracking the running sum of active unspent coins $U$, a valid transition from $U_{\text{prev}}$ to $U_{\text{curr}}$ satisfies: $$S_O - S_I = X \quad \land \quad U_{\text{curr}} = U_{\text{prev}} + S_O - S_I = U_{\text{prev}} + X$$.

## Scarcity certificate

To prove that exactly $|O|$ points have been summed to the exclusivity certificate, we can create an R1CS of length $|O| \cdot k$, and use ZKPs to prove the computation of $|O|$ elliptic curve points.

### A strategy

We get an SRS $\langle G_i \rangle$ of length $|O|$ from [external sources](github.com/ethereum/kzg-ceremony). Creating a KZG commitment $P$ using it, whose roots are scalars that uniquely commit to $O$ (a deterministic serialization, like hash-to-scalar). We then create an opening at the scalar representing the point-at-infinity — proving all points are nonzero, and then and opening at $P(0)$ — proving all scalar encodings are nonzero. It also carries a proof for coefficients required to find $\sum_{C'_i \in O}$ (binding it to the exclusivity one). Openings at all $rG \in O$ are pre-generated. This create a merkle-tree like apparatus: the prover downloads the commitment and the 0-openings eagerly, later downloading the points and ensuring they originate from that $P$, as required.

#### But

Hash-to-scalar is the wrong framework, because the sum under KZG is just a sum of hashes, which is useless to commit to. Other scalars also fail because if $\exists f(P) = p$ it would break ECDLP. There also exists the issue of polynomial convolution being larger than $O(1)$ prover time in KZG, which get harder if it's hiding.

### Another Strategy

One can replace the entirety of this doc with LWE and add a bunch of LWE points and check if `error of input points - error of output points`$\approx 0$. This doesn't scale well, error blows up and max accumulation per commitment hits a wall. Might still be worth a shot.

### Yet another strategy

I guess, STARKs/SNARKs and SotA asymmetric-circuit folding schemes like Accordion and KiloNova. PCD\IVC over sums of  is an obvious solution, bounding cardinality by R1CS length.
$$\begin{aligned} T_P(Q) &= P+Q=S,\\ T_S(R) &= S+R=U. \end{aligned}$$
Using lambda-calculus translations and composition:
$$\begin{aligned} T_S &= T_P\circ T_Q,\\ T_U &= T_S\circ T_R\\ &=(T_P\circ T_Q)\circ T_R. \end{aligned}$$
By associativity:
$$ \boxed{ T_U=T_P \circ T_Q \circ T_R } $$
---

Note that static scarcity and exclusivity certificates do not implement cut-through as an operation: cut-through happens natively in the group sums ($+C_B - C_B = 0$), and $\phi(M \uplus \{x\} \setminus \{x\}) = \phi(M')$ holds whenever scalar rearrangement is obeyed. Because an owner of two scalars $r_1, r_2$ can rewrite their coins into any pair with the same sum (e.g., $(r_1G,r_2G)\to ((r_1+\lambda r_2)G,\,(1-\lambda)r_2G)$ , multiset identity may differ without breaking the protocol so long as scarcity ($|O| = |I|$) and exclusivity (PoKs and sum conservation) remain invariant.

---

# The certificate scheme I need

## Objective

Find a cryptographic accumulator for multiset cardinality that composes across a DAG and supports cut-through, with:

- O(1) or similar worst-case prover work per partial node. Report exact cost as a function of $(\lambda, |M|, |X|, d)$; minimize; $O(1)$ preferred, $O(\mathrm{polylog}|M|)$ acceptable.
- O(1) or similar certificate size per partial node
- Correct handling of arbitrary multiplicities, duplicate elements, merge order, and adversarial inputs
- Succinctly, $(A, n) \to (A + P, n + 1)$ to be proven by any practical ZKP, where $P$ is an ECC point. Given some $Q$, I want to know if it had occurred somewhere in the accumulation process to get $(A, n)$ with sublinear proof size and compute (some kind of merkle-like construct). and keep in mind I want it IVC too, i.e, one person can contribute $(B, m)$ to the state after it's published, $(A+B, n+m)$ (the previous $A+P$ is a special case of this), without original prover having to reveal all $P$ that belong to $A$ (not hiding, I mean in terms of DA).

## Model

Each node inherits certificates from its parents. Its Saros may contain arbitrarily many coins unknown to the node itself. Certificates must compose without requiring the node to enumerate the enclosed coins. For a multiset $M$ with cardinality $n$ and object-sum $s$, a state transition has the property:
$$
(M, n, s) \to (M \uplus \{x\}, n + 1, s \oplus x)
$$
Or more generally:
$$
(M, n, s) \to (M \uplus (\displaystyle \mathop{\uplus}_{i=1}^{m} x_i), n + m, s \oplus (\displaystyle \mathop{\oplus}_{i=1}^{m} x_i)
)
$$
With the identity state being:
$$
(\emptyset, 0, 0)
$$
The objects remain ambiguous to allow it to find the best construction for the chosen properties. Use whichever group, ring, or universe you feel comfortable in.
With interfaces:

- $\mathsf{Init}$: Creates the identity commitment. Is well-formed.
- $\stackrel{+}{\to}$: Add a set homomorphically to commitment, keeps it well-formed.
- $\stackrel{?}{\to}$: Verify that a given commitment is well-formed. It must be the case that two commitments valid by themselves are also valid when merged.
- $\stackrel{v?}{\to}$: Verify that a $v$ sent to the verifier later (after verification of commitment) exists in the commitment (i.e, partially open the commitment)

## Required properties

1. Mergeable certificates.
2. Compatibility with cut-through up to valid scalar rearrangement: $\phi(M \uplus \{x\} \setminus \{x\}) = \phi(M')$ for any $M'$ preserving the group sum $U$ and cardinality $n$.
3. A cardinality invariant ($|O| = |I|$) that survives state transitions.
4. Computational soundness against adversarially constructed inputs.
5. Constant worst-case proving work and certificate size, independent of Saros size.

## Research rules

- Multiset identity may vary under valid scalar rearrangements by coin owners, provided scarcity (cardinality $n$) and exclusivity (group sum $U$ and PoKs) are preserved.
- Do not assume a finite collection of successful tests establishes soundness.
- State all setup assumptions, security parameters, and excluded costs.
- Provide either a formal security argument or a counterexample to every candidate.
- Do not jump straight into implementation unless it is helpful to establish security/time-complexity properties.
- If setup is required, ensure you account for it too as a cost.

## Deliverable

Return the strongest viable construction, its precise security statement and its complexity bounds. Do not begin or think about implementation.

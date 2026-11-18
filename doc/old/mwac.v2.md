# MimbleWimble Atomic Coins
> A MimbleWimble-inspired transaction algebra for non-hiding unique but fungible coins, preserving kernel aggregation and cut-through without range proofs.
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
#### But,
Hash-to-scalar is the wrong framework, because the sum under KZG is just a sum of hashes, which is useless to commit to. Other scalars also fail because if $\exists f(P) = p$ it would break ECDLP. There also exists the issue of polynomial convolution being larger than $O(1)$ prover time in KZG, which get harder if it's hiding.
### Another Strategy
One can replace the entirety of this doc with LWE and add a bunch of LWE points and check if `error of input points - error of output points `$\approx 0$. This doesn't scale well, error blows up and max accumulation per commitment hits a wall. Might still be worth a shot.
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

---
# The certificate scheme
> A homomorphic 3-tuple state $(D, A, n)$ carried by a PCD proof. Merging is addition, a contribution needs only the published certificate, and membership of a coin is a certificate for everything *except* that coin.

## Two facts that fix the shape
**Lemma 0 (vacuity of $(A, n)$).** For every $A \in \mathbb{G}_1$ and every $n \ge 2$ there are nonzero $P_1, \dots, P_n$ with $\sum P_i = A$, and whoever knows $\log_G A$ knows every $\log_G P_i$ (pick $n - 1$ scalars, solve for the last). So no predicate on $(A, n)$ alone says anything about scarcity. "Exactly $n$ points were summed" only has content relative to a *binding* commitment $D$ to one specific multiset. The state is therefore $(D, A, n)$, never $(A, n)$.

**Corollary (required property 2 must be weakened).** If $\phi(M) = \phi(M')$ for every $M'$ with the same sum and cardinality, then $\phi$ is a function of $(A, n)$ and by Lemma 0 certifies nothing; it also cannot open a single coin. What survives:
- **Exact cut-through:** $\phi(M \uplus \{x\}) - \phi(\{x\}) = \phi(M)$, as an identity.
- **Rearrangement is a transaction, not an identity:** $(r_1G, r_2G) \to ((r_1 + \lambda r_2)G, (1-\lambda)r_2G)$ spends two coins and creates two. It preserves validity, $A$ and $n$; it changes $D$.

## Construction
**Setup.** $\mathbb{G}_1, G$ as above. A second prime-order group $\mathbb{E}$ of order $p$ in which discrete log is hard, and a hash-to-group $\mathcal{H} : \mathbb{G}_1 \to \mathbb{E}$ modelled as a random oracle. A PCD scheme $(\mathsf{P}, \mathsf{V})$ with constant recursion overhead (folding or accumulation based). A proof-of-possession $\mathsf{PoP}$ for single points (see [Exclusivity needs a proof of possession](#exclusivity-needs-a-proof-of-possession)).

**State.** For a multiset $M$ of nonzero points,
$$
\mathbf{s}(M) := \Big(\sum_{P \in M} \mathcal{H}(P),\ \sum_{P \in M} P,\ |M|\Big) \in \mathbb{E} \times \mathbb{G}_1 \times \mathbb{Z}
$$
$\mathbf{s}$ is a homomorphism from multisets under $\uplus$ to a product of abelian groups. Write $\mathbf{u}(P) := \mathbf{s}(\{P\}) = (\mathcal{H}(P), P, 1)$. This is the accumulator of the roadmap, with the hash landing in a discrete-log group instead of a field.

**Certificate.** $c = (\mathbf{s}, \pi)$ with $\pi$ a PCD proof that $\mathbf{s}$ was reached by the rules below. Nothing else is stored.

| Rule | Output | Checked inside the proof |
| :--- | :--- | :--- |
| $\mathsf{Init}$ | $(0, 0, 0)$ | nothing |
| $\mathsf{Add}$ | $\mathbf{s}_1 + \mathbf{u}(P)$ | $\pi_1$ valid for $\mathbf{s}_1$; $P \ne 0$; $\mathsf{PoP}(P)$ valid; $n < 2^{64}$ |
| $\mathsf{Merge}$ | $\mathbf{s}_1 + \mathbf{s}_2$ | $\pi_1, \pi_2$ valid; $n < 2^{64}$ |

There is deliberately no subtraction rule: every certified state is the image of a genuine multiset with non-negative multiplicities. The bound $n < 2^{64} < p$ keeps every multiplicity below the order of $\mathbb{E}$, so $p$ copies of one point cannot hash to zero.

**The four interfaces.**
- $\mathsf{Init}$: the rule above.
- $\stackrel{+}{\to}$: $|X|$ applications of $\mathsf{Add}$, or one $\mathsf{Merge}$ with a certificate for $X$. A third party contributing $(B, m)$ to a published $(A, n)$ runs $\mathsf{Merge}$ on the two certificates and never sees a point of $A$.
- $\stackrel{?}{\to}$: $\mathsf{V}(\mathbf{s}, \pi)$. Two valid certificates merge into a valid one by construction.
- $\stackrel{v?}{\to}$ (**complement opening**): a witness that $Q$ is in $c = (\mathbf{s}, \pi)$ is a proof $\pi'$ such that $\mathsf{V}(\mathbf{s} - \mathbf{u}(Q),\ \pi')$ accepts. The verifier recomputes $\mathbf{s} - \mathbf{u}(Q)$ itself, so the witness is one proof. Multiplicity $j$ is opened against $\mathbf{s} - j\,\mathbf{u}(Q)$.

Witnesses stay fresh cheaply: when $c$ absorbs a certificate $c_2$, the witness becomes $\mathsf{Merge}(\pi', \pi_2)$, one step using only public data. All $|X|$ witnesses of a freshly built set cost $2|X|$ $\mathsf{Add}$ steps and $|X|$ $\mathsf{Merge}$ steps: the forward pass yields every prefix, a backward pass yields every suffix, and the complement of the $i$-th point is $\text{prefix}_{i-1} + \text{suffix}_{i+1}$.

**As a transaction certificate.** The exclusivity certificate grows from $(S_I, S_O, \sigma_X, \sigma_I)$ to
$$
\mathcal{E}^{+} := (\mathbf{s}_I,\ \mathbf{s}_O,\ \sigma_X,\ \sigma_I,\ \pi)
$$
with $S_I, S_O$ now the $A$-coordinates. Scarcity is the integer check $n_O = n_I$. Aggregation over blocks is still componentwise addition, with $\pi$ merged. Inputs enter $\mathbf{s}_I$ without a $\mathsf{PoP}$ (they were outputs once) but each needs an opening against the output state of the block that created it.

## Security
**Assumptions.** (i) Discrete log in $\mathbb{E}$. (ii) $\mathcal{H}$ is a random oracle. (iii) The PCD scheme is knowledge sound, with error $\varepsilon_{\mathsf{PCD}}$ at the recursion depth in use. (iv) $\mathsf{PoP}$ is knowledge sound.

**Theorem (binding).** For every PPT adversary $\mathcal{A}$ there is an extractor $\mathcal{X}$ such that, for every certificate $(\mathbf{s}_i, \pi_i)$ that $\mathcal{A}$ outputs and $\mathsf{V}$ accepts, $\mathcal{X}$ outputs a multiset $M_i$ of nonzero points, each with a known discrete log, such that $\mathbf{s}_i = \mathbf{s}(M_i)$. Moreover, for any integers $a_i$ with $|a_i| < 2^{64}$,
$$
\sum_i a_i D_i = 0 \implies \sum_i a_i [M_i] = 0 \quad \text{as signed multisets}
$$
except with probability at most $\varepsilon_{\mathsf{PCD}} + \mathrm{Adv}^{\mathsf{dlog}}_{\mathbb{E}} + 1/p$.

*Sketch.* Knowledge soundness of PCD returns the whole rule transcript behind each $\pi_i$; reading off the $\mathsf{Add}$ leaves gives $M_i$ (as a DAG, so repeated self-merges stay polynomial), and $\mathbf{s}_i = \mathbf{s}(M_i)$ by induction over the rules. For the second part, program the oracle as $\mathcal{H}(P_j) = \alpha_j B + \beta_j Y$ for a discrete-log challenge $Y = yB$. A relation on the $D_i$ that is not induced by one on the $M_i$ is a nonzero integer vector $(e_j)$, each $|e_j| < p$, with $\sum_j e_j \mathcal{H}(P_j) = 0$, hence $\sum_j e_j \alpha_j + y \sum_j e_j \beta_j = 0$. The $\beta_j$ are hidden and uniform, so $\sum_j e_j \beta_j \ne 0$ except with probability $1/p$, and $y$ falls out. $\square$

**Corollaries.**
1. **Scarcity.** An accepted $(D, A, n)$ is bound to one multiset, and that multiset has exactly $n$ elements summing to $A$. A holder of $k$ coins cannot certify $n > k$ outputs over the same inputs: $n_O = n_I$ is checked on bound sets.
2. **Membership.** If $(\mathbf{s}, \pi)$ and $(\mathbf{s} - \mathbf{u}(Q), \pi')$ both verify then $M = M' \uplus \{Q\}$, so $Q \in M$.
3. **Merge.** The multiset behind a merged certificate is $M_1 \uplus M_2$, in any merge order, with multiplicities added.
4. **No substitution after the fact.** Knowing the total scalar of $A$ does not help re-explain $D$ with a different set; that is exactly a collision in $\sum \mathcal{H}$.

## Cost
$\lambda$: security parameter. $|M|$: size of the accumulated set. $|X|$: size of the local contribution. $d$: number of parent certificates merged ($d = 2$ in Weave). $k$: constraints for one $\mathsf{Add}$ (one hash-to-group, one addition in $\mathbb{E}$, one in $\mathbb{G}_1$, the $\mathsf{PoP}$ check, a range check). $c$: constraints of the PCD recursion step. $T(N)$: proving a circuit of size $N$, which is $O(N)$ group operations of size $2\lambda$ bits for folding schemes.

| | Cost | Depends on $\lvert M \rvert$ |
| :--- | :--- | :--- |
| Prover, per node | $\lvert X \rvert \cdot T(k + c) + (d - 1) \cdot T(c) + T_{\text{compress}}(k + c)$ | no |
| Certificate | two group elements, 64 bits, one proof: $O(1)$ group elements with a pairing SNARK, $O(\log(k + c))$ transparent | no |
| Verifier | one proof verification | no |
| Opening, size and check | one proof, plus one $\mathcal{H}$ and two subtractions | no |
| Opening, generation | amortised 3 steps per coin; one step per later merge | no |
| Setup | public-coin generators of size $O(k + c)$; a universal SRS of that size only if the $O(1)$-size compression is wanted | no |

$|M|$ appears nowhere except in the bit length of $n$. Depth of the DAG appears nowhere in the costs; it appears only in $\varepsilon_{\mathsf{PCD}}$. Excluded from $k$: the overhead of non-native arithmetic if the PCD field is not the base field of $\mathbb{G}_1$, which is a constant factor and a curve-selection matter.

## Against the required properties
| # | Property | Status |
| :--- | :--- | :--- |
| 1 | Mergeable certificates | Holds. $\mathsf{Merge}$ is addition plus one PCD step. |
| 2 | Cut-through up to rearrangement | Exact cut-through holds identically in the net state $\mathbf{s}_O - \mathbf{s}_I$. Invariance of $\phi$ under rearrangement is impossible for any sound scheme (Lemma 0); rearrangements are ordinary transactions. |
| 3 | Cardinality invariant | Holds. $n$ is a coordinate of the bound state; $n_O = n_I$ per certificate and under aggregation. |
| 4 | Soundness on adversarial inputs | Holds under (i) to (iv), by the theorem. |
| 5 | Constant work and size | Holds: independent of $\lvert M \rvert$ and of Saros size, linear in the node's own $\lvert X \rvert$. |

The counters are gross: a coin created and spent inside an aggregate counts once in $n_O$ and once in $n_I$. Nobody stores it and the net state forgets it, but $\mathbf{s}_O$ and $\mathbf{s}_I$ cannot be shrunk separately without a subtraction rule.

## The earlier strategies
- **KZG over hash-to-scalar roots.** Dead. Merging is polynomial multiplication, which is not a group operation on commitments, and the committed sum is a sum of hashes rather than of points.
- **$\sum \mathrm{Hash}(P_i)$ in a field.** Counterexample: Wagner's $k$-list algorithm finds a substitute set in about $2^{2\sqrt{b}}$ work for $b$-bit outputs, about $2^{32}$ at 256 bits. It needs roughly 4096-bit outputs to reach $2^{128}$. Hashing into $\mathbb{E}$ removes the attack at 256 bits, which is why $D$ lives there.
- **LWE error counting.** Not viable as a certificate: the error budget bounds how many additions one commitment survives, which is a bound on $|M|$.
- **Recursion over an $A \leftarrow A + P$ circuit.** Sound only once the witness is also bound by $D$; on its own it proves Lemma 0's vacuous statement. With $D$ it is the construction above.

## Exclusivity needs a proof of possession
The aggregated PoK checks only $e(\sum_i C_i, H_I) = e(G, \sum_i \sigma_i)$, so it proves knowledge of the *sum* of the input scalars. Counterexample, with victim coin $C_V$ of unknown scalar:
1. Mallory spends two of her coins into $O_1 := aG - C_V$ and $O_2 := bG + C_V$. Both checks pass: $|I| = |O| = 2$ and the excess scalar $a + b - r_1 - r_2$ is known to her.
2. She spends $\{O_1, C_V\}$. $S_I = aG$, so $\sigma_I = aH_I$ verifies, and two fresh outputs of her choice give a known excess.

$C_V$ is spent without $r_V$, cardinality is conserved at every step, and no sum is disturbed. $O_2$ is left spendable only by Mallory and the victim together. Domain separation between $H_I$ and $H_X$ does not touch this; it is the rogue-key attack on aggregate BLS.

Fix: every output carries a proof of possession of its own scalar when it is created, for example $\mathsf{PoP}(C) := r \cdot \mathsf{HashToCurve}(\texttt{"mwac/pop"} \,\|\, C)$ checked as $e(C, \mathsf{HashToCurve}(\dots)) = e(G, \mathsf{PoP}(C))$. It is checked once, inside $\mathsf{Add}$, then discarded; $\pi$ attests it forever, so aggregation and cut-through are unaffected.

## What it does not do
- **Double spends.** Spending $C_A$ twice into $O_1, O_2$ keeps $n_O = n_I$, keeps every PoK valid, and leaves $U$ a sum of $n$ coins with known scalars (Lemma 0 again), so no check on $(U, n)$ sees it. It shows up only in $D$: the net state $\mathbf{s}_O - \mathbf{s}_I$ then has multiplicity $-1$ at $C_A$. Certifying that the net state stays non-negative means certifying a deletion per spend, and deletions cannot be batched for free: updating witnesses after $m$ deletions needs $\Omega(m)$ information (Camacho and Hevia). So there is no $O(1)$-per-node, zero-download certificate of "unspent". Someone carries a spent set per strand, or outputs are pinned to one strand so that spends of a coin are totally ordered. That is consensus design and belongs to the next version.
- **Non-membership.** Not provided, for the same reason.
- **Sufficiency of the boundary sums.** The Saros equations $U_{\text{curr}} - U_{\text{antipode}} = X$ and $S_O - S_I = X$ are necessary, not sufficient: the proof-of-possession attack and the double spend both satisfy them. Honesty of the unseen interior comes from the knowledge soundness of $\pi$, not from the sums.
- **Proven recursion at depth.** PCD extraction is proven for bounded depth and assumed beyond it, and $\mathcal{H}$ is a random oracle that also gets arithmetised. Both are the standard heuristics of every recursive proof system; they are assumptions here, not theorems.

## In Weave
A proposal, not yet checked against the formalisation. Every block lies on exactly one left strand, so let each block carry the *running* certificate of its left strand: its predecessor's on that strand plus its own $\mathcal{E}^{+}$. That is a single lineage, so nothing is double counted and no grandparent subtraction is needed. Each interior left strand crosses a partial node's right strand once on the way into its Saros and once on the way out, at blocks the node already holds, so
$$
\mathcal{E}^{+}_{\text{Saros}} = \sum_{\ell} \big(\mathcal{E}^{+}_{\ell,\text{exit}} - \mathcal{E}^{+}_{\ell,\text{entry}}\big)
$$
computed by the verifier from certified, monotone states, where "entry" is the running certificate just before the strand's first block inside the Saros. The difference of two prefixes of one lineage is meaningful because both ends are bound to their multisets.

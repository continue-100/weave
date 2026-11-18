# Scarcity & Exclusivity Certificate Design Log (`geminis.diffs.md`)

This document condenses the design reasoning, refinements, open questions, and current implementation decision reached while exploring `mwac.v3.md` on top of [`mwac.v2.md`](./mwac.earlier.md), [`index.md`](./index.md), [`f11n.md`](./f11n.md), and the Lean 4 formalisation in [`lean/MWAC.lean`](./lean/MWAC.lean).

---

## 1. Starting Glideslope

The initial proposal for unifying the scarcity and exclusivity certificates in `mwac.v3.md` rested on two ideas:

1. **R1CS Point Accumulator ($A \leftarrow A + P$):** Define an R1CS of length $k|O|$, where $k$ is the constraint count required to prove a single state transition of an elliptic-curve accumulator $A = A + P$ for $P \in O$. Running $|O|$ steps commits to **scarcity** (via the circuit length $k|O|$), while the terminal state $A_{|O|} = \sum_{P \in O} P = S_O$ commits to **exclusivity**.
2. **Eager Certificate Percolation vs. Lazy UTxO Fetching:** Bind the points $P \in O$ to the ZKP of the R1CS so that the succinct certificate can be published and percolated eagerly across the DAG, while nodes lazily download the specific points $P$ they need when spending or rerouting unspent UTxOs.

---

## 2. Chain of Reasoning & Protocol Refinements

### 2.1 Why $1 \to 2$ Splits Fail While $2 \to 2$ Scalar Rearrangements Succeed
- **Initial Question (Gemini):** In a prime-order group $\mathbb{G}_1$, any single curve point $S_O = rG$ can trivially be written as the sum of $|O|$ non-zero points for any $|O| \ge 1$ (e.g., splitting $rG = r'_1 G + r'_2 G$ with $r'_1 + r'_2 = r$). How does the R1CS prevent a 1-coin holder from running $2k$ steps to inflate 1 input into 2 outputs, while still permitting a 2-coin holder to perform valid scalar rearrangements ($(r_1 G, r_2 G) \to ((r_1 + \lambda r_2)G, (1 - \lambda)r_2 G)$) as formalized in [`lean/MWAC/Scarcity.lean`](./lean/MWAC/Scarcity.lean)?
- **Refinement (User):**
  1. **Inputs $I$ are already verified and committed before citation:** Every point in $I$ already exists in a prior block's verified and committed output set on the partial node's strands. When a block author cites $I$, both $|I|$ and $S_I = \sum_{P \in I} P$ are already fixed at consensus time—nothing in $I$ needs to be re-proven inside the new block's R1CS.
  2. **The R1CS only certifies the new outputs $O$:** The scarcity certificate only proves the well-formedness and cardinality of the newly created UTxOs $O$ (checking $|O| = |I|$ against the cited inputs).
  3. **Consequence for splitting vs. rearrangement:** A 1-coin holder can only cite 1 existing committed point ($|I| = 1$), which restricts their output R1CS to length $1 \cdot k$ ($|O| = 1$). They cannot split their input point into two synthetic inputs $P_{1a} + P_{1b}$ at spend time because neither $P_{1a}$ nor $P_{1b}$ exists in the prior certificate's fixed output set. Conversely, a 2-coin holder cites 2 valid inputs ($|I| = 2$) and can legitimately run a $2k$-step output R1CS committing to a rearranged pair $\{P'_1, P'_2\}$ with the same sum.

### 2.2 Resolving the $P \leftrightarrow \pi$ Dependency Direction
- **Initial Question (Gemini):** Because the points $O = \{P_1, \dots, P_{|O|}\}$ are the witness to the R1CS computing $A = \sum_{P \in O} P$, the ZKP $\pi$ is generated *after* the points $P_i$ are chosen. Requiring each curve point $P_i$ to also commit to $\pi$ would create a circular dependency ($P \to \text{R1CS} \to \pi \to P$).
- **Refinement (User & Gemini):** Fix the output set $O = \{P_1, \dots, P_{|O|}\}$ first, compute the R1CS proof $\pi$ over that fixed witness set, and publish the fixed set $\{P_1, \dots, P_{|O|}\}$ per certificate alongside the block. Nodes eagerly propagate the succinct certificate and lazily fetch the fixed set $O$ when they need to access unspent UTxOs.

### 2.3 Folding Across the 2D Quad Lattice & Consensus-Time Grandparent Inclusion-Exclusion
- **Initial Question (Gemini):** In Weave's quad lattice ([`index.md`](./index.md)), each block $(i, j)$ has two parents $(i-1, j)$ and $(i, j-1)$ that share a common grandparent $(i-1, j-1)$. Naive 2D summation double-counts the grandparent across diamond paths (producing Pascal's-triangle binomial multiplicities $\binom{\Delta i + \Delta j}{\Delta i}$), while 1D strand-only folding would leave neighbouring parallel strands unverified.
- **Refinement (User & Gemini):**
  1. **Fold both parents at every child (HyperNova / Accordion):** Every child block folds both of its parents' R1CS proofs so no strand ever trusts a neighbouring strand blindly. Because R1CS folding is a random linear combination proving satisfiability of both parent instances, folding a shared grandparent along both legs of a diamond is idempotent with respect to soundness.
  2. **Out-of-circuit grandparent inclusion-exclusion at consensus time:** Rather than bloating the R1CS circuit with grandparent subtraction, all accumulated points and certificates follow the deterministic grandparent inclusion-exclusion rule ($\text{Left} + \text{Right} - \text{Grandparent} + \text{Local}$) at **consensus time**.
  3. **Cut-through scope:** Cut-through is native to the UTxO multiset / group-sum transition ($+C_B - C_B = 0$) and does not require special handling inside the exclusivity certificate itself.

### 2.4 Upgrading to the 3-Tuple Homomorphic Accumulator $(\sum \text{Hash}(P_i), A, n)$
- **Refinement (User):** Replace the single-point accumulator $A \leftarrow A + P$ with a 3-tuple state transition whose unit step is:
  $$
  \left(\sum \text{Hash}(P_i),\; A,\; n\right) + \underbrace{(\text{Hash}(P_n),\; P_n,\; 1)}_{\text{unit}}
  $$
  which composes homomorphically across sets of size $n$ and $m$:
  $$
  \left(\sum_n \text{Hash}(P_i),\; A,\; n\right) + \left(\sum_m \text{Hash}(P_i),\; B,\; m\right) = \left(\sum_n \text{Hash}(P_i) + \sum_m \text{Hash}(P_i),\; A + B,\; n + m\right)
  $$
- **Properties Achieved:**
  - **Uniform Abelian Group Structure:** Because all three coordinates live in abelian groups, the consensus-time grandparent inclusion-exclusion rule ($\mathcal{A}_{i-1,j} + \mathcal{A}_{i,j-1} - \mathcal{A}_{i-1,j-1} + \mathcal{A}_{\text{local}}$) applies identically to the hash sum, the curve-point sum $A$, and the cardinality counter $n$.
  - **In-Circuit Witness Binding:** Each $k$-constraint step in the R1CS feeds the same non-zero witness point $P_i \in \mathbb{G}_1 \setminus \{0\}$ into both $\text{Hash}(P_i)$ and $A + P_i$, ensuring the multiset hash sum, the exclusivity sum $A_{|O|} = S_O$, and the cardinality $|O|$ all correspond to the exact same sequence of points.

---

## 3. Deferred Open Questions (Parked for `mwac.v4.md`)

1. **Lazy Download Granularity (Per-Block Set vs. Single-Coin Opening):**
   - Because $\sum \text{Hash}(P_i)$ is an unstructured flat sum, a verifier cannot check membership of a single isolated coin $P_j$ against $H - \text{Hash}(P_j)$ without downloading the remaining outputs of that block (since $H - \text{Hash}(P_{\text{fake}})$ is a valid field/group element for any $P_{\text{fake}}$). Per-block lazy fetching of $\{P_1, \dots, P_{|O_b|}\}$ works directly; single-coin openings would require additional structure (e.g., opening against the folded R1CS witness commitment $\overline{W}$).
2. **Wagner $k$-Sum Birthday Resistance on $\sum \text{Hash}(P_i)$:**
   - An adversary who knows the total scalar $R = \sum_{i=1}^n r_i$ ($A = R \cdot G$) has $n - 1$ free scalar degrees of freedom $(r'_1, \dots, r'_{n-1})$ with $r'_n = R - \sum_{i=1}^{n-1} r'_i$ automatically satisfying $\sum P'_i = A$. Preventing after-the-fact set substitution under generalized birthday ($k$-sum) attacks requires choosing the hash output width or target group accordingly.
3. **Binding Consensus-Time Inclusion-Exclusion to Folded R1CS Instances Across the Saros:**
   - Pinning down the exact boundary check by which a partial node verifies that the out-of-circuit grandparent-adjusted accumulator $(H, A, n)$ matches the folded R1CS proof across the blind Saros interior.

---

## 4. Final State & Action Plan

- **Decision:** Defer the succinct scarcity certificate (`mwac.v3.md`) for now and begin building the core Weave / MWAC protocol directly.
- **Rationale:**
  - [`mwac.v2.md`](./mwac.earlier.md) (minus the succinct scarcity ZKP) combined with [`index.md`](./index.md) and [`lean/MWAC.lean`](./lean/MWAC.lean) already defines a complete, formally verified transaction and consensus algebra: full transactions $T = (I, O, \sigma_X, \sigma_I)$, domain-separated BLS PoKs ($H_I, H_X$), homomorphic aggregation, cut-through, exclusivity certificates $\mathcal{E} = (S_I, S_O, \sigma_X, \sigma_I)$, and the antipode boundary checks (`SarosBoundaryVerified` in [`lean/MWAC/SarosTheorems.lean`](./lean/MWAC/SarosTheorems.lean)).
  - [`lean/MWAC/Scarcity.lean`](./lean/MWAC/Scarcity.lean) already isolates scarcity behind the `ScarcityScheme` interface (`φ` and `VerifyScarcity`). A v0 implementation can instantiate `Phi` transparently (passing explicit point sets and checking cardinality and group sum directly) while exercising the full cylindrical quad-lattice DAG, two-strand partial node state, consensus-time grandparent inclusion-exclusion, heaviest left-strand fork choice, and strand-intersection UTxO routing.
  - Once the DAG and consensus architecture are running in code, the folded R1CS scarcity certificate can be dropped into the `ScarcityScheme` trait boundary without redesigning the ledger.

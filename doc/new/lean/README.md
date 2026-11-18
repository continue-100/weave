# MWAC & Saros Boundary Formalisation in Lean 4

This directory contains the Lean 4 formalisation of MimbleWimble Atomic Coins (`mwac.v2.md`) and Weave's antipode-to-current-block Saros boundary verification (`index.md`, `f11n.md`).

## File Map (`f11n.md` Correspondence)

| File | `f11n.md` Section | Key Declarations & Theorems |
| :--- | :--- | :--- |
| `MWAC/Primitives.lean` | §1. Algebraic & Cryptographic Primitives | Mathlib `AddCommGroup`, `Field`, `Module` (via compatibility aliases), `BilinearGroup`, `H_I`, `H_X`, `VerifyPoK`, `verifyPoK_complete`, `verifyPoK_add`, `verifyPoK_sig_unique`, `PoKSoundness`, `DLogIndependence` |
| `MWAC/Exclusivity.lean` | §2. Coins, States, and Exclusivity Certificates | `CoinMultiset`, `U`, `n`, `FullTx`, product-valued `ExclusivityCert`, `X`, `ValidExclusivity`, Mathlib product `AddCommGroup`, `excess_add` (**Lemma 2.1**), `validExclusivity_add` (**Lemma 2.2**) |
| `MWAC/Scarcity.lean` | §3. Scalar Rearrangement & Static Scarcity Certificates | `SpanFq`, `CoinsInSpan`, `ScalarRearrangementEquiv` (`~_K`), `two_coin_rearrangement_equiv`, `ScarcityScheme` (`φ`, `VerifyScarcity`) |
| `MWAC/SarosTheorems.lean` | §4. Core Theorems | `theorem1_cut_through_cancellation`, `theorem1_antipode_telescoping`, `theorem1_boundary_conservation_iff` (**Theorem 1**); `theorem2_pok_non_malleability` (**Theorem 2**); `SarosBoundaryVerified`, `theorem3_no_unowned_spend`, `theorem3_no_fake_input_injection`, `theorem3_no_double_spend_across_saros` (**Theorem 3**); `theorem4_saros_end_to_end_soundness` (**Theorem 4**) |

The package uses Mathlib for its algebraic structures. From this directory, fetch the precompiled cache and build with:

```bash
lake exe cache get
lake build
```

---

# Weave v2 formalisation (`Weave` library)

Formalises `weave.v2.md` for a **fixed** circumference `P` (`[NeZero P]`; expansion is out of scope). Root `Weave.lean`, second `lean_lib «Weave»` in `lakefile.lean`. Build: `lake build Weave` (or `lake build`, both libraries are default targets). Result: builds, **no `sorry`, no `axiom`**; `#print axioms` for every theorem below gives `[propext, Classical.choice, Quot.sound]` (checked for 1b `single_lineage`, 2b `global_supply`, 2d `no_double_spend`, 3c `withheld_fork_safety`, and the others listed).

Nothing is assumed in the style of `MWAC.soundness_binding`: `Frame` stores only data (coordinates, parent pointers, genesis ring), `Ledger` stores only transition rules a block proof checks, and every conclusion is a theorem. Each model is shown inhabited (1d, 2e, 3e).

## File map

| File | `weave.v2.md` section | Declarations |
| :--- | :--- | :--- |
| `Weave/Lattice.lean` | Structural rules (coordinates, closure, seam; Lemma single lineage) | `Frame`, `WF` (hereditary rules), `Frame.Anc`, `commutation` (**1a**), `walk_perm`, `walk_eq_of_counts` (**1a**, paths with equal left/right counts), `anc_shift`, `single_lineage` (**1b**), `lineage_A`, `lineage_B` (**1c**), `modelFrame`, `model_wf`, `model_wf_honest`, `model_wf_adv` (**1d**) |
| `Weave/Ledger.lean` | Strand ledgers, Blocks are gates, Security statement | `Ledger`, `local_supply` (**2a**), `global_supply` (**2b**), `one_home` (**2c**), `no_double_spend` (**2d**), `exLedger`, `exLedger_nontrivial` (**2e**) |
| `Weave/ForkChoice.lean` | Fork choice (objects, weight, selection) | `RefPast`, `weight`, `pick`, `selL`/`sel`, `selected_unique`, `selected_parent` (**3a**), `weight_mono` (**3b**), `withheld_fork_safety` (**3c**), `card_coneCoords`, `card_coneUpTo`, `cone_support`, `cone_safety`, `model_descendants` (**3d**), `exInstance` (**3e**) |

## Status per item: all proven; no statement had to be weakened

* **1a, 1b, 1c, 1d** proven as stated. `WF` is an inductive predicate (hereditary by construction); Seam is `∃ c, follow pa P b = some c ∧ follow pb P b = some c`. 1a's path statement is `walk_eq_of_counts` (equal counts of `false`/`true` steps give equal `Option` results, so existence agrees too). 1c: `strandA c = c.2`, `strandB c = c.2 + c.1`; the A/B versions follow from 1b (B-strand: `x + t` constant).
* **2a–2e** proven as stated, with **no extra hypothesis**: the invariant "alive at layer `t` implies born at layer `≤ t`" (`born_le`) follows from the genesis rule and the "created notes are born at the block" rule, and gives both disjointness of created vs. existing notes and no resurrection. Both rules are locally checkable by a block proof. 2a is stated as `value(sA') + value(sB') = value(sA t x) + value(sB t (x+1)) + reward`; it uses 2c at layer `t` to split the input value.
* **3a–3e** proven. 3d is proven in two parts: the exact count in the model (`model_descendants`, `card_coneCoords = min (m+1) P`, `card_coneUpTo`) and the combined safety theorem `cone_safety` for an arbitrary frame (not only the model) with a complete conflict-free honest weave up to layer `t+k`, `k+1 ≤ P`.

## Encoding choices that matter

* **Blocks/hash**: `pa pb : B → Option B` as functions, so "a block determines its parents" is built in. Genesis `gen` has `coord = (0,x)` and no parents. A non-genesis block must have both parents (the `WF.step` case).
* **Strand states** (Part 2) are modelled directly on coordinates, not on Part 1's blocks; `Ledger` quantifies over all layers `t : ℕ` and slots in `ZMod P`. `spent`/`made` are indexed by `t+1` (block layer); their value at index 0 is unconstrained. Disjointness of `2P` states is `Pairwise` over `ZMod P ⊕ ZMod P`.
* **Weight** is `#{Y ∈ K | Z ∈ RefPast Y}` (unit work). `RefPast` is `ReflTransGen` of "parent or vote". Votes may point anywhere; 3b holds for any parent (not only parents in `K`).
* **Selection** `sel` is `selL` on `(layer, slot)` by recursion on the layer; eligibility compares `Option` parents, so a missing selection at `(t,x)` makes the layer-`t+1` coordinate empty. Ties: among maximal-weight candidates the least block in a fixed `[LinearOrder B]` (`Finset.min'`). `selected_unique` is true by construction (selection is a function of the coordinate); the content is `selected_parent` (closure) plus `sel_coord` (the selected block sits at its coordinate).
* **3c** is stated with `sel` on `K = S ∪ A` and the conclusion for every ancestor via `F.Anc`. The hypothesis "`S` contains genesis" and `Disjoint S A` are **not needed**: genesis is selected unconditionally and a competitor only needs `≠ Z`; `Disjoint S A` is kept as an (unused) argument for fidelity. So the proven statement is slightly stronger.
* **3d "above"**: the cone counts descendants (later layers) within `k` layers, *excluding* the block: `k(k+3)/2`. The honest support `h Z` also counts `Z` itself, so `#A ≤ k(k+3)/2` suffices (`k(k+3)/2 < h Z`). The lower bound `cone_support` holds with any votes (they only add weight); exactness `model_descendants` is for no votes (`RefPast` equals `Anc`, `refPast_novotes_iff`).
* **Model for 1d/3e** (`Blk P`, `modelFrame`): blocks `⟨t, x, adv⟩`; `adv = true` is an adversarial twin with honest parents. All honest blocks are well-formed (this is the complete model `Block := Coord`); adversarial twins are well-formed at layer ≥ 1 (a twin at layer 0 would need to be a genesis block, so `model_wf` excludes it). A fixed tie-break order `blkLinearOrder` is provided.
* **3e instance**: `P = 2`, honest blocks of layers 0..2, two adversarial twins at layer 1 (so `#A = 2 = k(k+3)/2` for `k = 1`), no votes; `sel (1,0)` is the honest block.
* Orientation: A-strands have constant `x`; the B-strand through `(t+1,x)` comes from `(t,x+1)` so `x + t` is constant.

## Axioms

All results depend only on `propext`, `Classical.choice`, `Quot.sound`.

---

# Weave round 2: margin rule (`Weave/Margin.lean`) and elastic lineage (`Weave/Elastic.lean`)

Both files are imported by `Weave.lean`; `lake build Weave` succeeds, no `sorry`, no `axiom`, no `native_decide`. Every theorem below depends only on `propext`, `Classical.choice`, `Quot.sound` (`#print axioms` checked for all (*) items: `Margin.margin` (A3), `Margin.built_not_against` (A5), `Margin.lock_in` (A6), `Elastic.single_lineage_elastic` (B1); also for A1, A2, A4, A7, B2-B4; `Elastic.toMF` (B5, a definition) uses only `propext`, `Quot.sound`).

## Part A: `Weave/Margin.lean`

Abstract schedule `MF C B` (layers, parent coordinates `cl`, `cr`, block pointers, votes, `gen`). **Added hypotheses on the schedule** (fields of `MF`, not conclusions): `layer (cl c) + 1 = layer c` and the same for `cr` when `layer c > 0` (needed for existence/uniqueness of `sel`, because `IsSel` looks at `cl c`, `cr c` for coordinates that carry no block); `coord (gen c) = c`. `Valid` is as specified (a predicate on blocks). `GenValid` (genesis blocks are valid) is an explicit hypothesis of A2/A5/A6.

| Item | Declaration | Status |
| :--- | :--- | :--- |
| A1 | `Cand`, `IsSel`, `sel` (fuel recursion `selN`, `selN_indep`, `sel_eq`), `isSel_sel` (existence), `isSel_unique` | proven. A candidate needs `pa Z = some l` with `σ (cl c) = some l`, same for `pb`, so `none = none` cannot admit a candidate |
| A2 | `sel_coord`, `selected_unique`, `selected_ref`, `selected_refPast` | proven (selected set is closed under `Ref`, one block per coordinate) |
| A3 (*) | `margin` | proven as stated |
| A4 | `withheld` | proven (`S` closed under `Ref`, conflict-free, `#A < #{Y∈S \| Y ⪯ Z}`) |
| A5 (*) | `BuiltOn`, `built_not_against` | proven as stated |
| A6 (*) | `against_bound`, `lock_in` | proven as stated: (i) by strong induction on `time`, (ii) by the same count for any `V`; `K0 ⊆ K` is used (hypothesis `hK0`) |
| A7 | `lockin_instance` (chain model `xMF`, `XB`, `xK0`, `xA`) | proven with `decide`-free finset reasoning. **Limitation:** `H = ∅`, so no honest block is built on a stale view in the instance; (a) `w = ⟨1,0⟩ ∈ A` is on the honest weave with honest blocks descending from it, (b) `z' = ⟨2,1⟩ ∈ A` competes with the honest `Z = ⟨2,0⟩`; `against = 1`, `#A = 2`, `sup = 4` |
| A8 | not done | skipped (optional): the old-rule hijack instance needs the old `sel` evaluated on a vote graph; not attempted |

## Part B: `Weave/Elastic.lean`

`Sched` (`P`, `q`, positivity, (q1), (q2)); blocks `EF` (`layer`, integer `slot`, `pa`, `pb`); slots are compared modulo `P layer` (`Int.ModEq`). Lifted ends are `lam S t w z` (walk `w` from layer `t`, lifted slot `z`), `Lend`, `Rend` the pure-left/right ends.
`WFe`: genesis = layer 0 with no parents (**no uniqueness of the genesis ring is assumed or needed**: Closure and Seam force ancestors to agree); step as specified: parents at layer `t`, slots `≡ q t (slot b)` and `≡ q t (slot b + 1)`, Closure (`q t (slot b+1) = q t (slot b) → l = r`; otherwise, for `t ≥ 1`, `pb l = pa r`), Seam (`1 ≤ m ≤ t+1`, `Rend = Lend + P (t+1-m)` implies `follow pa m b = follow pb m b`, with `Lend`/`Rend` computed from `slot b`).

| Item | Declaration | Status |
| :--- | :--- | :--- |
| B1 (*) | `single_lineage_elastic` | proven as stated, following the proof plan: `lam_bounds` (every walk ends in `[Lend, Rend]`), `lam_surj` (every integer in between is attained), `lam_mono`, `lam_lip`, `lam_shift`; `pc` (planar confluence, via `cross_pc`), `per` (one period; extreme walks use Seam), `per_mul` (k periods), `ewalk_slot`, `anc_iff`. Base slots are arbitrary lifts of `slot b` (`Base`), so representatives do not matter |
| B2 | `fixedSched`, `fixed_lam_rep`, `frameEF`, `frame_wfe` | proven: a block `WF` in the sense of `Lattice.lean` is `WFe` for `q = id` (Seam premise reads `m = P`, Closure: first clause is vacuous, second is Lattice Closure) |
| B3 | `qE`, `qE_q2`, `qE_q1`, `qE_eval`, `expansion_children`, `expansion_child_e`, `expansion_three_distinct` | proven. `qE P e` is defined with floor division/modulus (periodic extension of the fundamental-domain map), `P ≥ 1`, `e < P`. `expansion_children` (children `z ∈ [0,P]` of the new layer, having a parent at old slot `e`) is exactly `z ∈ {e-1, e, e+1}` plus the wrap-around `z = P` when `e = 0`, i.e. cyclically `e-1, e, e+1` modulo `P+1`; `expansion_child_e`: child `e` has both parents at slot `e`; `expansion_three_distinct`: they are distinct mod `P+1` for `P ≥ 2` |
| B4 | `canonEF`, `canon_wfe` (every block `(t, z)` of the canonical model of any `Sched` is `WFe`), `exSched`, `exModel` | proven. `exSched`: `P 0 = 2`, then `3`, `q 0 = qE 2 1`, `q t = id` afterwards. `exModel` shows all blocks `WFe`, a real expansion (`q 0 (1+1) = q 0 1`) and that Seam fires after it: at block `(4,1)` for `m = 4` (one period of layer 0) and `m = 3` (one period of layer 1), with both parent chains of length 4 arriving at the same block |
| B5 | `Cx`, `toMF`, `toMF_cl` | the types line up. `toMF S F votes gen hgen : Margin.MF (Cx S) B` takes normalised coordinates `(layer, slot ∈ [0, P layer))`, `cl`/`cr` = reduced lifted parents; hence A3-A6 apply under expansion once `Valid` is shown. `toMF_cl` shows that the left parent of a `WFe` block sits at `cl` of its coordinate (the right parent is symmetric and not separately stated). I did not prove `Valid` for `WFe` blocks end to end |

Hypotheses added anywhere: only the two layer fields of `MF` and `GenValid` (Part A), listed above. No statement was weakened.

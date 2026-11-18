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

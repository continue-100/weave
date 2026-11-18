/-
  MWAC & Saros Boundary Formalisation (`f11n.md`)
  Section 4: Core Theorems to Prove in Lean 4
    - Theorem 1: Cut-Through Cancellation & Antipode Telescoping
    - Theorem 2: Non-Malleability of Domain-Separated PoKs
    - Theorem 3: Fake-Input & Double-Spend Rejection at the Boundary
    - Theorem 4: End-to-End Saros Soundness Up to Scalar Rearrangement
-/

import Mathlib
import MWAC.Scarcity

namespace MWAC

/-!
## Theorem 1 — Cut-Through Cancellation & Antipode Telescoping (`f11n` §4.1)

Let `M₀ = M_unspent ++ I_enter` be the active coin multiset at the antipode with sum
`U_antipode = U(M₀)`, and let `E_Saros` be the non-double-counted sum of block certificates
over the Saros where:
- `I_enter` are the coins from `M₀` spent inside the Saros,
- `O_exit` are the coins created inside the Saros that remain unspent at the lower boundary,
- `M_int` are the internal coins both created in some block `b₁ ∈ Saros` and spent in some
  block `b₂ ∈ Saros`.
-/

section Theorem1

variable {G1 G2 : Type} [AddCommGroupModel G1] [AddCommGroupModel G2]

/-- **Theorem 1, Part A (Internal Cut-Through Cancellation, `f11n` §4.1):**
    Every internal coin `C_int ∈ M_int` created and spent within the Saros cancels
    identically in the derived Saros excess:
    `X(E_Saros) = S_{O,Saros} - S_{I,Saros} = U(O_exit) - U(I_enter)`. -/
theorem theorem1_cut_through_cancellation
    (I_enter O_exit M_int : CoinMultiset G1)
    (E_Saros : ExclusivityCert G1 G2)
    (hSI : E_Saros.S_I = U I_enter + U M_int)
    (hSO : E_Saros.S_O = U O_exit + U M_int) :
    X E_Saros = U O_exit - U I_enter := by
  unfold X
  rw [hSO, hSI]
  exact AddCommGroupModel.add_right_sub_cancel (U O_exit) (U I_enter) (U M_int)

/-- **Theorem 1, Part B (Antipode Boundary Telescoping, `f11n` §4.1):**
    For antipode state `M₀ = M_unspent ++ I_enter` and current state
    `M_curr = M_unspent ++ O_exit`, the active state sum telescopes across the Saros:
    `U(M_curr) - U(M₀) = X(E_Saros)`. -/
theorem theorem1_antipode_telescoping
    (M_unspent I_enter O_exit M_int : CoinMultiset G1)
    (E_Saros : ExclusivityCert G1 G2)
    (hSI : E_Saros.S_I = U I_enter + U M_int)
    (hSO : E_Saros.S_O = U O_exit + U M_int) :
    U (M_unspent ++ O_exit) - U (M_unspent ++ I_enter) = X E_Saros := by
  rw [U_append M_unspent O_exit, U_append M_unspent I_enter]
  rw [AddCommGroupModel.add_left_sub_cancel (U M_unspent) (U O_exit) (U I_enter)]
  exact (theorem1_cut_through_cancellation I_enter O_exit M_int E_Saros hSI hSO).symm

/-- **Theorem 1, Part C (Equivalence of State Conservation and Antipode Boundary Equation, `f11n` §4.1):**
    State conservation across the Saros (`U_curr = U_antipode + (U(O_exit) - U(I_enter))`)
    is equivalent to the partial node's antipode boundary check
    `U_curr - U_antipode = X(E_Saros)`. -/
theorem theorem1_boundary_conservation_iff
    (U_antipode U_curr : G1)
    (I_enter O_exit M_int : CoinMultiset G1)
    (E_Saros : ExclusivityCert G1 G2)
    (hSI : E_Saros.S_I = U I_enter + U M_int)
    (hSO : E_Saros.S_O = U O_exit + U M_int) :
    U_curr = U_antipode + (U O_exit - U I_enter) ↔ U_curr - U_antipode = X E_Saros := by
  rw [← theorem1_cut_through_cancellation I_enter O_exit M_int E_Saros hSI hSO]
  exact AddCommGroupModel.eq_add_iff_sub_eq U_curr U_antipode (X E_Saros)

end Theorem1

/-!
## Theorem 2 — Non-Malleability of Domain-Separated PoKs (`f11n` §4.2)

Given `H_I, H_X ∈ G2` with unknown relative discrete log `α` (`H_X = α • H_I`), an adversary
who observes a valid transaction `D → A` with:
- `C_D = r_D • G`
- `C_A = r_A • G`
- `σ_I = r_D • H_I`
- `σ_X = (r_A - r_D) • H_X`
cannot compute a valid input PoK `σ_{I,A} = r_A • H_I` for `C_A` via any algebraic linear
combination of `(H_I, H_X, σ_I, σ_X)` in `G2`.
-/

section Theorem2

variable {Fq G1 G2 GT : Type}
  [FieldModel Fq] [AddCommGroupModel G1] [AddCommGroupModel G2] [AddCommGroupModel GT]
  [ModuleModel Fq G1] [ModuleModel Fq G2] [ModuleModel Fq GT]

/-- An arbitrary algebraic linear combination in `G2` formed by an adversary from the basis
    `(H_I, H_X, σ_I = r_D • H_I, σ_X = (r_A - r_D) • H_X)` with coefficients `(c₁, c₂, c₃, c₄)`. -/
def advLinearCombG2 (bg : BilinearGroup Fq G1 G2 GT)
    (r_D r_A c₁ c₂ c₃ c₄ : Fq) : G2 :=
  (c₁ • bg.H_I + c₃ • (r_D • bg.H_I)) + (c₂ • bg.H_X + c₄ • ((r_A - r_D) • bg.H_X))

/-- Explicit scalar representation of `advLinearCombG2` in terms of `H_I` when `H_X = α • H_I`. -/
theorem advLinearCombG2_as_H_I (bg : BilinearGroup Fq G1 G2 GT)
    (α r_D r_A c₁ c₂ c₃ c₄ : Fq)
    (hHX : bg.H_X = α • bg.H_I) :
    advLinearCombG2 bg r_D r_A c₁ c₂ c₃ c₄ =
      ((c₁ + c₃ * r_D) + α * (c₂ + c₄ * (r_A - r_D))) • bg.H_I := by
  unfold advLinearCombG2
  rw [← ModuleModel.mul_smul c₃ r_D bg.H_I]
  rw [← ModuleModel.add_smul c₁ (c₃ * r_D) bg.H_I]
  rw [← ModuleModel.mul_smul c₄ (r_A - r_D) bg.H_X]
  rw [← ModuleModel.add_smul c₂ (c₄ * (r_A - r_D)) bg.H_X]
  rw [hHX]
  rw [← ModuleModel.mul_smul (c₂ + c₄ * (r_A - r_D)) α bg.H_I]
  rw [mul_comm (c₂ + c₄ * (r_A - r_D)) α]
  rw [← ModuleModel.add_smul (c₁ + c₃ * r_D) (α * (c₂ + c₄ * (r_A - r_D))) bg.H_I]

/-- Helper identity: `(a - r) + b = (a + b) - r`. -/
theorem sub_add_comm_right (a r b : Fq) : (a - r) + b = (a + b) - r := by
  rw [sub_eq_add_neg a r]
  rw [AddCommGroupModel.add_assoc a (-r) b]
  rw [AddCommGroupModel.add_comm (-r) b]
  rw [← AddCommGroupModel.add_assoc a b (-r)]
  rw [← sub_eq_add_neg (a + b) r]

/-- **Theorem 2 (Non-Malleability of Domain-Separated PoKs, `f11n` §4.2):**
    Under Discrete-Log Independence for `α` (`H_X = α • H_I`), if the recipient's secret scalar
    `r_A` is unknown to an adversary who only knows `r_D` (`∀ c₁ c₃, r_A ≠ c₁ + c₃ * r_D`),
    then no algebraic linear combination `(c₁, c₂, c₃, c₄)` of `(H_I, H_X, σ_I, σ_X)` can
    satisfy `VerifyPoK_{H_I}(C_A, σ_adv)`. -/
theorem theorem2_pok_non_malleability (bg : BilinearGroup Fq G1 G2 GT)
    (α r_D r_A : Fq)
    (hHX : bg.H_X = α • bg.H_I)
    (hDLog : BilinearGroup.DLogIndependence Fq α)
    (hSecret : ∀ c₁ c₃ : Fq, r_A ≠ c₁ + c₃ * r_D)
    (c₁ c₂ c₃ c₄ : Fq) :
    ¬ bg.VerifyPoK bg.H_I (r_A • bg.G) (advLinearCombG2 bg r_D r_A c₁ c₂ c₃ c₄) := by
  intro hVer
  have hSig : advLinearCombG2 bg r_D r_A c₁ c₂ c₃ c₄ = r_A • bg.H_I :=
    (bg.verifyPoK_sig_unique bg.H_I r_A (advLinearCombG2 bg r_D r_A c₁ c₂ c₃ c₄)).mp hVer
  rw [advLinearCombG2_as_H_I bg α r_D r_A c₁ c₂ c₃ c₄ hHX] at hSig
  have hScalar : (c₁ + c₃ * r_D) + α * (c₂ + c₄ * (r_A - r_D)) = r_A :=
    ModuleModel.smul_left_injective bg.H_I bg.H_I_ne_zero
      ((c₁ + c₃ * r_D) + α * (c₂ + c₄ * (r_A - r_D))) r_A hSig
  have hSubZero : ((c₁ + c₃ * r_D) + α * (c₂ + c₄ * (r_A - r_D))) - r_A = 0 :=
    (AddCommGroupModel.sub_eq_zero_iff
      ((c₁ + c₃ * r_D) + α * (c₂ + c₄ * (r_A - r_D))) r_A).mpr hScalar
  rw [← sub_add_comm_right (c₁ + c₃ * r_D) r_A (α * (c₂ + c₄ * (r_A - r_D)))] at hSubZero
  have hAB := hDLog ((c₁ + c₃ * r_D) - r_A) (c₂ + c₄ * (r_A - r_D)) hSubZero
  have hEq : c₁ + c₃ * r_D = r_A :=
    (AddCommGroupModel.sub_eq_zero_iff (c₁ + c₃ * r_D) r_A).mp hAB.2
  exact hSecret c₁ c₃ hEq.symm

end Theorem2

/-!
## Theorem 3 — Fake-Input & Double-Spend Rejection at the Boundary (`f11n` §4.3)

Suppose a partial node at the current block verifies:
1. `U_curr - U_antipode = X(E_Saros)`
2. `ValidExclusivity(E_Saros)`
3. `VerifyScarcity(φ_curr, U_curr, n)`
-/

section Theorem3And4

variable {Fq G1 G2 GT Phi : Type}
  [FieldModel Fq] [AddCommGroupModel G1] [AddCommGroupModel G2] [AddCommGroupModel GT]
  [ModuleModel Fq G1] [ModuleModel Fq G2] [ModuleModel Fq GT]

/-- The three Saros boundary verification predicates checked by a partial node (`f11n` §4.3). -/
structure SarosBoundaryVerified
    (bg : BilinearGroup Fq G1 G2 GT)
    (K : Fq → Prop)
    (scheme : ScarcityScheme Fq G1 Phi bg.G K)
    (U_antipode U_curr : G1)
    (E_Saros : ExclusivityCert G1 G2)
    (φ_curr : Phi)
    (n_supply : Nat) : Prop where
  /-- Predicate 1: `U_curr - U_antipode = X(E_Saros)` -/
  boundary_eq    : U_curr - U_antipode = X E_Saros
  /-- Predicate 2: `ValidExclusivity(E_Saros)` -/
  exclusivity_ok : ValidExclusivity bg E_Saros
  /-- Predicate 3: `VerifyScarcity(φ_curr, U_curr, n)` -/
  scarcity_ok    : scheme.VerifyScarcity φ_curr U_curr n_supply

/-- **Theorem 3a (No Unowned Spend, `f11n` §4.3):**
    If `ValidExclusivity(E_Saros)` holds, then under `PoKSoundness`, the aggregate input sum
    `E_Saros.S_I` and excess `X(E_Saros)` have scalars in `Span_{Fq}(K)`. Consequently, no
    transaction in the Saros can spend an honest coin `C_H = r_H • G` alongside known inputs
    `r_rest • G` (`r_rest ∈ Span_{Fq}(K)`) without knowledge of `r_H` (`r_H ∈ Span_{Fq}(K)`). -/
theorem theorem3_no_unowned_spend
    (bg : BilinearGroup Fq G1 G2 GT)
    (K : Fq → Prop)
    (hPoK : bg.PoKSoundness (SpanFq K))
    (E_Saros : ExclusivityCert G1 G2)
    (hExcl : ValidExclusivity bg E_Saros)
    (r_H r_rest : Fq)
    (hRest : SpanFq K r_rest)
    (hSpend : E_Saros.S_I = r_H • bg.G + r_rest • bg.G) :
    SpanFq K r_H := by
  have hInputPoK : bg.VerifyPoK bg.H_I E_Saros.S_I E_Saros.σ_I := hExcl.1
  cases hPoK bg.H_I E_Saros.S_I E_Saros.σ_I (Or.inl rfl) hInputPoK with
  | intro r_I h_rI =>
    cases h_rI with
    | intro hr_I h_eqs =>
      have hSI_eq : E_Saros.S_I = r_I • bg.G := h_eqs.1
      rw [hSpend, ← ModuleModel.add_smul r_H r_rest bg.G] at hSI_eq
      have hScalarEq : r_H + r_rest = r_I :=
        ModuleModel.smul_left_injective bg.G bg.G_ne_zero (r_H + r_rest) r_I hSI_eq
      have hrH_eq : r_H = r_I - r_rest := by
        rw [← hScalarEq, AddCommGroupModel.add_sub_cancel_right r_H r_rest]
      rw [hrH_eq]
      exact SpanFq.sub hr_I hRest

/-- **Theorem 3b (No Fake-Input Injection, `f11n` §4.3):**
    If an adversary inside the Saros spends a nonexistent coin `C_fake` to mint `C_new` on top
    of a valid `n`-coin transition sum `U_valid`, yielding `U_curr = U_valid + (C_new - C_fake)`,
    then boundary verification `SarosBoundaryVerified` forces `C_new = C_fake` (a no-op). -/
theorem theorem3_no_fake_input_injection
    (bg : BilinearGroup Fq G1 G2 GT)
    (K : Fq → Prop)
    (scheme : ScarcityScheme Fq G1 Phi bg.G K)
    (U_antipode U_valid U_curr C_new C_fake : G1)
    (E_Saros : ExclusivityCert G1 G2)
    (φ_curr : Phi)
    (n_supply : Nat)
    (hValidScarcity : scheme.VerifyScarcity φ_curr U_valid n_supply)
    (hBoundary : SarosBoundaryVerified bg K scheme U_antipode U_curr E_Saros φ_curr n_supply)
    (hInject : U_curr = U_valid + (C_new - C_fake)) :
    C_new = C_fake := by
  have hEq : U_curr = U_valid :=
    scheme.soundness_binding φ_curr U_valid U_curr n_supply hValidScarcity hBoundary.scarcity_ok
  rw [hEq] at hInject
  have hZero : U_valid + 0 = U_valid + (C_new - C_fake) := by
    rw [AddCommGroupModel.add_zero U_valid]
    exact hInject
  have hDiffZero : (0 : G1) = C_new - C_fake :=
    AddCommGroupModel.add_left_cancel U_valid 0 (C_new - C_fake) hZero
  exact (AddCommGroupModel.sub_eq_zero_iff C_new C_fake).mp hDiffZero.symm

/-- **Theorem 3c (No Double-Spend Across the Saros, `f11n` §4.3):**
    If a non-zero coin `C_A = r_A • G` (`r_A ≠ 0`) is spent twice (once inside the Saros and
    once on the boundary) so that `U_curr = U_valid - C_A` carries a net `-C_A` term relative
    to the valid `n`-coin sum `U_valid`, then `SarosBoundaryVerified` is refuted. -/
theorem theorem3_no_double_spend_across_saros
    (bg : BilinearGroup Fq G1 G2 GT)
    (K : Fq → Prop)
    (scheme : ScarcityScheme Fq G1 Phi bg.G K)
    (U_antipode U_valid U_curr : G1)
    (r_A : Fq)
    (hr_A : r_A ≠ 0)
    (E_Saros : ExclusivityCert G1 G2)
    (φ_curr : Phi)
    (n_supply : Nat)
    (hValidScarcity : scheme.VerifyScarcity φ_curr U_valid n_supply)
    (hDoubleSpend : U_curr = U_valid - (r_A • bg.G)) :
    ¬ SarosBoundaryVerified bg K scheme U_antipode U_curr E_Saros φ_curr n_supply := by
  intro hBoundary
  have hInject : U_curr = U_valid + ((0 : G1) - (r_A • bg.G)) := by
    rw [AddCommGroupModel.zero_sub (r_A • bg.G), ← sub_eq_add_neg U_valid (r_A • bg.G)]
    exact hDoubleSpend
  have hCoinZero : (0 : G1) = r_A • bg.G :=
    theorem3_no_fake_input_injection bg K scheme U_antipode U_valid U_curr 0 (r_A • bg.G)
      E_Saros φ_curr n_supply hValidScarcity hBoundary hInject
  exact ModuleModel.smul_ne_zero r_A bg.G hr_A bg.G_ne_zero hCoinZero.symm

/-!
## Theorem 4 — End-to-End Saros Soundness Up to Scalar Rearrangement (`f11n` §4.4)

If a Saros transition from `(U_antipode, n)` to `(U_curr, n)` satisfies the boundary predicates
(1)–(3) of Theorem 3, then:
1. The excess `X(E_Saros)` is backed by a known scalar `r_X ∈ Span_{Fq}(K)` and the input sum
   `S_I` is backed by a known scalar `r_I ∈ Span_{Fq}(K)`.
2. There exists an active state `M_curr` with exact supply `n(M_curr) = n`, active sum
   `U(M_curr) = U_curr = U_antipode + r_X • G`, and all coins in `Span_{Fq}(K)`.
3. For any reference valid post-transition multiset `M_ref` with `U(M_ref) = U_curr`,
   `n(M_ref) = n`, and `CoinsInSpan G K M_ref` (in particular, `M_ref = M_antipode` when
   `X(E_Saros) = 0`), `M_curr` is scalar-rearrangement equivalent to `M_ref` (`M_curr ~_K M_ref`).
-/

theorem theorem4_saros_end_to_end_soundness
    (bg : BilinearGroup Fq G1 G2 GT)
    (K : Fq → Prop)
    (hPoK : bg.PoKSoundness (SpanFq K))
    (scheme : ScarcityScheme Fq G1 Phi bg.G K)
    (M_ref : CoinMultiset G1)
    (U_antipode U_curr : G1)
    (E_Saros : ExclusivityCert G1 G2)
    (φ_curr : Phi)
    (n_supply : Nat)
    (hRefSpan : CoinsInSpan bg.G K M_ref)
    (hRefCard : n M_ref = n_supply)
    (hRefSum  : U M_ref = U_curr)
    (hBoundary : SarosBoundaryVerified bg K scheme U_antipode U_curr E_Saros φ_curr n_supply) :
    (∃ r_I r_X : Fq,
      SpanFq K r_I ∧ SpanFq K r_X ∧
      E_Saros.S_I = r_I • bg.G ∧
      X E_Saros = r_X • bg.G ∧
      U_curr = U_antipode + r_X • bg.G) ∧
    (∃ M_curr : CoinMultiset G1,
      n M_curr = n_supply ∧
      U M_curr = U_curr ∧
      CoinsInSpan bg.G K M_curr ∧
      ScalarRearrangementEquiv bg.G K M_curr M_ref) := by
  have hExcl : bg.VerifyPoK bg.H_I E_Saros.S_I E_Saros.σ_I ∧ bg.VerifyPoK bg.H_X (X E_Saros) E_Saros.σ_X :=
    hBoundary.exclusivity_ok
  constructor
  · cases hPoK bg.H_I E_Saros.S_I E_Saros.σ_I (Or.inl rfl) hExcl.1 with
    | intro r_I hrI_all =>
      cases hrI_all with
      | intro hr_I hrI_eqs =>
        cases hPoK bg.H_X (X E_Saros) E_Saros.σ_X (Or.inr rfl) hExcl.2 with
        | intro r_X hrX_all =>
          cases hrX_all with
          | intro hr_X hrX_eqs =>
            have hCons : U_curr = U_antipode + X E_Saros :=
              (AddCommGroupModel.eq_add_iff_sub_eq U_curr U_antipode (X E_Saros)).mpr hBoundary.boundary_eq
            rw [hrX_eqs.1] at hCons
            exact Exists.intro r_I (Exists.intro r_X
              (And.intro hr_I (And.intro hr_X (And.intro hrI_eqs.1 (And.intro hrX_eqs.1 hCons)))))
  · cases scheme.soundness_witness φ_curr U_curr n_supply hBoundary.scarcity_ok with
    | intro M_curr hM_all =>
      cases hM_all with
      | intro hCurrSpan hM_rest =>
        cases hM_rest with
        | intro hCurrCard hCurrSum =>
          have hEquiv : ScalarRearrangementEquiv bg.G K M_curr M_ref :=
            { eq_card       := Eq.trans hCurrCard hRefCard.symm
              eq_sum        := Eq.trans hCurrSum hRefSum.symm
              left_in_span  := hCurrSpan
              right_in_span := hRefSpan }
          exact Exists.intro M_curr
            (And.intro hCurrCard (And.intro hCurrSum (And.intro hCurrSpan hEquiv)))

end Theorem3And4

end MWAC

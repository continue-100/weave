/-
  MWAC & Saros Boundary Formalisation (`f11n.md`)
  Section 2: Coins, States, and Exclusivity Certificates
-/

import Mathlib
import MWAC.Primitives

namespace MWAC

/-!
## 2.1 Coin & Active Ledger State (`f11n` §2.1)
-/

/-- A single atomic coin `C = r • G ∈ G1` controlled by secret scalar `r ∈ Fq`. -/
def mkCoin {Fq G1 : Type} [FieldModel Fq] [AddCommGroupModel G1] [ModuleModel Fq G1]
    (G : G1) (r : Fq) : G1 :=
  r • G

/-- Active ledger state: a finite multiset of unspent coins in `G1`. -/
abbrev CoinMultiset (G1 : Type) := List G1

/-- Active Sum `U(M) := ∑_{C ∈ M} C ∈ G1`. -/
def U {G1 : Type} [AddCommGroupModel G1] : CoinMultiset G1 → G1
  | []      => 0
  | c :: cs => c + U cs

/-- Active Supply (Cardinality) `n(M) := |M| ∈ ℕ`. -/
def n {G1 : Type} : CoinMultiset G1 → Nat
  | []      => 0
  | _ :: cs => n cs + 1

section MultisetLemmas

variable {G1 : Type} [AddCommGroupModel G1]

theorem U_nil : U ([] : CoinMultiset G1) = 0 := rfl

theorem U_cons (c : G1) (cs : CoinMultiset G1) : U (c :: cs) = c + U cs := rfl

theorem U_singleton (c : G1) : U [c] = c := by
  unfold U
  exact AddCommGroupModel.add_zero c

/-- Homomorphic linearity of `U` over multiset disjoint union (`++`). -/
theorem U_append (M₁ M₂ : CoinMultiset G1) : U (M₁ ++ M₂) = U M₁ + U M₂ := by
  induction M₁ with
  | nil =>
    change U M₂ = 0 + U M₂
    exact (AddCommGroupModel.zero_add (U M₂)).symm
  | cons c cs ih =>
    change c + U (cs ++ M₂) = (c + U cs) + U M₂
    rw [ih, AddCommGroupModel.add_assoc c (U cs) (U M₂)]

/-- Adding an intermediate coin `x` and cancelling it preserves the active group sum `U(M)`. -/
theorem U_cut_through_single (M : CoinMultiset G1) (x : G1) :
    U (M ++ [x]) - x = U M := by
  rw [U_append M [x], U_singleton x, AddCommGroupModel.add_sub_cancel_right (U M) x]

end MultisetLemmas

/-!
## 2.2 Full Transaction vs. Exclusivity Certificate (`f11n` §2.2)
-/

/-- Full MWAC transaction `T = (I, O, σ_X, σ_I)` prior to lossy compression. -/
structure FullTx (G1 G2 : Type) where
  inputs  : CoinMultiset G1
  outputs : CoinMultiset G1
  σ_X     : G2
  σ_I     : G2

/-- Full transaction scarcity check `|I| = |O|`. -/
def FullTx.ScarcityBalanced {G1 G2 : Type} (T : FullTx G1 G2) : Prop :=
  n T.inputs = n T.outputs

/-- Exclusivity certificate as a product of its two sums and two signatures. -/
abbrev ExclusivityCert (G1 G2 : Type) := G1 × G1 × G2 × G2

namespace ExclusivityCert

def S_I {G1 G2 : Type} (E : ExclusivityCert G1 G2) : G1 := E.1
def S_O {G1 G2 : Type} (E : ExclusivityCert G1 G2) : G1 := E.2.1
def σ_X {G1 G2 : Type} (E : ExclusivityCert G1 G2) : G2 := E.2.2.1
def σ_I {G1 G2 : Type} (E : ExclusivityCert G1 G2) : G2 := E.2.2.2

end ExclusivityCert

/-- Compress a `FullTx` into its lossy `ExclusivityCert`. -/
def FullTx.toCert {G1 G2 : Type} [AddCommGroupModel G1] (T : FullTx G1 G2) : ExclusivityCert G1 G2 :=
  (U T.inputs, U T.outputs, T.σ_X, T.σ_I)

/-- Offline-derived excess `X(E) := S_O - S_I ∈ G1`. -/
def X {G1 G2 : Type} [AddCommGroupModel G1] (E : ExclusivityCert G1 G2) : G1 :=
  E.S_O - E.S_I

/-- Exclusivity Verification Predicate (`f11n` §2.2):
    `ValidExclusivity(E) :↔ VerifyPoK_{H_I}(S_I, σ_I) ∧ VerifyPoK_{H_X}(X(E), σ_X)`. -/
def ValidExclusivity {Fq G1 G2 GT : Type}
    [FieldModel Fq] [AddCommGroupModel G1] [AddCommGroupModel G2] [AddCommGroupModel GT]
    [ModuleModel Fq G1] [ModuleModel Fq G2] [ModuleModel Fq GT]
    (bg : BilinearGroup Fq G1 G2 GT) (E : ExclusivityCert G1 G2) : Prop :=
  bg.VerifyPoK bg.H_I E.S_I E.σ_I ∧ bg.VerifyPoK bg.H_X (X E) E.σ_X

/-!
## 2.3 Homomorphic Aggregation (`AddCommGroup` Structure on `E`, `f11n` §2.3)
-/

section CertGroup

variable {G1 G2 : Type} [AddCommGroupModel G1] [AddCommGroupModel G2]

/-- **Lemma 2.1 (Linearity of Derived Excess, `f11n` §2.3):**
    `X(E₁ + E₂) = X(E₁) + X(E₂)`. -/
theorem excess_add (E₁ E₂ : ExclusivityCert G1 G2) :
    X (E₁ + E₂) = X E₁ + X E₂ := by
  exact AddCommGroupModel.add_sub_add_comm E₁.2.1 E₂.2.1 E₁.1 E₂.1

/-- **Lemma 2.2 (Closure of Exclusivity Under Aggregation, `f11n` §2.3):**
    `ValidExclusivity(E₁) ∧ ValidExclusivity(E₂) → ValidExclusivity(E₁ + E₂)`. -/
theorem validExclusivity_add {Fq GT : Type}
    [FieldModel Fq] [AddCommGroupModel GT]
    [ModuleModel Fq G1] [ModuleModel Fq G2] [ModuleModel Fq GT]
    (bg : BilinearGroup Fq G1 G2 GT)
    (E₁ E₂ : ExclusivityCert G1 G2)
    (h₁ : ValidExclusivity bg E₁) (h₂ : ValidExclusivity bg E₂) :
    ValidExclusivity bg (E₁ + E₂) := by
  unfold ValidExclusivity at *
  constructor
  · change bg.VerifyPoK bg.H_I (E₁.S_I + E₂.S_I) (E₁.σ_I + E₂.σ_I)
    exact bg.verifyPoK_add bg.H_I E₁.S_I E₂.S_I E₁.σ_I E₂.σ_I h₁.1 h₂.1
  · rw [excess_add E₁ E₂]
    change bg.VerifyPoK bg.H_X (X E₁ + X E₂) (E₁.σ_X + E₂.σ_X)
    exact bg.verifyPoK_add bg.H_X (X E₁) (X E₂) E₁.σ_X E₂.σ_X h₁.2 h₂.2

end CertGroup

end MWAC

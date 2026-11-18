import Mathlib

/-
  MWAC & Saros Boundary Formalisation (`f11n.md`)
  Section 1: Algebraic & Cryptographic Primitives
-/

namespace MWAC

/-!
## 1.1 Algebraic Foundations: Additive Groups, Scalar Fields, and Vector Spaces

We use Mathlib's standard `AddCommGroup`, `Field`, and `Module` structures. The local aliases
preserve the existing names used by the formalization; the cryptography-specific pairing and
generator assumptions remain defined below.
-/

abbrev AddCommGroupModel (G : Type) := AddCommGroup G

namespace AddCommGroupModel

variable {G : Type} [AddCommGroupModel G]

theorem add_assoc (a b c : G) : (a + b) + c = a + (b + c) :=
  AddSemigroup.add_assoc a b c

theorem add_comm (a b : G) : a + b = b + a :=
  AddCommMagma.add_comm a b

theorem zero_add (a : G) : 0 + a = a :=
  AddZeroClass.zero_add a

theorem add_zero (a : G) : a + 0 = a :=
  AddZeroClass.add_zero a

theorem sub_self (a : G) : a - a = 0 := by
  rw [sub_eq_add_neg a a, add_neg_cancel a]

theorem sub_zero (a : G) : a - 0 = a := by
  rw [sub_eq_add_neg a 0, neg_zero, add_zero a]

theorem zero_sub (a : G) : 0 - a = -a := by
  rw [sub_eq_add_neg 0 a, zero_add (-a)]

theorem neg_sub (a b : G) : -(a - b) = b - a := by
  rw [sub_eq_add_neg a b, neg_add a (-b), neg_neg b, add_comm (-a) b, ← sub_eq_add_neg b a]

theorem add_sub_assoc (a b c : G) : (a + b) - c = a + (b - c) := by
  rw [sub_eq_add_neg (a + b) c, sub_eq_add_neg b c, add_assoc a b (-c)]

theorem add_sub_cancel_right (a b : G) : (a + b) - b = a := by
  rw [add_sub_assoc a b b, sub_self b, add_zero a]

theorem add_sub_cancel_left (a b : G) : (a + b) - a = b := by
  rw [add_comm a b, add_sub_cancel_right b a]

theorem sub_add_cancel (a b : G) : (a - b) + b = a := by
  rw [sub_eq_add_neg a b, add_assoc a (-b) b, neg_add_cancel b, add_zero a]

theorem add_sub_cancel (a b : G) : a + (b - a) = b := by
  rw [add_comm a (b - a), sub_add_cancel b a]

theorem sub_eq_zero_iff (a b : G) : a - b = 0 ↔ a = b := by
  constructor
  · intro h
    have h1 : (a - b) + b = 0 + b := congrArg (fun x => x + b) h
    rw [sub_add_cancel a b, zero_add b] at h1
    exact h1
  · intro h
    rw [h, sub_self b]

theorem add_sub_add_comm (a b c d : G) : (a + b) - (c + d) = (a - c) + (b - d) := by
  rw [sub_eq_add_neg (a + b) (c + d)]
  rw [neg_add c d]
  rw [add_assoc a b (-c + -d)]
  rw [← add_assoc b (-c) (-d)]
  rw [add_comm b (-c)]
  rw [add_assoc (-c) b (-d)]
  rw [← add_assoc a (-c) (b + -d)]
  rw [← sub_eq_add_neg a c]
  rw [← sub_eq_add_neg b d]

theorem add_right_sub_cancel (a b m : G) : (a + m) - (b + m) = a - b := by
  rw [add_sub_add_comm a m b m, sub_self m, add_zero (a - b)]

theorem add_left_sub_cancel (m a b : G) : (m + a) - (m + b) = a - b := by
  rw [add_sub_add_comm m a m b, sub_self m, zero_add (a - b)]

theorem eq_add_iff_sub_eq (u u₀ x : G) : u = u₀ + x ↔ u - u₀ = x := by
  constructor
  · intro h
    rw [h, add_comm u₀ x, add_sub_cancel_right x u₀]
  · intro h
    rw [← h, add_comm u₀ (u - u₀), sub_add_cancel u u₀]

theorem add_right_cancel (a b c : G) (h : a + c = b + c) : a = b := by
  have h1 : (a + c) - c = (b + c) - c := congrArg (fun x => x - c) h
  rw [add_sub_cancel_right a c, add_sub_cancel_right b c] at h1
  exact h1

theorem add_left_cancel (a b c : G) (h : a + b = a + c) : b = c := by
  have h1 : (a + b) - a = (a + c) - a := congrArg (fun x => x - a) h
  rw [add_sub_cancel_left a b, add_sub_cancel_left a c] at h1
  exact h1

end AddCommGroupModel

abbrev FieldModel (F : Type) := Field F

abbrev ModuleModel (F : Type) (G : Type) [FieldModel F] [AddCommGroupModel G] := Module F G

namespace ModuleModel

variable {F G : Type} [FieldModel F] [AddCommGroupModel G] [ModuleModel F G]

theorem mul_smul (a b : F) (x : G) : (a * b) • x = a • (b • x) :=
  (smul_smul a b x).symm

theorem add_smul (a b : F) (x : G) : (a + b) • x = a • x + b • x :=
  _root_.add_smul a b x

theorem sub_smul (a b : F) (x : G) : (a - b) • x = a • x - b • x :=
  _root_.sub_smul a b x

/-- In a prime-order group `G`, scalar multiplication on any non-zero generator `H ≠ 0` is injective. -/
theorem smul_left_injective (H : G) (hH : H ≠ 0) (a b : F) (h : a • H = b • H) : a = b := by
  have hsub : a • H - b • H = 0 := by
    rw [h, AddCommGroupModel.sub_self (b • H)]
  rw [← sub_smul a b H] at hsub
  have hor : a - b = 0 ∨ H = 0 := smul_eq_zero.mp hsub
  cases hor with
  | inl hab =>
    exact (AddCommGroupModel.sub_eq_zero_iff a b).mp hab
  | inr hHz =>
    exact False.elim (hH hHz)

/-- A coin `r • G` with non-zero scalar `r ≠ 0` and non-zero generator `G ≠ 0` is non-zero. -/
theorem smul_ne_zero (r : F) (P : G) (hr : r ≠ 0) (hP : P ≠ 0) : r • P ≠ 0 := by
  intro hzero
  have hor : r = 0 ∨ P = 0 := smul_eq_zero.mp hzero
  cases hor with
  | inl h1 => exact hr h1
  | inr h2 => exact hP h2

end ModuleModel

/-!
## 1.2 Prime-Order Bilinear Group & Domain-Separated Generators (`f11n` §1.1–1.2)
-/

/-- Domain-separation tag for `HashToCurve`. -/
abbrev DomainTag := String

/-- The canonical input PoK domain tag (`"mwac/generator/input"`). -/
def inputDomainTag : DomainTag := "mwac/generator/input"

/-- The canonical excess PoK domain tag (`"mwac/generator/excess"`). -/
def excessDomainTag : DomainTag := "mwac/generator/excess"

/-- Prime-order bilinear group `(Fq, G1, G2, GT, e)` with base generator `G ∈ G1 \ {0}`
    and domain-separated `HashToCurve` generators `H_I, H_X ∈ G2 \ {0}`. -/
structure BilinearGroup (Fq G1 G2 GT : Type)
    [FieldModel Fq] [AddCommGroupModel G1] [AddCommGroupModel G2] [AddCommGroupModel GT]
    [ModuleModel Fq G1] [ModuleModel Fq G2] [ModuleModel Fq GT] where
  /-- Fixed base generator denoting 1 atomic coin in `G1`. -/
  G : G1
  G_ne_zero : G ≠ 0
  /-- Domain-separated `HashToCurve` into `G2`. -/
  HashToCurve : DomainTag → G2
  /-- Bilinear pairing map `e : G1 → G2 → GT` (written additively in `GT`). -/
  e : G1 → G2 → GT
  e_add_left   : ∀ (P₁ P₂ : G1) (Q : G2), e (P₁ + P₂) Q = e P₁ Q + e P₂ Q
  e_add_right  : ∀ (P : G1) (Q₁ Q₂ : G2), e P (Q₁ + Q₂) = e P Q₁ + e P Q₂
  e_sub_left   : ∀ (P₁ P₂ : G1) (Q : G2), e (P₁ - P₂) Q = e P₁ Q - e P₂ Q
  e_sub_right  : ∀ (P : G1) (Q₁ Q₂ : G2), e P (Q₁ - Q₂) = e P Q₁ - e P Q₂
  e_smul_left  : ∀ (a : Fq) (P : G1) (Q : G2), e (a • P) Q = a • e P Q
  e_smul_right : ∀ (b : Fq) (P : G1) (Q : G2), e P (b • Q) = b • e P Q
  e_nondeg     : ∀ (Q : G2), e G Q = 0 ↔ Q = 0
  H_I_ne_zero  : HashToCurve inputDomainTag ≠ 0
  H_X_ne_zero  : HashToCurve excessDomainTag ≠ 0

namespace BilinearGroup

variable {Fq G1 G2 GT : Type}
  [FieldModel Fq] [AddCommGroupModel G1] [AddCommGroupModel G2] [AddCommGroupModel GT]
  [ModuleModel Fq G1] [ModuleModel Fq G2] [ModuleModel Fq GT]

/-- `H_I := HashToCurve("mwac/generator/input") ∈ G2 \ {0}`. -/
def H_I (bg : BilinearGroup Fq G1 G2 GT) : G2 :=
  bg.HashToCurve inputDomainTag

/-- `H_X := HashToCurve("mwac/generator/excess") ∈ G2 \ {0}`. -/
def H_X (bg : BilinearGroup Fq G1 G2 GT) : G2 :=
  bg.HashToCurve excessDomainTag

/-- Full bilinearity `e (a • P) (b • Q) = (a * b) • e P Q`. -/
theorem e_smul (bg : BilinearGroup Fq G1 G2 GT) (a b : Fq) (P : G1) (Q : G2) :
    bg.e (a • P) (b • Q) = (a * b) • bg.e P Q := by
  rw [bg.e_smul_left a P (b • Q), bg.e_smul_right b P Q, ← ModuleModel.mul_smul a b (bg.e P Q)]

/-!
## 1.3 Proof of Knowledge (PoK) Predicates & Soundness (`f11n` §1.3)
-/

/-- BLS Proof-of-Knowledge verification predicate:
    `VerifyPoK_H(P, σ) :↔ e(P, H) = e(G, σ)`. -/
def VerifyPoK (bg : BilinearGroup Fq G1 G2 GT) (H : G2) (P : G1) (σ : G2) : Prop :=
  bg.e P H = bg.e bg.G σ

/-- Completeness of `VerifyPoK`: for any scalar `r : Fq`, `(r • G, r • H)` verifies. -/
theorem verifyPoK_complete (bg : BilinearGroup Fq G1 G2 GT) (H : G2) (r : Fq) :
    bg.VerifyPoK H (r • bg.G) (r • H) := by
  unfold VerifyPoK
  rw [bg.e_smul_left r bg.G H, bg.e_smul_right r bg.G H]

/-- Homomorphic additivity of `VerifyPoK`: valid PoKs under the same generator `H` sum to a valid PoK. -/
theorem verifyPoK_add (bg : BilinearGroup Fq G1 G2 GT) (H : G2)
    (P₁ P₂ : G1) (σ₁ σ₂ : G2)
    (h₁ : bg.VerifyPoK H P₁ σ₁) (h₂ : bg.VerifyPoK H P₂ σ₂) :
    bg.VerifyPoK H (P₁ + P₂) (σ₁ + σ₂) := by
  unfold VerifyPoK at *
  rw [bg.e_add_left P₁ P₂ H, bg.e_add_right bg.G σ₁ σ₂, h₁, h₂]

/-- Non-degeneracy forces uniqueness of the signature `σ` for any point `r • G`. -/
theorem verifyPoK_sig_unique (bg : BilinearGroup Fq G1 G2 GT) (H : G2) (r : Fq) (σ : G2) :
    bg.VerifyPoK H (r • bg.G) σ ↔ σ = r • H := by
  constructor
  · intro h
    unfold VerifyPoK at h
    have hc : bg.e (r • bg.G) H = bg.e bg.G (r • H) := bg.verifyPoK_complete H r
    rw [hc] at h
    have hsub : bg.e bg.G σ - bg.e bg.G (r • H) = 0 := by
      rw [← h, AddCommGroupModel.sub_self (bg.e bg.G (r • H))]
    rw [← bg.e_sub_right bg.G σ (r • H)] at hsub
    have hzero : σ - r • H = 0 := (bg.e_nondeg (σ - r • H)).mp hsub
    exact (AddCommGroupModel.sub_eq_zero_iff σ (r • H)).mp hzero
  · intro h
    rw [h]
    exact bg.verifyPoK_complete H r

/-- Algebraic Knowledge Soundness (AGM / PoK Axiom, `f11n` §1.3):
    Relative to a set of scalars `SpanK : Fq → Prop` known to the prover, a verified PoK
    guarantees the prover knows `r : Fq` in `SpanK` such that `P = r • G` and `σ = r • H`. -/
def PoKSoundness (bg : BilinearGroup Fq G1 G2 GT) (SpanK : Fq → Prop) : Prop :=
  ∀ (H : G2) (P : G1) (σ : G2),
    (H = bg.H_I ∨ H = bg.H_X) →
    bg.VerifyPoK H P σ →
    ∃ r : Fq, SpanK r ∧ P = r • bg.G ∧ σ = r • H

/-- Discrete-Log Independence Axiom (`f11n` §1.2):
    In an algebraic group representation against `(H_I, H_X = α • H_I)`, no bounded adversary
    can produce a non-trivial linear relation solving for `α`, so any valid adversary relation
    `A + B * α = 0` must have `B = 0` and `A = 0`. -/
def DLogIndependence (Fq : Type) [FieldModel Fq] (α : Fq) : Prop :=
  ∀ (A B : Fq), A + α * B = 0 → B = 0 ∧ A = 0

end BilinearGroup

end MWAC

/-
  Weave v2, Part 2: strand ledgers and block gates
  (weave.v2.md, "Strand ledgers", "Blocks are gates", "Security statement").

  A complete consistent weave is modelled directly on coordinates.  The structure
  `Ledger` stores only *rules a node/proof checks* (transition validity at every block,
  disjoint genesis states, genesis notes born at layer 0).  Supply conservation,
  one-home and no-double-spend are theorems, not fields.
-/
import Mathlib

namespace Weave

variable {P : ℕ} [NeZero P] {Note : Type} [DecidableEq Note]

/-- A weave of strand states.  `sA t x`, `sB t x` are the A- and B-strand states leaving
block `(t,x)`; block `(t+1,x)` consumes `sA t x` and `sB t (x+1)`, spends `spent (t+1) x`
and creates `made (t+1) x`. -/
structure Ledger (P : ℕ) [NeZero P] (Note : Type) [DecidableEq Note] where
  amount : Note → ℕ
  born : Note → ℕ × ZMod P
  reward : ℕ
  sA : ℕ → ZMod P → Finset Note
  sB : ℕ → ZMod P → Finset Note
  spent : ℕ → ZMod P → Finset Note
  made : ℕ → ZMod P → Finset Note
  /-- Genesis: the `2P` edge states are pairwise disjoint. -/
  gen_disjoint : Pairwise fun i j : ZMod P ⊕ ZMod P =>
    Disjoint (Sum.elim (sA 0) (sB 0) i) (Sum.elim (sA 0) (sB 0) j)
  /-- Genesis notes are born at layer 0. -/
  gen_born : ∀ x, ∀ n ∈ sA 0 x ∪ sB 0 x, (born n).1 = 0
  /-- A block only spends notes on its two incoming strands. -/
  spent_sub : ∀ t x, spent (t + 1) x ⊆ sA t x ∪ sB t (x + 1)
  /-- Every created note is born at the creating block. -/
  made_born : ∀ t x, ∀ n ∈ made (t + 1) x, born n = (t + 1, x)
  /-- The two outgoing strand states are disjoint. -/
  out_disj : ∀ t x, Disjoint (sA (t + 1) x) (sB (t + 1) x)
  /-- Outputs are exactly (inputs minus spent) plus created. -/
  out_union : ∀ t x, sA (t + 1) x ∪ sB (t + 1) x =
    ((sA t x ∪ sB t (x + 1)) \ spent (t + 1) x) ∪ made (t + 1) x
  /-- Public-integer balance: created value = spent value + block reward. -/
  balance : ∀ t x, ∑ n ∈ made (t + 1) x, amount n = ∑ n ∈ spent (t + 1) x, amount n + reward

namespace Ledger
variable (L : Ledger P Note)

/-- Total value of a set of notes. -/
def value (S : Finset Note) : ℕ := ∑ n ∈ S, L.amount n

/-- The `2P` edge states at layer `t`. -/
def edge (t : ℕ) : ZMod P ⊕ ZMod P → Finset Note := Sum.elim (L.sA t) (L.sB t)

/-- Input of block `(t+1,x)`. -/
def inp (t : ℕ) (x : ZMod P) : Finset Note := L.sA t x ∪ L.sB t (x + 1)

/-- Output of block `(t,x)`. -/
def out (t : ℕ) (x : ZMod P) : Finset Note := L.sA t x ∪ L.sB t x

theorem value_union {S T : Finset Note} (h : Disjoint S T) :
    L.value (S ∪ T) = L.value S + L.value T := Finset.sum_union h

theorem out_sub {t : ℕ} {x : ZMod P} {n : Note} (h : n ∈ L.out (t + 1) x) :
    n ∈ L.inp t x ∨ n ∈ L.made (t + 1) x := by
  have h' : n ∈ L.sA (t + 1) x ∪ L.sB (t + 1) x := h
  rw [L.out_union] at h'
  rcases Finset.mem_union.1 h' with h1 | h1
  · exact Or.inl (Finset.mem_sdiff.1 h1).1
  · exact Or.inr h1

theorem inp_sub_out {t : ℕ} {x : ZMod P} {n : Note} (h : n ∈ L.inp t x) :
    n ∈ L.out t x ∨ n ∈ L.out t (x + 1) := by
  rcases Finset.mem_union.1 h with h1 | h1
  · exact Or.inl (Finset.mem_union_left _ h1)
  · exact Or.inr (Finset.mem_union_right _ h1)

/-- Notes alive at layer `t` were born at layer `≤ t`. -/
theorem born_le : ∀ (t : ℕ) (x : ZMod P), ∀ n ∈ L.out t x, (L.born n).1 ≤ t := by
  intro t
  induction t with
  | zero => intro x n hn; exact (L.gen_born x n hn).le
  | succ t ih =>
    intro x n hn
    rcases L.out_sub hn with h | h
    · rcases L.inp_sub_out h with h | h
      · exact (ih _ n h).trans (Nat.le_succ _)
      · exact (ih _ n h).trans (Nat.le_succ _)
    · rw [L.made_born t x n h]

theorem born_le_inp {t : ℕ} {x : ZMod P} {n : Note} (h : n ∈ L.inp t x) :
    (L.born n).1 ≤ t := by
  rcases L.inp_sub_out h with h | h <;> exact L.born_le t _ n h

/-! ### 2c. One home -/

theorem inp_disj_ne {t : ℕ} (hd : Pairwise fun i j => Disjoint (L.edge t i) (L.edge t j))
    {x y : ZMod P} (h : x ≠ y) : Disjoint (L.inp t x) (L.inp t y) := by
  have h1 : Disjoint (L.sA t x) (L.sA t y) := hd (show Sum.inl x ≠ Sum.inl y by simpa using h)
  have h2 : Disjoint (L.sA t x) (L.sB t (y + 1)) := hd (show Sum.inl x ≠ Sum.inr (y + 1) by simp)
  have h3 : Disjoint (L.sB t (x + 1)) (L.sA t y) := hd (show Sum.inr (x + 1) ≠ Sum.inl y by simp)
  have h4 : Disjoint (L.sB t (x + 1)) (L.sB t (y + 1)) :=
    hd (show Sum.inr (x + 1) ≠ Sum.inr (y + 1) by
      intro e; exact h (add_right_cancel (Sum.inr.inj e)))
  unfold inp
  rw [Finset.disjoint_union_left, Finset.disjoint_union_right, Finset.disjoint_union_right]
  exact ⟨⟨h1, h2⟩, h3, h4⟩

theorem out_disj_ne {t : ℕ} (hd : Pairwise fun i j => Disjoint (L.edge t i) (L.edge t j))
    {x y : ZMod P} (h : x ≠ y) : Disjoint (L.out (t + 1) x) (L.out (t + 1) y) := by
  rw [Finset.disjoint_left]
  intro n hx hy
  rcases L.out_sub hx with h1 | h1 <;> rcases L.out_sub hy with h2 | h2
  · exact Finset.disjoint_left.1 (L.inp_disj_ne hd h) h1 h2
  · have := L.born_le_inp h1
    rw [L.made_born t y n h2] at this
    simp at this
  · have := L.born_le_inp h2
    rw [L.made_born t x n h1] at this
    simp at this
  · have e := (L.made_born t x n h1).symm.trans (L.made_born t y n h2)
    exact h (by simpa using e)

/-- **2c (one home).** At every layer the `2P` edge states are pairwise disjoint. -/
theorem one_home : ∀ t, Pairwise fun i j => Disjoint (L.edge t i) (L.edge t j) := by
  intro t
  induction t with
  | zero => exact L.gen_disjoint
  | succ t ih =>
    have subA : ∀ x, L.sA (t + 1) x ⊆ L.out (t + 1) x := fun x => Finset.subset_union_left
    have subB : ∀ x, L.sB (t + 1) x ⊆ L.out (t + 1) x := fun x => Finset.subset_union_right
    intro i j hij
    rcases i with x | x <;> rcases j with y | y
    · have hxy : x ≠ y := fun e => hij (by rw [e])
      exact Finset.disjoint_of_subset_left (subA x)
        (Finset.disjoint_of_subset_right (subA y) (L.out_disj_ne ih hxy))
    · by_cases hxy : x = y
      · subst hxy; exact L.out_disj t x
      · exact Finset.disjoint_of_subset_left (subA x)
          (Finset.disjoint_of_subset_right (subB y) (L.out_disj_ne ih hxy))
    · by_cases hxy : x = y
      · subst hxy; exact (L.out_disj t x).symm
      · exact Finset.disjoint_of_subset_left (subB x)
          (Finset.disjoint_of_subset_right (subA y) (L.out_disj_ne ih hxy))
    · have hxy : x ≠ y := fun e => hij (by rw [e])
      exact Finset.disjoint_of_subset_left (subB x)
        (Finset.disjoint_of_subset_right (subB y) (L.out_disj_ne ih hxy))

/-! ### 2a. Local supply -/

/-- **2a (local supply).** Value out of block `(t+1,x)` equals value in plus the reward. -/
theorem local_supply (t : ℕ) (x : ZMod P) :
    L.value (L.sA (t + 1) x) + L.value (L.sB (t + 1) x) =
      L.value (L.sA t x) + L.value (L.sB t (x + 1)) + L.reward := by
  have hin : L.value (L.inp t x) = L.value (L.sA t x) + L.value (L.sB t (x + 1)) :=
    L.value_union ((L.one_home t) (show Sum.inl x ≠ Sum.inr (x + 1) by simp))
  have hout : L.value (L.sA (t + 1) x ∪ L.sB (t + 1) x) =
      L.value (L.sA (t + 1) x) + L.value (L.sB (t + 1) x) := L.value_union (L.out_disj t x)
  have hdisj : Disjoint (L.inp t x \ L.spent (t + 1) x) (L.made (t + 1) x) := by
    rw [Finset.disjoint_left]
    intro n h1 h2
    have := L.born_le_inp (Finset.mem_sdiff.1 h1).1
    rw [L.made_born t x n h2] at this
    simp at this
  have hsplit : L.value (L.sA (t + 1) x ∪ L.sB (t + 1) x) =
      L.value (L.inp t x \ L.spent (t + 1) x) + L.value (L.made (t + 1) x) := by
    rw [L.out_union t x]; exact L.value_union hdisj
  have hsd : L.value (L.inp t x \ L.spent (t + 1) x) + L.value (L.spent (t + 1) x) =
      L.value (L.inp t x) := Finset.sum_sdiff (L.spent_sub t x)
  have hbal : L.value (L.made (t + 1) x) = L.value (L.spent (t + 1) x) + L.reward :=
    L.balance t x
  omega

/-! ### 2b. Global supply -/

/-- Total value on all `2P` edges at layer `t`. -/
def total (t : ℕ) : ℕ := ∑ x : ZMod P, (L.value (L.sA t x) + L.value (L.sB t x))

/-- **2b (global supply).** `Σ_x (value (sA t x) + value (sB t x)) = genesis total + t·P·reward`. -/
theorem global_supply (t : ℕ) : L.total t = L.total 0 + t * P * L.reward := by
  induction t with
  | zero => simp
  | succ t ih =>
    have h1 : L.total (t + 1) =
        ∑ x : ZMod P, (L.value (L.sA t x) + L.value (L.sB t (x + 1)) + L.reward) :=
      Finset.sum_congr rfl (fun x _ => L.local_supply t x)
    have hshift : ∑ x : ZMod P, L.value (L.sB t (x + 1)) = ∑ x : ZMod P, L.value (L.sB t x) :=
      Equiv.sum_comp (Equiv.addRight (1 : ZMod P)) (fun x => L.value (L.sB t x))
    have hconst : ∑ _x : ZMod P, L.reward = P * L.reward := by
      simp [Finset.sum_const, ZMod.card]
    have h2 : ∑ x : ZMod P, (L.value (L.sA t x) + L.value (L.sB t (x + 1)) + L.reward) =
        ∑ x : ZMod P, L.value (L.sA t x) + ∑ x : ZMod P, L.value (L.sB t (x + 1)) +
          ∑ _x : ZMod P, L.reward := by
      rw [Finset.sum_add_distrib, Finset.sum_add_distrib]
    have h3 : L.total t = ∑ x : ZMod P, L.value (L.sA t x) + ∑ x : ZMod P, L.value (L.sB t x) := by
      unfold total; rw [Finset.sum_add_distrib]
    rw [h1, h2, hshift, hconst]
    have : (t + 1) * P * L.reward = t * P * L.reward + P * L.reward := by ring
    rw [this]
    omega

/-! ### 2d. No double spend -/

/-- A note spent at block `(t+1,x)` is gone from every strand state at layers `> t`. -/
theorem gone_after_spent {t : ℕ} {x : ZMod P} {n : Note} (hn : n ∈ L.spent (t + 1) x) :
    ∀ s, t + 1 ≤ s → ∀ y, n ∉ L.out s y := by
  have hnin : n ∈ L.inp t x := L.spent_sub t x hn
  have hb : (L.born n).1 ≤ t := L.born_le_inp hnin
  intro s hs
  induction s, hs using Nat.le_induction with
  | base =>
    intro y hy
    have hdy := L.one_home t
    unfold out at hy
    have hy' : n ∈ L.sA (t + 1) y ∪ L.sB (t + 1) y := hy
    rw [L.out_union] at hy'
    rcases Finset.mem_union.1 hy' with h1 | h1
    · obtain ⟨hi, hns⟩ := Finset.mem_sdiff.1 h1
      by_cases hxy : x = y
      · subst hxy; exact hns hn
      · exact Finset.disjoint_left.1 (L.inp_disj_ne hdy hxy) hnin hi
    · have := L.made_born t y n h1
      rw [this] at hb; simp at hb
  | succ s hs ih =>
    intro y hy
    rcases L.out_sub hy with h | h
    · rcases L.inp_sub_out h with h | h
      · exact ih _ h
      · exact ih _ h
    · have := L.made_born s y n h
      rw [this] at hb; simp at hb; omega

/-- **2d (no double spend).** A note is in `spent` of at most one block of the weave. -/
theorem no_double_spend {t t' : ℕ} {x y : ZMod P} {n : Note}
    (h1 : n ∈ L.spent (t + 1) x) (h2 : n ∈ L.spent (t' + 1) y) : t = t' ∧ x = y := by
  have i1 : n ∈ L.inp t x := L.spent_sub t x h1
  have i2 : n ∈ L.inp t' y := L.spent_sub t' y h2
  rcases lt_trichotomy t t' with h | h | h
  · exfalso
    rcases L.inp_sub_out i2 with h' | h' <;>
      exact L.gone_after_spent h1 t' (by omega) _ h'
  · subst h
    refine ⟨rfl, ?_⟩
    by_contra hxy
    exact Finset.disjoint_left.1 (L.inp_disj_ne (L.one_home t) hxy) i1 i2
  · exfalso
    rcases L.inp_sub_out i1 with h' | h' <;>
      exact L.gone_after_spent h2 t (by omega) _ h'

end Ledger

/-! ### 2e. A concrete weave with real transactions

Notes are `((t, x), a)`: born at `(t,x)` with amount `a`.  The reward is `1`.
Genesis: one note of amount `1` on each A-strand.  Every block spends the single note on
its incoming A-strand and recreates it on its outgoing A-strand with amount `+1`
(the reward), so each block performs a non-trivial transaction. -/

/-- Notes of the example. -/
abbrev ExNote (P : ℕ) := (ℕ × ZMod P) × ℕ

def exLedger (P : ℕ) [NeZero P] : Ledger P (ExNote P) where
  amount n := n.2
  born n := n.1
  reward := 1
  sA t x := {((t, x), t + 1)}
  sB _ _ := ∅
  spent t x := if t = 0 then ∅ else {((t - 1, x), t)}
  made t x := if t = 0 then ∅ else {((t, x), t + 1)}
  gen_disjoint := by
    intro i j hij
    rcases i with x | x <;> rcases j with y | y
    · have hxy : x ≠ y := fun e => hij (by rw [e])
      simp [hxy]
    · simp
    · simp
    · simp
  gen_born := by intro x n hn; simp at hn; subst hn; rfl
  spent_sub := by intro t x; simp
  made_born := by intro t x n hn; simp at hn; subst hn; rfl
  out_disj := by intro t x; simp
  out_union := by intro t x; simp
  balance := by intro t x; simp

theorem exLedger_nontrivial (P : ℕ) [NeZero P] (x : ZMod P) :
    (exLedger P).spent 1 x ≠ ∅ ∧ (exLedger P).made 1 x ≠ ∅ ∧
      (exLedger P).total 0 = P ∧ (exLedger P).total 3 = P + 3 * P * 1 := by
  refine ⟨by simp [exLedger], by simp [exLedger], ?_, ?_⟩
  · simp [Ledger.total, Ledger.value, exLedger, ZMod.card]
  · simp [Ledger.total, Ledger.value, exLedger, ZMod.card]; ring

end Weave

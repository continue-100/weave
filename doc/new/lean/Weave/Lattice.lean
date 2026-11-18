/-
  Weave v2, Part 1: the structural rules (weave.v2.md, "Structural rules").

  Blocks are an abstract type with coordinates and two parent pointers.  A pointer
  stands for a collision-free hash, so a block determines its parents (`pa`, `pb`
  are functions).  Well-formedness is the hereditary header check: coordinates,
  closure and seam.  Nothing about the *conclusion* (single lineage) is assumed.
-/
import Mathlib

namespace Weave

/-- Coordinates `(layer t, slot x mod P)`. -/
abbrev Coord (P : ℕ) := ℕ × ZMod P

/-- The abstract block universe: coordinates, left/right parent pointers and a fixed
genesis ring at layer 0 (no parents).  These fields are data and the genesis
convention only; no structural rule is stored here. -/
structure Frame (P : ℕ) [NeZero P] (B : Type) where
  coord : B → Coord P
  pa : B → Option B
  pb : B → Option B
  gen : ZMod P → B
  coord_gen : ∀ x, coord (gen x) = (0, x)
  pa_gen : ∀ x, pa (gen x) = none
  pb_gen : ∀ x, pb (gen x) = none

variable {P : ℕ} [NeZero P] {B : Type}

/-- Follow the pointer `f` exactly `n` times. -/
def follow (f : B → Option B) : ℕ → B → Option B
  | 0, b => some b
  | n + 1, b => (f b).bind (follow f n)

namespace Frame
variable (F : Frame P B)

/-- `false` = left parent (`pa`), `true` = right parent (`pb`). -/
def step : Bool → B → Option B
  | false => F.pa
  | true => F.pb

/-- Follow a path of left/right steps, first element first. -/
def walk (F : Frame P B) : List Bool → B → Option B
  | [], b => some b
  | s :: l, b => (F.step s b).bind (Frame.walk F l)

/-- The ancestor reached by `i` left steps then `j` right steps. -/
def anc (i j : ℕ) (b : B) : Option B :=
  F.walk (List.replicate i false ++ List.replicate j true) b

/-- `u` is a parent of `b`. -/
def IsParent (u b : B) : Prop := F.pa b = some u ∨ F.pb b = some u

/-- `Anc b u` : `u ∈ Anc b`, the reflexive-transitive closure of the parent relation. -/
def Anc (b u : B) : Prop := Relation.ReflTransGen (fun x y => F.IsParent y x) b u

end Frame

/-- Hereditary well-formedness (weave.v2 "Structural rules", rules 1-3).
`b` is a genesis block, or it has both parents with coordinates `(t,x)`, `(t,x+1)`
(it sits at `(t+1,x)`), both parents are well-formed, and
* **Closure** (`t ≥ 1`): the left parent's right parent is the right parent's left parent;
* **Seam** (`t+1 ≥ P`): following `pa` `P` times and following `pb` `P` times from `b`
  arrive at the same block. -/
inductive WF (F : Frame P B) : B → Prop
  | gen (x : ZMod P) : WF F (F.gen x)
  | step {b l r : B} {t : ℕ} {x : ZMod P}
      (hb : F.coord b = (t + 1, x)) (hpa : F.pa b = some l) (hpb : F.pb b = some r)
      (hl : F.coord l = (t, x)) (hr : F.coord r = (t, x + 1))
      (wl : WF F l) (wr : WF F r)
      (closure : 1 ≤ t → F.pb l = F.pa r)
      (seam : P ≤ t + 1 → ∃ c, follow F.pa P b = some c ∧ follow F.pb P b = some c) :
      WF F b

variable (F : Frame P B)

/-! ### Basic inversion lemmas -/

theorem WF.cases_succ {b : B} (h : WF F b) {t : ℕ} {x : ZMod P}
    (hc : F.coord b = (t + 1, x)) :
    ∃ l r, F.pa b = some l ∧ F.pb b = some r ∧ F.coord l = (t, x) ∧
      F.coord r = (t, x + 1) ∧ WF F l ∧ WF F r ∧ (1 ≤ t → F.pb l = F.pa r) ∧
      (P ≤ t + 1 → ∃ c, follow F.pa P b = some c ∧ follow F.pb P b = some c) := by
  cases h with
  | gen y => rw [F.coord_gen] at hc; simp at hc
  | @step b' l r t' x' hb hpa hpb hl hr wl wr hcl hs =>
    rw [hb] at hc
    simp only [Prod.mk.injEq] at hc
    obtain ⟨h1, h2⟩ := hc
    have ht : t' = t := by omega
    subst ht; subst h2
    exact ⟨l, r, hpa, hpb, hl, hr, wl, wr, hcl, hs⟩

theorem WF.eq_gen {b : B} (h : WF F b) {x : ZMod P} (hc : F.coord b = (0, x)) :
    b = F.gen x := by
  cases h with
  | gen y =>
    rw [F.coord_gen] at hc
    simp only [Prod.mk.injEq, true_and] at hc
    rw [hc]
  | @step b' l r t' x' hb hpa hpb hl hr wl wr hcl hs =>
    rw [hb] at hc; simp at hc

theorem step_wf {c d : B} (hc : WF F c) {s : Bool} (h : F.step s c = some d) : WF F d := by
  obtain ⟨t, x, hco⟩ : ∃ t x, F.coord c = (t, x) := ⟨_, _, rfl⟩
  cases t with
  | zero =>
    obtain rfl := hc.eq_gen F hco
    cases s <;> simp [Frame.step, F.pa_gen, F.pb_gen] at h
  | succ t =>
    obtain ⟨l, r, hpa, hpb, -, -, wl, wr, -, -⟩ := hc.cases_succ F hco
    cases s
    · simp only [Frame.step, hpa, Option.some.injEq] at h; subst h; exact wl
    · simp only [Frame.step, hpb, Option.some.injEq] at h; subst h; exact wr

theorem walk_wf {w : List Bool} {c d : B} (hc : WF F c) (h : F.walk w c = some d) : WF F d := by
  induction w generalizing c with
  | nil => simp [Frame.walk] at h; subst h; exact hc
  | cons s w ih =>
    simp only [Frame.walk, Option.bind_eq_some_iff] at h
    obtain ⟨e, hse, hwe⟩ := h
    exact ih (step_wf F hc hse) hwe

theorem walk_append (u w : List Bool) (b : B) :
    F.walk (u ++ w) b = (F.walk u b).bind (F.walk w) := by
  induction u generalizing b with
  | nil => simp [Frame.walk]
  | cons s u ih =>
    simp only [List.cons_append, Frame.walk]
    cases F.step s b <;> simp [ih]

theorem follow_step (s : Bool) (n : ℕ) (b : B) :
    follow (F.step s) n b = F.walk (List.replicate n s) b := by
  induction n generalizing b with
  | zero => simp [follow, Frame.walk]
  | succ n ih => simp [follow, Frame.walk, List.replicate_succ, ih]

theorem follow_pa (n : ℕ) (b : B) : follow F.pa n b = F.walk (List.replicate n false) b :=
  follow_step F false n b

theorem follow_pb (n : ℕ) (b : B) : follow F.pb n b = F.walk (List.replicate n true) b :=
  follow_step F true n b

/-- Coordinates along a walk: layer drops by the length, slot rises by the number of
right steps. -/
theorem walk_coord {w : List Bool} {c d : B} {t : ℕ} {x : ZMod P}
    (hc : WF F c) (hco : F.coord c = (t, x)) (h : F.walk w c = some d) :
    w.length ≤ t ∧ F.coord d = (t - w.length, x + (w.count true : ZMod P)) := by
  induction w generalizing c d t x with
  | nil =>
    simp only [Frame.walk, Option.some.injEq] at h
    subst h; simp [hco]
  | cons s w ih =>
    simp only [Frame.walk, Option.bind_eq_some_iff] at h
    obtain ⟨e, hse, hwe⟩ := h
    cases t with
    | zero =>
      obtain rfl := hc.eq_gen F hco
      cases s <;> simp [Frame.step, F.pa_gen, F.pb_gen] at hse
    | succ t =>
      obtain ⟨l, r, hpa, hpb, hl, hr, wl, wr, -, -⟩ := hc.cases_succ F hco
      cases s
      · simp only [Frame.step, hpa, Option.some.injEq] at hse
        subst hse
        obtain ⟨h1, h2⟩ := ih wl hl hwe
        refine ⟨by simp; omega, ?_⟩
        rw [h2]; simp
      · simp only [Frame.step, hpb, Option.some.injEq] at hse
        subst hse
        obtain ⟨h1, h2⟩ := ih wr hr hwe
        refine ⟨by simp; omega, ?_⟩
        rw [h2]
        simp
        try ring

/-- A walk of length at most the layer exists. -/
theorem walk_exists {w : List Bool} {c : B} {t : ℕ} {x : ZMod P}
    (hc : WF F c) (hco : F.coord c = (t, x)) (hle : w.length ≤ t) :
    ∃ d, F.walk w c = some d := by
  induction w generalizing c t x with
  | nil => exact ⟨c, rfl⟩
  | cons s w ih =>
    cases t with
    | zero => simp at hle
    | succ t =>
      obtain ⟨l, r, hpa, hpb, hl, hr, wl, wr, -, -⟩ := hc.cases_succ F hco
      simp only [List.length_cons] at hle
      cases s
      · obtain ⟨d, hd⟩ := ih wl hl (by omega)
        exact ⟨d, by simp [Frame.walk, Frame.step, hpa, hd]⟩
      · obtain ⟨d, hd⟩ := ih wr hr (by omega)
        exact ⟨d, by simp [Frame.walk, Frame.step, hpb, hd]⟩

theorem anc_iff_walk {b u : B} : F.Anc b u ↔ ∃ w, F.walk w b = some u := by
  constructor
  · intro h
    induction h with
    | refl => exact ⟨[], rfl⟩
    | @tail c d _ hcd ih =>
      obtain ⟨w, hw⟩ := ih
      rcases hcd with h | h
      · exact ⟨w ++ [false], by simp [walk_append, hw, Frame.walk, Frame.step, h]⟩
      · exact ⟨w ++ [true], by simp [walk_append, hw, Frame.walk, Frame.step, h]⟩
  · rintro ⟨w, hw⟩
    induction w generalizing b with
    | nil =>
      simp only [Frame.walk, Option.some.injEq] at hw; subst hw; exact Relation.ReflTransGen.refl
    | cons s w ih =>
      simp only [Frame.walk, Option.bind_eq_some_iff] at hw
      obtain ⟨e, hse, hwe⟩ := hw
      refine Relation.ReflTransGen.head ?_ (ih hwe)
      cases s
      · exact Or.inl hse
      · exact Or.inr hse

/-! ### 1a. Commutation -/

/-- **1a (commutation).** At layer `≥ 2` the right parent of the left parent equals the
left parent of the right parent. -/
theorem commutation {b : B} (hb : WF F b) {t : ℕ} {x : ZMod P}
    (hc : F.coord b = (t + 2, x)) :
    ∃ l r m, F.pa b = some l ∧ F.pb b = some r ∧ F.pb l = some m ∧ F.pa r = some m := by
  obtain ⟨l, r, hpa, hpb, hl, hr, wl, wr, hcl, -⟩ := hb.cases_succ F (t := t + 1) hc
  obtain ⟨l', r', hpal, hpbl, -, -, -, -, -, -⟩ := wl.cases_succ F hl
  have := hcl (by omega)
  rw [hpbl] at this
  exact ⟨l, r, r', hpa, hpb, hpbl, this.symm⟩

theorem walk_swap {c : B} (hc : WF F c) (v : List Bool) :
    F.walk (false :: true :: v) c = F.walk (true :: false :: v) c := by
  obtain ⟨t, x, hco⟩ : ∃ t x, F.coord c = (t, x) := ⟨_, _, rfl⟩
  rcases t with _ | _ | t
  · obtain rfl := hc.eq_gen F hco
    simp [Frame.walk, Frame.step, F.pa_gen, F.pb_gen]
  · obtain ⟨l, r, hpa, hpb, hl, hr, wl, wr, -, -⟩ := hc.cases_succ F (t := 0) hco
    obtain rfl := wl.eq_gen F hl
    obtain rfl := wr.eq_gen F hr
    simp [Frame.walk, Frame.step, hpa, hpb, F.pa_gen, F.pb_gen]
  · obtain ⟨l, r, m, hpa, hpb, hpbl, hpar⟩ := commutation F hc hco
    simp [Frame.walk, Frame.step, hpa, hpb, hpbl, hpar]

/-- Walks with the same multiset of steps end at the same block. -/
theorem walk_perm {w w' : List Bool} (hp : w.Perm w') :
    ∀ c, WF F c → F.walk w c = F.walk w' c := by
  induction hp with
  | nil => intro c _; rfl
  | cons s _ ih =>
    intro c hc
    simp only [Frame.walk]
    cases hh : F.step s c with
    | none => rfl
    | some d => simp only [Option.bind_some]; exact ih d (step_wf F hc hh)
  | swap x y l =>
    intro c hc
    cases x <;> cases y
    · rfl
    · exact (walk_swap F hc l).symm
    · exact walk_swap F hc l
    · rfl
  | trans _ _ ih1 ih2 => intro c hc; exact (ih1 c hc).trans (ih2 c hc)

/-- **1a, second half.** Any two parent-paths from `b` with the same number of left
steps and of right steps end at the same block (both exist or both do not). -/
theorem walk_eq_of_counts {b : B} (hb : WF F b) {w w' : List Bool}
    (hf : w.count false = w'.count false) (ht : w.count true = w'.count true) :
    F.walk w b = F.walk w' b := by
  apply walk_perm F _ b hb
  rw [List.perm_iff_count]
  intro a
  cases a <;> simp [hf, ht]

theorem count_false_add_count_true (w : List Bool) :
    w.count false + w.count true = w.length := by
  induction w with
  | nil => simp
  | cons s w ih => cases s <;> simp [List.count_cons] <;> omega

theorem perm_canon (w : List Bool) :
    w.Perm (List.replicate (w.count false) false ++ List.replicate (w.count true) true) := by
  rw [List.perm_iff_count]
  intro a
  cases a <;> simp [List.count_replicate]

theorem walk_eq_anc {b : B} (hb : WF F b) (w : List Bool) :
    F.walk w b = F.anc (w.count false) (w.count true) b :=
  walk_perm F (perm_canon w) b hb

/-! ### 1b. Single lineage -/

/-- Seam shifts `P` left steps into `P` right steps. -/
theorem anc_shift {b u : B} (hb : WF F b) {i j : ℕ}
    (h : F.anc (i + P) j b = some u) : F.anc i (j + P) b = some u := by
  have hperm1 : (List.replicate (i + P) false ++ List.replicate j true).Perm
      ((List.replicate i false ++ List.replicate j true) ++ List.replicate P false) := by
    rw [List.perm_iff_count]; intro a; cases a <;> simp [List.count_replicate]
  have hperm2 : (List.replicate i false ++ List.replicate (j + P) true).Perm
      ((List.replicate i false ++ List.replicate j true) ++ List.replicate P true) := by
    rw [List.perm_iff_count]; intro a; cases a <;> simp [List.count_replicate]
  have h1 : F.walk ((List.replicate i false ++ List.replicate j true) ++ List.replicate P false) b
      = some u := by
    rw [← walk_perm F hperm1 b hb]; exact h
  rw [walk_append, Option.bind_eq_some_iff] at h1
  obtain ⟨c, hc, hcu⟩ := h1
  have hcw : WF F c := walk_wf F hb hc
  obtain ⟨t, x, hco⟩ : ∃ t x, F.coord b = (t, x) := ⟨_, _, rfl⟩
  obtain ⟨-, hcc⟩ := walk_coord F hb hco hc
  obtain ⟨hlen, -⟩ := walk_coord F hcw hcc hcu
  simp only [List.length_replicate] at hlen
  have hP : 0 < P := Nat.pos_of_ne_zero (NeZero.ne P)
  obtain ⟨s, hs⟩ : ∃ s, t - (List.replicate i false ++ List.replicate j true).length = s + 1 := by
    refine ⟨t - (List.replicate i false ++ List.replicate j true).length - 1, by omega⟩
  rw [hs] at hcc
  obtain ⟨-, -, -, -, -, -, -, -, -, hseam⟩ := hcw.cases_succ F hcc
  obtain ⟨d, hd1, hd2⟩ := hseam (by omega)
  rw [follow_pa, hcu, Option.some.injEq] at hd1
  subst hd1
  rw [follow_pb] at hd2
  show F.walk (List.replicate i false ++ List.replicate (j + P) true) b = some u
  rw [walk_perm F hperm2 b hb, walk_append, hc]
  exact hd2

theorem anc_shift_mul {b u : B} (hb : WF F b) :
    ∀ (m i j : ℕ), F.anc (i + P * m) j b = some u → F.anc i (j + P * m) b = some u := by
  intro m
  induction m with
  | zero => intro i j h; simpa using h
  | succ m ih =>
    intro i j h
    have h' : F.anc ((i + P * m) + P) j b = some u := by
      rwa [show (i + P * m) + P = i + P * (m + 1) by ring]
    have := ih i (j + P) (anc_shift F hb h')
    rwa [show j + P + P * m = j + P * (m + 1) by ring] at this

/-- Core of 1b, for two walks of equal length whose numbers of right steps differ by a
multiple of `P` (here `j ≤ j'`). -/
theorem lineage_aux {b u v : B} (hb : WF F b) {w w' : List Bool}
    (hu : F.walk w b = some u) (hv : F.walk w' b = some v)
    (hlen : w.length = w'.length) (hle : w.count true ≤ w'.count true)
    (hmod : w.count true % P = w'.count true % P) : u = v := by
  have hdvd : P ∣ w'.count true - w.count true :=
    (Nat.modEq_iff_dvd' hle).1 hmod
  obtain ⟨m, hm⟩ := hdvd
  have e1 := count_false_add_count_true w
  have e2 := count_false_add_count_true w'
  rw [walk_eq_anc F hb] at hu hv
  have hi : w.count false = w'.count false + P * m := by omega
  rw [hi] at hu
  have := anc_shift_mul F hb m (w'.count false) (w.count true) hu
  rw [show w.count true + P * m = w'.count true by omega] at this
  rw [this] at hv
  exact Option.some.inj hv

/-- **1b (single lineage).** Two ancestors of a well-formed block with the same
coordinate are the same block. -/
theorem single_lineage {b u v : B} (hb : WF F b) (hu : F.Anc b u) (hv : F.Anc b v)
    (h : F.coord u = F.coord v) : u = v := by
  obtain ⟨w, hw⟩ := (anc_iff_walk F).1 hu
  obtain ⟨w', hw'⟩ := (anc_iff_walk F).1 hv
  obtain ⟨t, x, hco⟩ : ∃ t x, F.coord b = (t, x) := ⟨_, _, rfl⟩
  obtain ⟨h1, h2⟩ := walk_coord F hb hco hw
  obtain ⟨h1', h2'⟩ := walk_coord F hb hco hw'
  rw [h2, h2'] at h
  simp only [Prod.mk.injEq] at h
  obtain ⟨hl, hx⟩ := h
  have hlen : w.length = w'.length := by omega
  have hcast : ((w.count true : ℕ) : ZMod P) = (w'.count true : ℕ) := add_left_cancel hx
  have hmod : w.count true % P = w'.count true % P :=
    (ZMod.natCast_eq_natCast_iff' _ _ _).1 hcast
  rcases le_total (w.count true) (w'.count true) with hle | hle
  · exact lineage_aux F hb hw hw' hlen hle hmod
  · exact (lineage_aux F hb hw' hw hlen.symm hle hmod.symm).symm

/-! ### 1c. Strands -/

/-- A-strand index of a coordinate: constant `x`. -/
def strandA (c : Coord P) : ZMod P := c.2
/-- B-strand index of a coordinate: `x + t` is constant (`x` falls by one per layer). -/
def strandB (c : Coord P) : ZMod P := c.2 + (c.1 : ZMod P)

/-- Within `Anc b`, an A-strand has one lineage. -/
theorem lineage_A {b u v : B} (hb : WF F b) (hu : F.Anc b u) (hv : F.Anc b v)
    (hs : strandA (F.coord u) = strandA (F.coord v)) (ht : (F.coord u).1 = (F.coord v).1) :
    u = v :=
  single_lineage F hb hu hv (Prod.ext ht hs)

/-- Within `Anc b`, a B-strand has one lineage. -/
theorem lineage_B {b u v : B} (hb : WF F b) (hu : F.Anc b u) (hv : F.Anc b v)
    (hs : strandB (F.coord u) = strandB (F.coord v)) (ht : (F.coord u).1 = (F.coord v).1) :
    u = v := by
  refine single_lineage F hb hu hv (Prod.ext ht ?_)
  have : (F.coord u).2 + ((F.coord u).1 : ZMod P) = (F.coord v).2 + ((F.coord v).1 : ZMod P) := hs
  rw [ht] at this
  exact add_right_cancel this

/-! ### 1d. Inhabitedness: the canonical model

Blocks are `⟨t, x, adv⟩`; `adv = true` marks an adversarial twin of the coordinate
`(t, x)` (used by Parts 3c and 3e).  Both parents of `⟨t+1, x, adv⟩` are honest blocks
at `(t,x)` and `(t,x+1)`.  With `adv = false` throughout this is the complete model
`Block := Coord`. -/

/-- Model blocks. -/
structure Blk (P : ℕ) where
  t : ℕ
  x : ZMod P
  adv : Bool

namespace Blk

/-- Left parent in the model. -/
def pa : Blk P → Option (Blk P)
  | ⟨0, _, _⟩ => none
  | ⟨t + 1, x, _⟩ => some ⟨t, x, false⟩

/-- Right parent in the model. -/
def pb : Blk P → Option (Blk P)
  | ⟨0, _, _⟩ => none
  | ⟨t + 1, x, _⟩ => some ⟨t, x + 1, false⟩

end Blk

/-- The canonical frame on `Blk P`. -/
def modelFrame (P : ℕ) [NeZero P] : Frame P (Blk P) where
  coord b := (b.t, b.x)
  pa := Blk.pa
  pb := Blk.pb
  gen x := ⟨0, x, false⟩
  coord_gen _ := rfl
  pa_gen _ := rfl
  pb_gen _ := rfl

theorem follow_pa_model' (k : ℕ) : ∀ (n : ℕ) (x : ZMod P) (s : Bool), k + 1 ≤ n →
    follow (modelFrame P).pa (k + 1) ⟨n, x, s⟩ = some ⟨n - (k + 1), x, false⟩ := by
  induction k with
  | zero =>
    intro n x s hn
    obtain ⟨n, rfl⟩ : ∃ n', n = n' + 1 := ⟨n - 1, by omega⟩
    simp [follow, modelFrame, Blk.pa]
  | succ k ih =>
    intro n x s hn
    obtain ⟨n, rfl⟩ : ∃ n', n = n' + 1 := ⟨n - 1, by omega⟩
    have := ih n x false (by omega)
    simp only [follow, modelFrame, Blk.pa, Option.bind_some] at this ⊢
    rw [this]
    rw [show n + 1 - (k + 1 + 1) = n - (k + 1) by omega]

theorem follow_pb_model' (k : ℕ) : ∀ (n : ℕ) (x : ZMod P) (s : Bool), k + 1 ≤ n →
    follow (modelFrame P).pb (k + 1) ⟨n, x, s⟩ = some ⟨n - (k + 1), x + ((k + 1 : ℕ) : ZMod P), false⟩ := by
  induction k with
  | zero =>
    intro n x s hn
    obtain ⟨n, rfl⟩ : ∃ n', n = n' + 1 := ⟨n - 1, by omega⟩
    simp [follow, modelFrame, Blk.pb]
  | succ k ih =>
    intro n x s hn
    obtain ⟨n, rfl⟩ : ∃ n', n = n' + 1 := ⟨n - 1, by omega⟩
    have := ih n (x + 1) false (by omega)
    simp only [follow, modelFrame, Blk.pb, Option.bind_some] at this ⊢
    rw [this]
    simp only [Option.some.injEq, Blk.mk.injEq, and_true]
    refine ⟨by omega, ?_⟩
    push_cast
    ring

theorem follow_pa_model {k n : ℕ} (hk : 1 ≤ k) (hkn : k ≤ n) (x : ZMod P) (s : Bool) :
    follow (modelFrame P).pa k ⟨n, x, s⟩ = some ⟨n - k, x, false⟩ := by
  obtain ⟨k, rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by omega⟩
  exact follow_pa_model' k n x s hkn

theorem follow_pb_model {k n : ℕ} (hk : 1 ≤ k) (hkn : k ≤ n) (x : ZMod P) (s : Bool) :
    follow (modelFrame P).pb k ⟨n, x, s⟩ = some ⟨n - k, x + (k : ZMod P), false⟩ := by
  obtain ⟨k, rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by omega⟩
  exact follow_pb_model' k n x s hkn

/-- **1d (inhabitedness).** Every block of the canonical model is well-formed, except
the (non-existent in a real chain) adversarial twins at layer 0. In particular the
complete model (all `adv = false`) is a model of the structural rules. -/
theorem model_wf : ∀ (n : ℕ) (x : ZMod P) (s : Bool), (n = 0 → s = false) →
    WF (modelFrame P) ⟨n, x, s⟩ := by
  intro n
  induction n with
  | zero =>
    intro x s hs
    have := hs rfl
    subst this
    exact WF.gen x
  | succ n ih =>
    intro x s _
    have hP : 0 < P := Nat.pos_of_ne_zero (NeZero.ne P)
    refine WF.step (l := ⟨n, x, false⟩) (r := ⟨n, x + 1, false⟩) (t := n) (x := x)
      rfl rfl rfl rfl rfl (ih x false (by simp)) (ih (x + 1) false (by simp)) ?_ ?_
    · intro hn
      obtain ⟨n, rfl⟩ : ∃ n', n = n' + 1 := ⟨n - 1, by omega⟩
      rfl
    · intro hn
      refine ⟨⟨n + 1 - P, x, false⟩, ?_, ?_⟩
      · exact follow_pa_model hP hn x s
      · rw [follow_pb_model hP hn x s]
        simp [ZMod.natCast_self]

theorem model_wf_honest (n : ℕ) (x : ZMod P) : WF (modelFrame P) ⟨n, x, false⟩ :=
  model_wf n x false (by simp)

theorem model_wf_adv (n : ℕ) (x : ZMod P) : WF (modelFrame P) ⟨n + 1, x, true⟩ :=
  model_wf (n + 1) x true (by simp)

end Weave

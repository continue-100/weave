/-
  Weave v2, Part 3: fork choice (weave.v2.md, "Fork choice").

  `RefPast`, weight `w`, the layer-by-layer selection `sel`, and the theorems 3a-3e.
  The tie-break is an arbitrary fixed linear order on blocks (`[LinearOrder B]`).
-/
import Weave.Lattice

namespace Weave

open scoped Classical

variable {P : ℕ} [NeZero P] {B : Type} [LinearOrder B]

section Defs
variable (F : Frame P B) (votes : B → Finset B)

/-- One reference step: a parent or a vote. -/
def Ref (Y Z : B) : Prop := F.pa Y = some Z ∨ F.pb Y = some Z ∨ Z ∈ votes Y

/-- `RefPast F votes Y Z` : `Z ∈ RefPast Y`, the closure of `{Y}` under `pa`, `pb`, votes. -/
def RefPast (Y Z : B) : Prop := Relation.ReflTransGen (Ref F votes) Y Z

/-- Weight with unit work per block: the number of candidates whose reference past
contains `Z`. -/
noncomputable def weight (K : Finset B) (Z : B) : ℕ := (K.filter fun Y => RefPast F votes Y Z).card

/-- Among a finite set of candidates take one of greatest weight; ties go to the least
block in the fixed linear order. `none` for no candidate. -/
noncomputable def pick (w : B → ℕ) (E : Finset B) : Option B :=
  if h : E.Nonempty then
    some ((E.filter fun Z => ∀ Z' ∈ E, w Z' ≤ w Z).min'
      (by
        obtain ⟨x, hx, hmax⟩ := Finset.exists_max_image E w h
        exact ⟨x, Finset.mem_filter.2 ⟨hx, hmax⟩⟩))
  else none

theorem pick_spec {w : B → ℕ} {E : Finset B} {Z : B} (h : pick w E = some Z) :
    Z ∈ E ∧ ∀ Z' ∈ E, w Z' ≤ w Z := by
  unfold pick at h
  split at h
  · obtain rfl := Option.some.inj h
    exact Finset.mem_filter.1 (Finset.min'_mem _ _)
  · simp at h

theorem pick_eq_of_unique {w : B → ℕ} {E : Finset B} {Z : B} (hZ : Z ∈ E)
    (hu : ∀ Z' ∈ E, Z' ≠ Z → w Z' < w Z) : pick w E = some Z := by
  have hne : E.Nonempty := ⟨Z, hZ⟩
  have hp : pick w E ≠ none := by simp [pick, hne]
  obtain ⟨Z0, h0⟩ := Option.ne_none_iff_exists'.1 hp
  obtain ⟨hm, hmax⟩ := pick_spec h0
  by_cases e : Z0 = Z
  · rw [h0, e]
  · exfalso
    have := hu Z0 hm e
    have := hmax Z hZ
    omega

/-- Selection by recursion on the layer. Genesis coordinates select the genesis block;
at `(t+1,x)` the candidates are the blocks of `K` there whose parents are exactly the
blocks selected at `(t,x)` and `(t,x+1)`. -/
noncomputable def selL (K : Finset B) : ℕ → ZMod P → Option B
  | 0, x => some (F.gen x)
  | t + 1, x =>
    pick (weight F votes K)
      (K.filter fun Z => F.coord Z = (t + 1, x) ∧ F.pa Z = selL K t x ∧
        F.pb Z = selL K t (x + 1))

/-- `sel : Coord → Option Block`. -/
noncomputable def sel (K : Finset B) (c : Coord P) : Option B := selL F votes K c.1 c.2

/-- A block is selected if `sel` returns it at its own coordinate. -/
def Selected (K : Finset B) (Z : B) : Prop := sel F votes K (F.coord Z) = some Z

end Defs

variable (F : Frame P B) (votes : B → Finset B)

/-! ### 3a. The selection is a weave -/

theorem selL_coord {K : Finset B} : ∀ (t : ℕ) (x : ZMod P) (Z : B),
    selL F votes K t x = some Z → F.coord Z = (t, x) := by
  intro t x Z h
  cases t with
  | zero =>
    simp only [selL, Option.some.injEq] at h
    subst h; exact F.coord_gen x
  | succ t =>
    simp only [selL] at h
    obtain ⟨hm, -⟩ := pick_spec h
    exact (Finset.mem_filter.1 hm).2.1

theorem sel_coord {K : Finset B} {c : Coord P} {Z : B} (h : sel F votes K c = some Z) :
    F.coord Z = c := selL_coord F votes c.1 c.2 Z h

/-- **3a (weave), conflict-freeness.** At most one selected block per coordinate. -/
theorem selected_unique {K : Finset B} {Z Z' : B} (h : Selected F votes K Z)
    (h' : Selected F votes K Z') (hc : F.coord Z = F.coord Z') : Z = Z' := by
  unfold Selected at h h'
  rw [hc] at h
  exact Option.some.inj (h.symm.trans h')

/-- **3a (weave), closure.** The selected set is closed under both parents. -/
theorem selected_parent {K : Finset B} {Z l : B} (h : Selected F votes K Z)
    (hl : F.pa Z = some l ∨ F.pb Z = some l) : Selected F votes K l := by
  unfold Selected at h ⊢
  obtain ⟨t, x, hco⟩ : ∃ t x, F.coord Z = (t, x) := ⟨_, _, rfl⟩
  rw [hco] at h
  cases t with
  | zero =>
    simp only [sel, selL, Option.some.injEq] at h
    subst h
    simp [F.pa_gen, F.pb_gen] at hl
  | succ t =>
    simp only [sel, selL] at h
    obtain ⟨hm, -⟩ := pick_spec h
    obtain ⟨-, -, hpa, hpb⟩ := Finset.mem_filter.1 hm
    rcases hl with hl | hl
    · rw [hl] at hpa
      have hc := selL_coord F votes t x l hpa.symm
      rw [hc]; exact hpa.symm
    · rw [hl] at hpb
      have hc := selL_coord F votes t (x + 1) l hpb.symm
      rw [hc]; exact hpb.symm

/-! ### 3b. Monotonicity -/

theorem card_filter_mono {T : Finset B} {Z Z' : B} (h : F.pa Z = some Z' ∨ F.pb Z = some Z') :
    (T.filter fun Y => RefPast F votes Y Z).card ≤ (T.filter fun Y => RefPast F votes Y Z').card := by
  apply Finset.card_le_card
  intro Y hY
  rw [Finset.mem_filter] at hY ⊢
  refine ⟨hY.1, Relation.ReflTransGen.tail hY.2 ?_⟩
  rcases h with h | h
  · exact Or.inl h
  · exact Or.inr (Or.inl h)

/-- **3b (monotonicity).** `w Z ≤ w (parent of Z)`, for either parent. -/
theorem weight_mono (K : Finset B) {Z Z' : B} (h : F.pa Z = some Z' ∨ F.pb Z = some Z') :
    weight F votes K Z ≤ weight F votes K Z' := card_filter_mono F votes h

/-! ### 3c. Withheld-fork safety -/

/-- Honest support: the number of honest blocks whose reference past contains `Z`. -/
noncomputable def hsup (S : Finset B) (Z : B) : ℕ := (S.filter fun Y => RefPast F votes Y Z).card

theorem hsup_mono (S : Finset B) {Z Z' : B} (h : F.pa Z = some Z' ∨ F.pb Z = some Z') :
    hsup F votes S Z ≤ hsup F votes S Z' := card_filter_mono F votes h

theorem refPast_closed {S : Finset B}
    (hpar : ∀ Y ∈ S, ∀ Z, F.pa Y = some Z ∨ F.pb Y = some Z → Z ∈ S)
    (hvote : ∀ Y ∈ S, ∀ Z ∈ votes Y, Z ∈ S) {Y Z : B} (hY : Y ∈ S)
    (h : RefPast F votes Y Z) : Z ∈ S := by
  induction h with
  | refl => exact hY
  | tail _ hstep ih =>
    rcases hstep with h | h | h
    · exact hpar _ ih _ (Or.inl h)
    · exact hpar _ ih _ (Or.inr h)
    · exact hvote _ ih _ h

theorem anc_support {S : Finset B}
    (hpar : ∀ Y ∈ S, ∀ Z, F.pa Y = some Z ∨ F.pb Y = some Z → Z ∈ S)
    {Z Z' : B} (hZ : Z ∈ S) (h : F.Anc Z Z') : Z' ∈ S ∧ hsup F votes S Z ≤ hsup F votes S Z' := by
  induction h with
  | refl => exact ⟨hZ, le_rfl⟩
  | tail _ hstep ih => exact ⟨hpar _ ih.1 _ hstep, ih.2.trans (hsup_mono F votes S hstep)⟩

/-- **3c (withheld-fork safety).**  `K = S ∪ A`, `S` honest (conflict-free, closed under
parents and votes), `A` adversarial.  Every `Z ∈ S` whose honest support exceeds `#A` is
selected at its coordinate, and so is every ancestor of `Z`.

(`hdisj` and "S contains genesis" are not needed by the proof: a conflicting block of `A`
only has to differ from `Z`, and genesis is selected unconditionally.) -/
theorem withheld_fork_safety (S A : Finset B)
    (hWF : ∀ Y ∈ S ∪ A, WF F Y)
    (_hdisj : Disjoint S A)
    (hconf : ∀ Y ∈ S, ∀ Y' ∈ S, F.coord Y = F.coord Y' → Y = Y')
    (hpar : ∀ Y ∈ S, ∀ Z, F.pa Y = some Z ∨ F.pb Y = some Z → Z ∈ S)
    (hvote : ∀ Y ∈ S, ∀ Z ∈ votes Y, Z ∈ S) :
    ∀ Z ∈ S, A.card < hsup F votes S Z →
      sel F votes (S ∪ A) (F.coord Z) = some Z ∧
        ∀ Z', F.Anc Z Z' → sel F votes (S ∪ A) (F.coord Z') = some Z' := by
  have key : ∀ (n : ℕ) (x : ZMod P) (Z : B), Z ∈ S → F.coord Z = (n, x) →
      A.card < hsup F votes S Z → selL F votes (S ∪ A) n x = some Z := by
    intro n
    induction n with
    | zero =>
      intro x Z hZ hc _
      have := (hWF Z (Finset.mem_union_left _ hZ)).eq_gen F hc
      subst this
      simp [selL]
    | succ n ih =>
      intro x Z hZ hc hh
      obtain ⟨l, r, hpa, hpb, hl, hr, -, -, -, -⟩ :=
        (hWF Z (Finset.mem_union_left _ hZ)).cases_succ F hc
      have hlS := hpar Z hZ l (Or.inl hpa)
      have hrS := hpar Z hZ r (Or.inr hpb)
      have hl' := ih x l hlS hl
        (lt_of_lt_of_le hh (hsup_mono F votes S (Or.inl hpa)))
      have hr' := ih (x + 1) r hrS hr
        (lt_of_lt_of_le hh (hsup_mono F votes S (Or.inr hpb)))
      simp only [selL]
      apply pick_eq_of_unique
      · rw [Finset.mem_filter]
        exact ⟨Finset.mem_union_left _ hZ, hc, by rw [hl', hpa], by rw [hr', hpb]⟩
      · intro Z' hZ' hne
        obtain ⟨hZ'K, hZ'c, -, -⟩ := Finset.mem_filter.1 hZ'
        have hZ'S : Z' ∉ S := by
          intro hmem
          exact hne (hconf Z' hmem Z hZ (hZ'c.trans hc.symm))
        have hZ'A : Z' ∈ A := by
          rcases Finset.mem_union.1 hZ'K with h | h
          · exact absurd h hZ'S
          · exact h
        have h1 : weight F votes (S ∪ A) Z' ≤ A.card := by
          unfold weight
          apply le_trans (Finset.card_le_card (t := A) ?_) le_rfl
          intro Y hY
          obtain ⟨hYK, hYr⟩ := Finset.mem_filter.1 hY
          rcases Finset.mem_union.1 hYK with hYS | hYA
          · exact absurd (refPast_closed F votes hpar hvote hYS hYr) hZ'S
          · exact hYA
        have h2 : hsup F votes S Z ≤ weight F votes (S ∪ A) Z := by
          unfold hsup weight
          apply Finset.card_le_card
          intro Y hY
          obtain ⟨hYS, hYr⟩ := Finset.mem_filter.1 hY
          exact Finset.mem_filter.2 ⟨Finset.mem_union_left _ hYS, hYr⟩
        omega
  intro Z hZ hh
  refine ⟨key _ _ Z hZ rfl hh, ?_⟩
  intro Z' hanc
  obtain ⟨hZ'S, hsupZ'⟩ := anc_support F votes hpar hZ hanc
  exact key _ _ Z' hZ'S rfl (lt_of_lt_of_le hh hsupZ')

/-! ### 3d. Cone size -/

/-- Coordinates of the descendants of `(t,x)` at layer `t+m`: `(t+m, x-j)`, `0 ≤ j ≤ m`. -/
def coneCoords (t : ℕ) (x : ZMod P) (m : ℕ) : Finset (Coord P) :=
  (Finset.range (m + 1)).image fun j : ℕ => (t + m, x - (j : ZMod P))

/-- Coordinates of the descendants within `k` layers (including `(t,x)` itself). -/
def coneUpTo (t : ℕ) (x : ZMod P) (k : ℕ) : Finset (Coord P) :=
  (Finset.range (k + 1)).biUnion (coneCoords t x)

theorem card_coneCoords (t : ℕ) (x : ZMod P) (m : ℕ) :
    (coneCoords t x m).card = min (m + 1) P := by
  have hP : 0 < P := Nat.pos_of_ne_zero (NeZero.ne P)
  have himg : coneCoords t x m =
      (Finset.range (min (m + 1) P)).image fun j : ℕ => (t + m, x - (j : ZMod P)) := by
    unfold coneCoords
    ext c
    simp only [Finset.mem_image, Finset.mem_range]
    constructor
    · rintro ⟨j, hj, rfl⟩
      refine ⟨j % P, ?_, ?_⟩
      · have := Nat.mod_lt j hP
        have := Nat.mod_le j P
        omega
      · simp [ZMod.natCast_mod]
    · rintro ⟨j, hj, rfl⟩
      exact ⟨j, lt_of_lt_of_le hj (min_le_left _ _), rfl⟩
  rw [himg, Finset.card_image_of_injOn, Finset.card_range]
  intro a ha b hb hab
  simp only [Finset.coe_range, Set.mem_Iio] at ha hb
  simp only [Prod.mk.injEq, true_and] at hab
  have h1 : ((a : ℕ) : ZMod P) = ((b : ℕ) : ZMod P) := by
    have := sub_right_injective hab
    exact this
  have h2 := (ZMod.natCast_eq_natCast_iff' _ _ _).1 h1
  have hap : a < P := lt_of_lt_of_le ha (min_le_right _ _)
  have hbp : b < P := lt_of_lt_of_le hb (min_le_right _ _)
  rwa [Nat.mod_eq_of_lt hap, Nat.mod_eq_of_lt hbp] at h2

theorem card_coneUpTo (t : ℕ) (x : ZMod P) (k : ℕ) (hk : k + 1 ≤ P) :
    (coneUpTo t x k).card = (k + 1) * (k + 2) / 2 := by
  unfold coneUpTo
  rw [Finset.card_biUnion]
  · have : ∀ m ∈ Finset.range (k + 1), (coneCoords t x m).card = m + 1 := by
      intro m hm
      rw [card_coneCoords]
      have := Finset.mem_range.1 hm
      omega
    rw [Finset.sum_congr rfl this]
    have key : ∀ k : ℕ, (∑ m ∈ Finset.range (k + 1), (m + 1)) * 2 = (k + 1) * (k + 2) := by
      intro k
      induction k with
      | zero => simp
      | succ k ih => rw [Finset.sum_range_succ, add_mul, ih]; ring
    have := key k
    omega
  · intro a ha b hb hab
    show Disjoint (coneCoords t x a) (coneCoords t x b)
    rw [Finset.disjoint_left]
    intro c hca hcb
    simp only [coneCoords, Finset.mem_image] at hca hcb
    obtain ⟨j, -, rfl⟩ := hca
    obtain ⟨j', -, h⟩ := hcb
    simp only [Prod.mk.injEq] at h
    omega

/-- `k (k+3) / 2 + 1` descendants (including the block itself) within `k` layers. -/
theorem cone_count (k : ℕ) : (k + 1) * (k + 2) / 2 = k * (k + 3) / 2 + 1 := by
  have : (k + 1) * (k + 2) = k * (k + 3) + 2 := by ring
  omega

/-- Ancestors of a well-formed block at prescribed coordinates exist (any frame). -/
theorem exists_anc_coord {Y : B} (hY : WF F Y) {T : ℕ} {y : ZMod P} (hc : F.coord Y = (T, y))
    {i j : ℕ} (hij : i + j ≤ T) :
    ∃ Z', F.Anc Y Z' ∧ F.coord Z' = (T - (i + j), y + (j : ZMod P)) := by
  obtain ⟨d, hd⟩ := walk_exists F (w := List.replicate i false ++ List.replicate j true) hY hc
    (by simpa using hij)
  refine ⟨d, (anc_iff_walk F).2 ⟨_, hd⟩, ?_⟩
  obtain ⟨-, h2⟩ := walk_coord F hY hc hd
  simpa [List.count_append, List.count_replicate] using h2

/-- Ancestors of a member of a parent-closed set lie in it. -/
theorem anc_mem {S : Finset B}
    (hpar : ∀ Y ∈ S, ∀ Z, F.pa Y = some Z ∨ F.pb Y = some Z → Z ∈ S)
    {Y Z : B} (hY : Y ∈ S) (h : F.Anc Y Z) : Z ∈ S := by
  induction h with
  | refl => exact hY
  | tail _ hstep ih => exact hpar _ ih _ hstep

theorem anc_refPast {Y Z : B} (h : F.Anc Y Z) : RefPast F votes Y Z := by
  induction h with
  | refl => exact Relation.ReflTransGen.refl
  | tail _ hstep ih =>
    refine Relation.ReflTransGen.tail ih ?_
    rcases hstep with h | h
    · exact Or.inl h
    · exact Or.inr (Or.inl h)

/-- **3d (cone lower bound).** If the honest weave is complete up to layer `t+k`
(`k < P`), an honest block at `(t,x)` has honest support at least `k(k+3)/2 + 1`
(itself plus `k(k+3)/2` descendants).  No assumption on votes is needed for this
direction; with no votes it is an equality for the complete weave. -/
theorem cone_support (S : Finset B)
    (hWF : ∀ Y ∈ S, WF F Y)
    (hconf : ∀ Y ∈ S, ∀ Y' ∈ S, F.coord Y = F.coord Y' → Y = Y')
    (hpar : ∀ Y ∈ S, ∀ Z, F.pa Y = some Z ∨ F.pb Y = some Z → Z ∈ S)
    {Z : B} (hZ : Z ∈ S) {t : ℕ} {x : ZMod P} (hc : F.coord Z = (t, x)) {k : ℕ}
    (hk : k + 1 ≤ P) (hcomp : ∀ c : Coord P, c.1 ≤ t + k → ∃ Y ∈ S, F.coord Y = c) :
    k * (k + 3) / 2 + 1 ≤ hsup F votes S Z := by
  rw [← cone_count, ← card_coneUpTo t x k hk]
  let T := S.filter fun Y => F.coord Y ∈ coneUpTo t x k
  have himg : T.image F.coord = coneUpTo t x k := by
    ext c
    simp only [T, Finset.mem_image, Finset.mem_filter]
    constructor
    · rintro ⟨Y, ⟨-, hY⟩, rfl⟩; exact hY
    · intro hcmem
      have hle : c.1 ≤ t + k := by
        simp only [coneUpTo, coneCoords, Finset.mem_biUnion, Finset.mem_image,
          Finset.mem_range] at hcmem
        obtain ⟨m, hm, j, -, rfl⟩ := hcmem
        simp only; omega
      obtain ⟨Y, hYS, hYc⟩ := hcomp c hle
      exact ⟨Y, ⟨hYS, hYc ▸ hcmem⟩, hYc⟩
  have hinj : Set.InjOn F.coord (T : Set B) := by
    intro Y hY Y' hY' h
    exact hconf Y (Finset.mem_filter.1 hY).1 Y' (Finset.mem_filter.1 hY').1 h
  have hcard : T.card = (coneUpTo t x k).card := by
    rw [← himg, Finset.card_image_of_injOn hinj]
  rw [← hcard]
  unfold hsup
  apply Finset.card_le_card
  intro Y hY
  obtain ⟨hYS, hYcone⟩ := Finset.mem_filter.1 hY
  refine Finset.mem_filter.2 ⟨hYS, ?_⟩
  simp only [coneUpTo, coneCoords, Finset.mem_biUnion, Finset.mem_image, Finset.mem_range] at hYcone
  obtain ⟨m, hm, j, hj, hYc⟩ := hYcone
  obtain ⟨Z', hanc, hZ'c⟩ := exists_anc_coord F (hWF Y hYS)
    (T := t + m) (y := x - (j : ZMod P)) (by rw [hYc]) (i := m - j) (j := j) (by omega)
  have hZ'S := anc_mem F hpar hYS hanc
  have hcc : F.coord Z' = F.coord Z := by
    rw [hZ'c, hc]
    refine Prod.ext ?_ ?_
    · simp only; omega
    · simp only; ring
  have := hconf Z' hZ'S Z hZ hcc
  subst this
  exact anc_refPast F votes hanc

/-- **3d (combined with 3c).** A complete honest weave up to layer `t+k` (`k < P`):
a block at layer `t` is selected, and so are its ancestors, whenever `#A ≤ k(k+3)/2`.
(Votes are allowed; they only add support.) -/
theorem cone_safety (S A : Finset B)
    (hWF : ∀ Y ∈ S ∪ A, WF F Y)
    (hdisj : Disjoint S A)
    (hconf : ∀ Y ∈ S, ∀ Y' ∈ S, F.coord Y = F.coord Y' → Y = Y')
    (hpar : ∀ Y ∈ S, ∀ Z, F.pa Y = some Z ∨ F.pb Y = some Z → Z ∈ S)
    (hvote : ∀ Y ∈ S, ∀ Z ∈ votes Y, Z ∈ S)
    {Z : B} (hZ : Z ∈ S) {t : ℕ} {x : ZMod P} (hc : F.coord Z = (t, x)) {k : ℕ}
    (hk : k + 1 ≤ P) (hcomp : ∀ c : Coord P, c.1 ≤ t + k → ∃ Y ∈ S, F.coord Y = c)
    (hA : A.card ≤ k * (k + 3) / 2) :
    sel F votes (S ∪ A) (F.coord Z) = some Z ∧
      ∀ Z', F.Anc Z Z' → sel F votes (S ∪ A) (F.coord Z') = some Z' := by
  have hs := cone_support F votes S (fun Y hY => hWF Y (Finset.mem_union_left _ hY)) hconf hpar
    hZ hc hk hcomp
  exact withheld_fork_safety F votes S A hWF hdisj hconf hpar hvote Z hZ (by omega)

/-! #### The descendants in the complete model are exactly the cone -/

/-- Fixed tie-break order on model blocks: lexicographic on `(t, x.val, adv)`. -/
instance blkLinearOrder (P : ℕ) [NeZero P] : LinearOrder (Blk P) :=
  LinearOrder.lift' (fun b : Blk P => toLex (b.t, toLex ((b.x).val, b.adv)))
    (by
      intro a b h
      obtain ⟨t, x, s⟩ := a
      obtain ⟨t', x', s'⟩ := b
      simp only [toLex_inj, Prod.mk.injEq] at h
      obtain ⟨h1, h2, h3⟩ := h
      have := ZMod.val_injective P h2
      subst h1; subst this; subst h3; rfl)



/-- In the model with no votes, `RefPast` is the ancestor relation. -/
theorem refPast_novotes_iff {Y Z : B} : RefPast F (fun _ => ∅) Y Z ↔ F.Anc Y Z := by
  constructor
  · intro h
    induction h with
    | refl => exact Relation.ReflTransGen.refl
    | tail _ hstep ih =>
      refine Relation.ReflTransGen.tail ih ?_
      rcases hstep with h | h | h
      · exact Or.inl h
      · exact Or.inr h
      · simp at h
  · exact anc_refPast F _

theorem walk_tag {P : ℕ} [NeZero P] (s : Bool) (w : List Bool) :
    ∀ (Y d : Blk P), (modelFrame P).walk (s :: w) Y = some d → d.adv = false := by
  induction w generalizing s with
  | nil =>
    intro Y d h
    obtain ⟨t, x, a⟩ := Y
    cases t <;> cases s <;> simp [Frame.walk, Frame.step, modelFrame, Blk.pa, Blk.pb] at h <;>
      rw [← h]
  | cons s' w ih =>
    intro Y d h
    obtain ⟨e, -, he⟩ := Option.bind_eq_some_iff.1 (show
      ((modelFrame P).step s Y).bind ((modelFrame P).walk (s' :: w)) = some d from h)
    exact ih s' e d he

/-- **3d, exactness.** In the canonical model with no votes, the descendants of the honest
block at `(t,x)` at layer `t+m+1` are exactly the blocks at coordinates `(t+m+1, x-j)`,
`0 ≤ j ≤ m+1`. -/
theorem model_descendants (t m : ℕ) (x y : ZMod P) (a : Bool) :
    RefPast (modelFrame P) (fun _ => ∅) ⟨t + m + 1, y, a⟩ ⟨t, x, false⟩ ↔
      (t + m + 1, y) ∈ coneCoords t x (m + 1) := by
  rw [refPast_novotes_iff]
  have hY : WF (modelFrame P) ⟨t + m + 1, y, a⟩ := model_wf _ _ _ (by simp)
  simp only [coneCoords, Finset.mem_image, Finset.mem_range]
  constructor
  · intro h
    obtain ⟨w, hw⟩ := ((anc_iff_walk _).1 h)
    obtain ⟨h1, h2⟩ := walk_coord (modelFrame P) hY (t := t + m + 1) (x := y) rfl hw
    simp only [modelFrame, Prod.mk.injEq] at h2
    obtain ⟨h3, h4⟩ := h2
    refine ⟨w.count true, ?_, ?_⟩
    · have := count_false_add_count_true w
      have := List.count_le_length (a := true) (l := w)
      omega
    · have : w.length = m + 1 := by omega
      simp only [Prod.mk.injEq]
      refine ⟨by omega, ?_⟩
      rw [h4]; ring
  · rintro ⟨j, hj, he⟩
    simp only [Prod.mk.injEq] at he
    obtain ⟨he1, he2⟩ := he
    obtain ⟨Z', hanc, hZ'c⟩ := exists_anc_coord (modelFrame P) hY (T := t + m + 1) (y := y)
      rfl (i := m + 1 - j) (j := j) (by omega)
    obtain ⟨w, hw⟩ := ((anc_iff_walk _).1 hanc)
    have hwl : w ≠ [] := by
      rintro rfl
      simp [Frame.walk] at hw
      subst hw
      simp [modelFrame] at hZ'c
      omega
    obtain ⟨s, w', rfl⟩ := List.exists_cons_of_ne_nil hwl
    have htag := walk_tag s w' _ _ hw
    have : Z' = ⟨t, x, false⟩ := by
      obtain ⟨t', x', a'⟩ := Z'
      simp only [modelFrame, Prod.mk.injEq] at hZ'c
      simp only [Blk.mk.injEq]
      refine ⟨by omega, ?_, htag⟩
      rw [hZ'c.2, ← he2]; ring
    subst this
    exact hanc

/-! ### 3e. A concrete instance of 3c with a non-empty adversary

`P = 2`.  Honest blocks: all `⟨t, x, false⟩` with `t ≤ 2`.  Adversary: two twin blocks at
layer 1.  Block order: lexicographic on `(t, x.val, adv)`. -/

section Ex
instance : NeZero (2 : ℕ) := ⟨by norm_num⟩

def exS : Finset (Blk 2) :=
  ((Finset.range 3 ×ˢ (Finset.univ : Finset (ZMod 2))) ×ˢ ({false} : Finset Bool)).image
    fun p => ⟨p.1.1, p.1.2, p.2⟩

def exA : Finset (Blk 2) := {⟨1, 0, true⟩, ⟨1, 1, true⟩}

theorem mem_exS {b : Blk 2} : b ∈ exS ↔ b.t < 3 ∧ b.adv = false := by
  obtain ⟨t, x, a⟩ := b
  simp only [exS, Finset.mem_image, Finset.mem_product, Finset.mem_range, Finset.mem_univ,
    and_true, Finset.mem_singleton, Prod.exists, Blk.mk.injEq]
  constructor
  · rintro ⟨t', x', a', ⟨h1, h2⟩, rfl, rfl, rfl⟩; exact ⟨h1, h2⟩
  · rintro ⟨h1, h2⟩; exact ⟨t, x, a, ⟨h1, h2⟩, rfl, rfl, rfl⟩

/-- **3e.** The hypotheses of 3c hold for `K = exS ∪ exA`, and `exA` is non-empty
(each twin conflicts with an honest block); the honest block at `(1,0)` is selected. -/
theorem exInstance :
    exA.Nonempty ∧ exA.card = 2 ∧
      sel (modelFrame 2) (fun _ => ∅) (exS ∪ exA) (1, 0) = some ⟨1, 0, false⟩ := by
  have hWF : ∀ Y ∈ exS ∪ exA, WF (modelFrame 2) Y := by
    intro Y hY
    rcases Finset.mem_union.1 hY with h | h
    · obtain ⟨t, x, a⟩ := Y
      have := mem_exS.1 h
      simp only at this
      obtain ⟨-, rfl⟩ := this
      exact model_wf_honest t x
    · simp only [exA, Finset.mem_insert, Finset.mem_singleton] at h
      rcases h with rfl | rfl
      · exact model_wf_adv 0 0
      · exact model_wf_adv 0 1
  have hdisj : Disjoint exS exA := by
    rw [Finset.disjoint_left]
    intro b hb ha
    have := (mem_exS.1 hb).2
    simp only [exA, Finset.mem_insert, Finset.mem_singleton] at ha
    rcases ha with rfl | rfl <;> simp at this
  have hconf : ∀ Y ∈ exS, ∀ Y' ∈ exS, (modelFrame 2).coord Y = (modelFrame 2).coord Y' → Y = Y' := by
    intro Y hY Y' hY' h
    obtain ⟨t, x, a⟩ := Y
    obtain ⟨t', x', a'⟩ := Y'
    have h1 := (mem_exS.1 hY).2
    have h2 := (mem_exS.1 hY').2
    simp only [modelFrame, Prod.mk.injEq] at h h1 h2
    obtain ⟨rfl, rfl⟩ := h
    rw [h1, h2]
  have hpar : ∀ Y ∈ exS, ∀ Z, (modelFrame 2).pa Y = some Z ∨ (modelFrame 2).pb Y = some Z →
      Z ∈ exS := by
    intro Y hY Z h
    obtain ⟨t, x, a⟩ := Y
    have := mem_exS.1 hY
    simp only at this
    cases t with
    | zero => simp [modelFrame, Blk.pa, Blk.pb] at h
    | succ t =>
      simp only [modelFrame, Blk.pa, Blk.pb] at h
      rcases h with h | h <;> (obtain rfl := (Option.some.inj h).symm; exact mem_exS.2 ⟨by simp; omega, rfl⟩)
  have hvote : ∀ Y ∈ exS, ∀ Z ∈ (fun _ : Blk 2 => (∅ : Finset (Blk 2))) Y, Z ∈ exS := by
    intro Y _ Z hZ; simp at hZ
  have hZ : (⟨1, 0, false⟩ : Blk 2) ∈ exS := mem_exS.2 ⟨by norm_num, rfl⟩
  have hcomp : ∀ c : Coord 2, c.1 ≤ 1 + 1 → ∃ Y ∈ exS, (modelFrame 2).coord Y = c := by
    intro c hc
    exact ⟨⟨c.1, c.2, false⟩, mem_exS.2 ⟨by simp; omega, rfl⟩, rfl⟩
  have hA : exA.card ≤ 1 * (1 + 3) / 2 := by
    have : exA.card = 2 := by decide
    omega
  refine ⟨⟨_, Finset.mem_insert_self _ _⟩, by decide, ?_⟩
  exact (cone_safety (modelFrame 2) (fun _ => ∅) exS exA hWF hdisj hconf hpar hvote hZ
    (t := 1) (x := 0) rfl (k := 1) (by norm_num) hcomp hA).1

end Ex

end Weave

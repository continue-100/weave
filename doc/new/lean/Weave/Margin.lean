/-
  Weave v2, Part A (round 2): fork choice with *vote-closed eligibility*, the margin theorem
  and the lock-in theorem.

  Everything is stated over an abstract schedule `MF` (coordinates `C`, parent coordinates
  `cl`, `cr`, layers), so nothing depends on `ZMod P`; this is what makes it valid under
  expansion (see `Elastic.lean`).

  New rule: a candidate at `c` is eligible only if *both parents and every vote* are already
  selected (at their own coordinates).  Unlike `ForkChoice.lean` we do NOT assume that honest
  blocks reference only honest blocks.
-/
import Weave.ForkChoice

namespace Weave
namespace Margin

open scoped Classical

/-- An abstract schedule and block universe.  Besides data, the only fields are the genesis
convention `coord_gen` and the monotonicity of parent coordinates (`layer (cl c) + 1 = layer c`
for `layer c > 0`), i.e. a property of the *schedule*, not of blocks. -/
structure MF (C B : Type) where
  layer : C → ℕ
  cl : C → C
  cr : C → C
  coord : B → C
  pa : B → Option B
  pb : B → Option B
  votes : B → Finset B
  gen : C → B
  coord_gen : ∀ c, layer c = 0 → coord (gen c) = c
  layer_cl : ∀ c, 0 < layer c → layer (cl c) + 1 = layer c
  layer_cr : ∀ c, 0 < layer c → layer (cr c) + 1 = layer c

variable {C B : Type} [DecidableEq C] [LinearOrder B] (M : MF C B)

/-- Local validity of a block (a hypothesis on blocks, checkable on the header). -/
def Valid (Y : B) : Prop :=
  (M.layer (M.coord Y) = 0 ∧ Y = M.gen (M.coord Y) ∧ M.pa Y = none ∧ M.pb Y = none ∧
      M.votes Y = ∅) ∨
  (0 < M.layer (M.coord Y) ∧ ∃ l r, M.pa Y = some l ∧ M.pb Y = some r ∧
      M.coord l = M.cl (M.coord Y) ∧ M.coord r = M.cr (M.coord Y) ∧
      ∀ v ∈ M.votes Y, M.layer (M.coord v) < M.layer (M.coord Y))

/-- Genesis blocks are valid. -/
def GenValid : Prop := ∀ c, M.layer c = 0 → Valid M (M.gen c)

/-- One reference step. -/
def mRef (Y Z : B) : Prop := M.pa Y = some Z ∨ M.pb Y = some Z ∨ Z ∈ M.votes Y

/-- Reference past. -/
def mRefPast (Y Z : B) : Prop := Relation.ReflTransGen (mRef M) Y Z

/-- Unit-work weight. -/
noncomputable def mweight (K : Finset B) (Z : B) : ℕ := (K.filter fun Y => mRefPast M Y Z).card

/-! ### A1. The selection -/

/-- Eligibility of `Z` at coordinate `c` given a selection `σ`: both parents exist and are
selected, and every vote lies below and is selected. -/
def Cand (σ : C → Option B) (c : C) (Z : B) : Prop :=
  M.coord Z = c ∧ (∃ l, M.pa Z = some l ∧ σ (M.cl c) = some l) ∧
    (∃ r, M.pb Z = some r ∧ σ (M.cr c) = some r) ∧
    ∀ v ∈ M.votes Z, M.layer (M.coord v) < M.layer c ∧ σ (M.coord v) = some v

/-- `σ` is the selection for `K`. -/
def IsSel (K : Finset B) (σ : C → Option B) : Prop :=
  (∀ c, M.layer c = 0 → σ c = some (M.gen c)) ∧
  ∀ c, 0 < M.layer c → σ c = pick (mweight M K) (K.filter (Cand M σ c))

theorem cand_congr {σ τ : C → Option B} {c : C} (hc : 0 < M.layer c)
    (h : ∀ d, M.layer d < M.layer c → σ d = τ d) (Z : B) : Cand M σ c Z ↔ Cand M τ c Z := by
  have hl : M.layer (M.cl c) < M.layer c := by have := M.layer_cl c hc; omega
  have hr : M.layer (M.cr c) < M.layer c := by have := M.layer_cr c hc; omega
  unfold Cand
  rw [h _ hl, h _ hr]
  constructor
  · rintro ⟨h1, h2, h3, h4⟩
    exact ⟨h1, h2, h3, fun v hv => ⟨(h4 v hv).1, by rw [← h _ (h4 v hv).1]; exact (h4 v hv).2⟩⟩
  · rintro ⟨h1, h2, h3, h4⟩
    exact ⟨h1, h2, h3, fun v hv => ⟨(h4 v hv).1, by rw [h _ (h4 v hv).1]; exact (h4 v hv).2⟩⟩

/-- Fuel-indexed selection. -/
noncomputable def selN (K : Finset B) : ℕ → C → Option B
  | 0, _ => none
  | n + 1, c =>
    if M.layer c = 0 then some (M.gen c)
    else pick (mweight M K) (K.filter (Cand M (selN K n) c))

theorem selN_indep (K : Finset B) : ∀ (k : ℕ) (c : C), M.layer c = k →
    ∀ n m, k < n → k < m → selN M K n c = selN M K m c := by
  intro k
  induction k using Nat.strong_induction_on with
  | _ k ih =>
    intro c hc n m hn hm
    obtain ⟨n, rfl⟩ : ∃ n', n = n' + 1 := ⟨n - 1, by omega⟩
    obtain ⟨m, rfl⟩ : ∃ m', m = m' + 1 := ⟨m - 1, by omega⟩
    simp only [selN]
    by_cases h0 : M.layer c = 0
    · simp [h0]
    · simp only [h0, if_false]
      have hpos : 0 < M.layer c := Nat.pos_of_ne_zero h0
      have : K.filter (Cand M (selN M K n) c) = K.filter (Cand M (selN M K m) c) := by
        apply Finset.filter_congr
        intro Z _
        apply cand_congr M hpos
        intro d hd
        exact ih (M.layer d) (by omega) d rfl n m (by omega) (by omega)
      rw [this]

/-- The selection of `K`. -/
noncomputable def sel (K : Finset B) (c : C) : Option B := selN M K (M.layer c + 1) c

theorem sel_eq (K : Finset B) (c : C) :
    sel M K c = if M.layer c = 0 then some (M.gen c)
      else pick (mweight M K) (K.filter (Cand M (sel M K) c)) := by
  unfold sel
  conv_lhs => rw [selN]
  by_cases h0 : M.layer c = 0
  · simp [h0]
  · simp only [h0, if_false]
    have hpos : 0 < M.layer c := Nat.pos_of_ne_zero h0
    have : K.filter (Cand M (selN M K (M.layer c)) c) = K.filter (Cand M (fun d => selN M K (M.layer d + 1) d) c) := by
      apply Finset.filter_congr
      intro Z _
      apply cand_congr M hpos
      intro d hd
      exact selN_indep M K (M.layer d) d rfl _ _ (by omega) (by omega)
    rw [this]

/-- **A1 (existence).** `sel K` is a selection. -/
theorem isSel_sel (K : Finset B) : IsSel M K (sel M K) := by
  refine ⟨fun c hc => ?_, fun c hc => ?_⟩
  · rw [sel_eq, if_pos hc]
  · rw [sel_eq, if_neg (by omega)]

/-- **A1 (uniqueness).** Any selection equals `sel K`. -/
theorem isSel_unique {K : Finset B} {σ : C → Option B} (h : IsSel M K σ) : σ = sel M K := by
  funext c
  have : ∀ k c, M.layer c = k → σ c = sel M K c := by
    intro k
    induction k using Nat.strong_induction_on with
    | _ k ih =>
      intro c hc
      rw [sel_eq]
      by_cases h0 : M.layer c = 0
      · rw [if_pos h0]; exact h.1 c h0
      · rw [if_neg h0, h.2 c (Nat.pos_of_ne_zero h0)]
        have : K.filter (Cand M σ c) = K.filter (Cand M (sel M K) c) := by
          apply Finset.filter_congr
          intro Z _
          apply cand_congr M (Nat.pos_of_ne_zero h0)
          intro d hd
          exact ih (M.layer d) (by omega) d rfl
        rw [this]
  exact this _ c rfl

/-! ### A2. The selected set is a consistent history -/

theorem sel_coord {K : Finset B} {c : C} {Z : B} (h : sel M K c = some Z) : M.coord Z = c := by
  rw [sel_eq] at h
  by_cases h0 : M.layer c = 0
  · rw [if_pos h0] at h
    obtain rfl := Option.some.inj h
    exact M.coord_gen c h0
  · rw [if_neg h0] at h
    exact (Finset.mem_filter.1 (pick_spec h).1).2.1

/-- Selected at its own coordinate. -/
def Selected (K : Finset B) (Z : B) : Prop := sel M K (M.coord Z) = some Z

/-- One block per coordinate. -/
theorem selected_unique {K : Finset B} {Z Z' : B} (h : Selected M K Z) (h' : Selected M K Z')
    (hc : M.coord Z = M.coord Z') : Z = Z' := by
  unfold Selected at h h'
  rw [hc] at h
  exact Option.some.inj (h.symm.trans h')

/-- **A2.** A selected block at positive layer has both parents and all votes selected;
a selected genesis block has no references (given validity of genesis). -/
theorem selected_ref (hg : GenValid M) {K : Finset B} {Z W : B} (h : Selected M K Z)
    (hr : mRef M Z W) : Selected M K W := by
  unfold Selected at h
  have hs := h
  rw [sel_eq] at hs
  by_cases h0 : M.layer (M.coord Z) = 0
  · rw [if_pos h0] at hs
    have hZ : Z = M.gen (M.coord Z) := (Option.some.inj hs).symm
    have hv := hg _ h0
    rw [← hZ] at hv
    rcases hv with ⟨-, -, hpa, hpb, hvo⟩ | ⟨hpos, -⟩
    · rcases hr with hr | hr | hr
      · rw [hpa] at hr; simp at hr
      · rw [hpb] at hr; simp at hr
      · rw [hvo] at hr; simp at hr
    · omega
  · rw [if_neg h0] at hs
    obtain ⟨hm, -⟩ := pick_spec hs
    obtain ⟨-, -, ⟨l, hl, hsl⟩, ⟨r, hr', hsr⟩, hv⟩ := Finset.mem_filter.1 hm
    unfold Selected
    rcases hr with hr | hr | hr
    · rw [hl] at hr
      obtain rfl := Option.some.inj hr
      rw [sel_coord M hsl]; exact hsl
    · rw [hr'] at hr
      obtain rfl := Option.some.inj hr
      rw [sel_coord M hsr]; exact hsr
    · have := (hv W hr).2
      rw [sel_coord M this]; exact this

theorem selected_refPast (hg : GenValid M) {K : Finset B} {Z W : B} (h : Selected M K Z)
    (hr : mRefPast M Z W) : Selected M K W := by
  induction hr with
  | refl => exact h
  | tail _ hs ih => exact selected_ref M hg ih hs

/-! ### Margin theorem -/

/-- `Against Z Y`: the reference past of `Y` contains a block conflicting with one of `Z`'s. -/
def Against (Z Y : B) : Prop :=
  ∃ W U, mRefPast M Y W ∧ mRefPast M Z U ∧ M.coord W = M.coord U ∧ W ≠ U

/-- Number of blocks of `K` that oppose `Z`. -/
noncomputable def against (K : Finset B) (Z : B) : ℕ := (K.filter (Against M Z)).card

theorem mweight_le_of_refPast (K : Finset B) {Z U : B} (h : mRefPast M Z U) :
    mweight M K Z ≤ mweight M K U := by
  apply Finset.card_le_card
  intro Y hY
  rw [Finset.mem_filter] at hY ⊢
  exact ⟨hY.1, hY.2.trans h⟩

theorem mweight_mono_set {K V : Finset B} (h : K ⊆ V) (Z : B) : mweight M K Z ≤ mweight M V Z :=
  Finset.card_le_card (Finset.filter_subset_filter _ h)

theorem mweight_le_against (K : Finset B) {Z U W : B} (hU : mRefPast M Z U)
    (hc : M.coord W = M.coord U) (hne : W ≠ U) : mweight M K W ≤ against M K Z := by
  apply Finset.card_le_card
  intro Y hY
  rw [Finset.mem_filter] at hY ⊢
  exact ⟨hY.1, W, U, hY.2, hU, hc, hne⟩

/-- **A3 (margin theorem).** -/
theorem margin (K : Finset B) (Z : B)
    (hV : ∀ Y ∈ K, Valid M Y) (hR : ∀ U, mRefPast M Z U → U ∈ K)
    (hconf : ∀ U U', mRefPast M Z U → mRefPast M Z U' → M.coord U = M.coord U' → U = U')
    (hm : against M K Z < mweight M K Z) :
    ∀ U, mRefPast M Z U → sel M K (M.coord U) = some U := by
  have key : ∀ n U, M.layer (M.coord U) = n → mRefPast M Z U → sel M K (M.coord U) = some U := by
    intro n
    induction n using Nat.strong_induction_on with
    | _ n ih =>
      intro U hn hU
      have hUK := hR U hU
      rw [sel_eq]
      rcases hV U hUK with ⟨h0, hUg, -, -, -⟩ | ⟨hpos, l, r, hpa, hpb, hl, hr, hv⟩
      · rw [if_pos h0]; exact congrArg some hUg.symm
      · rw [if_neg (by omega)]
        have hlR : mRefPast M Z l := hU.tail (Or.inl hpa)
        have hrR : mRefPast M Z r := hU.tail (Or.inr (Or.inl hpb))
        have hll := M.layer_cl _ hpos
        have hrl := M.layer_cr _ hpos
        have sl : sel M K (M.cl (M.coord U)) = some l := by
          rw [← hl]; exact ih _ (by rw [hl]; omega) l rfl hlR
        have sr : sel M K (M.cr (M.coord U)) = some r := by
          rw [← hr]; exact ih _ (by rw [hr]; omega) r rfl hrR
        apply pick_eq_of_unique
        · rw [Finset.mem_filter]
          refine ⟨hUK, rfl, ⟨l, hpa, sl⟩, ⟨r, hpb, sr⟩, fun v hvm => ⟨hv v hvm, ?_⟩⟩
          exact ih _ (by have := hv v hvm; omega) v rfl (hU.tail (Or.inr (Or.inr hvm)))
        · intro W hW hne
          obtain ⟨-, hWc, -⟩ := Finset.mem_filter.1 hW
          have h1 := mweight_le_against M K hU hWc hne
          have h2 := mweight_le_of_refPast M K hU
          omega
  intro U hU
  exact key _ U rfl hU

theorem refPast_closed {S : Finset B} (hS : ∀ Y ∈ S, ∀ W, mRef M Y W → W ∈ S) {Y W : B}
    (hY : Y ∈ S) (h : mRefPast M Y W) : W ∈ S := by
  induction h with
  | refl => exact hY
  | tail _ hs ih => exact hS _ ih _ hs

/-- **A4 (withheld fork).** -/
theorem withheld (S A : Finset B) (Z : B)
    (hV : ∀ Y ∈ S ∪ A, Valid M Y)
    (hS : ∀ Y ∈ S, ∀ W, mRef M Y W → W ∈ S)
    (hconf : ∀ Y ∈ S, ∀ Y' ∈ S, M.coord Y = M.coord Y' → Y = Y')
    (hZ : Z ∈ S) (h : A.card < (S.filter fun Y => mRefPast M Y Z).card) :
    ∀ U, mRefPast M Z U → sel M (S ∪ A) (M.coord U) = some U := by
  have hRS : ∀ U, mRefPast M Z U → U ∈ S := fun U hU => refPast_closed M hS hZ hU
  apply margin M (S ∪ A) Z hV (fun U hU => Finset.mem_union_left _ (hRS U hU))
    (fun U U' hU hU' hc => hconf U (hRS U hU) U' (hRS U' hU') hc)
  have h1 : against M (S ∪ A) Z ≤ A.card := by
    apply Finset.card_le_card
    intro Y hY
    obtain ⟨hYK, W, U, hW, hU, hc, hne⟩ := Finset.mem_filter.1 hY
    rcases Finset.mem_union.1 hYK with hYS | hYA
    · exfalso
      exact hne (hconf W (refPast_closed M hS hYS hW) U (hRS U hU) hc)
    · exact hYA
  have h2 : (S.filter fun Y => mRefPast M Y Z).card ≤ mweight M (S ∪ A) Z := by
    unfold mweight
    apply Finset.card_le_card
    intro Y hY
    obtain ⟨hYS, hYr⟩ := Finset.mem_filter.1 hY
    exact Finset.mem_filter.2 ⟨Finset.mem_union_left _ hYS, hYr⟩
  omega

/-! ### A5. An honestly built block never opposes -/

/-- `Y` is built on the view `V`. -/
def BuiltOn (V : Finset B) (Y : B) : Prop :=
  Valid M Y ∧ 0 < M.layer (M.coord Y) ∧
  (∃ l r, M.pa Y = some l ∧ M.pb Y = some r ∧ sel M V (M.coord l) = some l ∧
      sel M V (M.coord r) = some r) ∧
  (∀ v ∈ M.votes Y, sel M V (M.coord v) = some v) ∧
  (∀ X ∈ V, M.coord X ≠ M.coord Y)

/-- **A5.** -/
theorem built_not_against (hg : GenValid M) (V : Finset B) (Z Y : B) (hY : BuiltOn M V Y)
    (hR : ∀ U, mRefPast M Z U → U ∈ V ∧ sel M V (M.coord U) = some U) : ¬ Against M Z Y := by
  rintro ⟨W, U, hW, hU, hc, hne⟩
  obtain ⟨hUV, hUs⟩ := hR U hU
  obtain ⟨-, -, ⟨l, r, hl, hr, sl, sr⟩, hvs, hnone⟩ := hY
  rcases hW.cases_head with rfl | ⟨W1, h1, hW1⟩
  · exact hnone U hUV hc.symm
  · have hsel : Selected M V W := by
      apply selected_refPast M hg (Z := W1) _ hW1
      rcases h1 with h1 | h1 | h1
      · rw [hl] at h1; obtain rfl := Option.some.inj h1; unfold Selected; rw [sel_coord M sl]; exact sl
      · rw [hr] at h1; obtain rfl := Option.some.inj h1; unfold Selected; rw [sel_coord M sr]; exact sr
      · have := hvs W1 h1
        unfold Selected; rw [sel_coord M this]; exact this
    have hUsel : Selected M V U := hUs
    exact hne (selected_unique M hsel hUsel hc)

/-! ### A6. Lock-in -/

theorem against_bound (Z : B) (K0 V A H : Finset B) (hsub : K0 ⊆ V)
    (hdiff : ∀ Y ∈ V, Y ∉ K0 → Y ∈ A ∨ Y ∈ H)
    (hH : ∀ Y ∈ V, Y ∈ H → ¬ Against M Z Y) :
    against M V Z ≤ against M K0 Z + A.card := by
  have : V.filter (Against M Z) ⊆ K0.filter (Against M Z) ∪ A := by
    intro Y hY
    obtain ⟨hYV, hYa⟩ := Finset.mem_filter.1 hY
    by_cases hK : Y ∈ K0
    · exact Finset.mem_union_left _ (Finset.mem_filter.2 ⟨hK, hYa⟩)
    · rcases hdiff Y hYV hK with h | h
      · exact Finset.mem_union_right _ h
      · exact absurd hYa (hH Y hYV h)
  exact (Finset.card_le_card this).trans (Finset.card_union_le _ _)

/-- **A6 (lock-in).** -/
theorem lock_in (hg : GenValid M) (K K0 A H : Finset B) (Z : B) (time : B → ℕ)
    (view : B → Finset B)
    (hV : ∀ Y ∈ K, Valid M Y) (hK0 : K0 ⊆ K) (hdiff : ∀ Y ∈ K, Y ∉ K0 → Y ∈ A ∨ Y ∈ H)
    (hR : ∀ U, mRefPast M Z U → U ∈ K0)
    (hconf : ∀ U U', mRefPast M Z U → mRefPast M Z U' → M.coord U = M.coord U' → U = U')
    (hview : ∀ y ∈ H, K0 ⊆ view y ∧ view y ⊆ K ∧ BuiltOn M (view y) y ∧
      ∀ x ∈ view y, x ∈ H → time x < time y)
    (hm : against M K0 Z + A.card < mweight M K0 Z) :
    (∀ y ∈ H, ¬ Against M Z y) ∧
    ∀ V, K0 ⊆ V → V ⊆ K → ∀ U, mRefPast M Z U → sel M V (M.coord U) = some U := by
  -- margin for any admissible view, given that earlier honest blocks do not oppose
  have hview_margin : ∀ V, K0 ⊆ V → V ⊆ K → (∀ Y ∈ V, Y ∈ H → ¬ Against M Z Y) →
      ∀ U, mRefPast M Z U → sel M V (M.coord U) = some U := by
    intro V h0 hVK hHn
    have hb := against_bound M Z K0 V A H h0
      (fun Y hY hn => hdiff Y (hVK hY) hn) hHn
    have hw := mweight_mono_set M h0 Z
    exact margin M V Z (fun Y hY => hV Y (hVK hY)) (fun U hU => h0 (hR U hU)) hconf
      (by omega)
  have part1 : ∀ n y, time y = n → y ∈ H → ¬ Against M Z y := by
    intro n
    induction n using Nat.strong_induction_on with
    | _ n ih =>
      intro y hn hy
      obtain ⟨h0, hVK, hbuilt, htime⟩ := hview y hy
      have hsel := hview_margin (view y) h0 hVK (fun x hx hxH => ih (time x) (by
        have := htime x hx hxH; omega) x rfl hxH)
      exact built_not_against M hg (view y) Z y hbuilt
        (fun U hU => ⟨h0 (hR U hU), hsel U hU⟩)
  have part1' : ∀ y ∈ H, ¬ Against M Z y := fun y hy => part1 _ y rfl hy
  exact ⟨part1', fun V h0 hVK => hview_margin V h0 hVK (fun Y _ hY => part1' Y hY)⟩

/-! ### A7. A concrete non-trivial instance

A chain schedule (one slot per layer, `C = ℕ`, both parents at the previous layer).  Blocks
`⟨n, tag⟩`; every non-genesis block has the honest block `⟨n-1, 0⟩` as both parents; `tag ≠ 0`
marks a conflicting twin.  `K₀`: honest chain `g, w, Z, d₁, d₂, d₃` (layers 0..5) plus the
twin `z' = ⟨2,1⟩` of `Z`.  The adversary budget is `A = {w, z'}`: `w = ⟨1,0⟩` is on the honest
weave and every later honest block descends from it; `z'` competes with the honest `Z`.
`against K₀ Z = 1`, `#A = 2`, `sup K₀ Z = 4`, so `1 + 2 < 4`. -/

/-- Chain-model blocks. -/
structure XB where
  n : ℕ
  tag : ℕ
  deriving DecidableEq

instance : LinearOrder XB :=
  LinearOrder.lift' (fun b : XB => toLex (b.n, b.tag))
    (by
      intro a b h
      obtain ⟨n, t⟩ := a
      obtain ⟨n', t'⟩ := b
      simp only [toLex_inj, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      rfl)

/-- The chain schedule. -/
def xMF : MF ℕ XB where
  layer := id
  cl := fun c => c - 1
  cr := fun c => c - 1
  coord := fun b => b.n
  pa := fun b => match b.n with
    | 0 => none
    | n + 1 => some ⟨n, 0⟩
  pb := fun b => match b.n with
    | 0 => none
    | n + 1 => some ⟨n, 0⟩
  votes := fun _ => ∅
  gen := fun c => ⟨c, 0⟩
  coord_gen := fun _ _ => rfl
  layer_cl := fun c hc => by simp only [id] at hc ⊢; omega
  layer_cr := fun c hc => by simp only [id] at hc ⊢; omega

theorem xValid (b : XB) (h : b.n = 0 → b.tag = 0) : Valid xMF b := by
  obtain ⟨n, t⟩ := b
  cases n with
  | zero =>
    left
    have : t = 0 := h rfl
    subst this
    exact ⟨rfl, rfl, rfl, rfl, rfl⟩
  | succ n =>
    right
    refine ⟨by simp [xMF], ⟨n, 0⟩, ⟨n, 0⟩, rfl, rfl, rfl, rfl, ?_⟩
    intro v hv; simp [xMF] at hv

theorem xGenValid : GenValid xMF := by
  intro c hc
  have : c = 0 := hc
  subst this
  exact xValid ⟨0, 0⟩ (fun _ => rfl)

theorem xRefPast_iff (n t m s : ℕ) :
    mRefPast xMF ⟨n, t⟩ ⟨m, s⟩ ↔ (m = n ∧ s = t) ∨ (m < n ∧ s = 0) := by
  constructor
  · intro h
    have gen : ∀ (Y W : XB), mRefPast xMF Y W →
        (W.n = Y.n ∧ W.tag = Y.tag) ∨ (W.n < Y.n ∧ W.tag = 0) := by
      intro Y W h
      induction h with
      | refl => left; exact ⟨rfl, rfl⟩
      | @tail b c _ hstep ih =>
        obtain ⟨b1, b2⟩ := b
        obtain ⟨c1, c2⟩ := c
        cases b1 with
        | zero => simp [mRef, xMF] at hstep
        | succ b1 =>
          simp [mRef, xMF] at hstep
          obtain ⟨rfl, rfl⟩ := hstep
          rcases ih with ⟨h1, h2⟩ | ⟨h1, h2⟩
          · right; refine ⟨?_, rfl⟩; have h1' : b1 + 1 = Y.n := h1; show b1 < Y.n; omega
          · right; refine ⟨?_, rfl⟩; have h1' : b1 + 1 < Y.n := h1; show b1 < Y.n; omega
    exact gen _ _ h
  · rintro (⟨rfl, rfl⟩ | ⟨hlt, rfl⟩)
    · exact Relation.ReflTransGen.refl
    · have key : ∀ d : ℕ, ∀ n t : ℕ, n = m + d + 1 → mRefPast xMF ⟨n, t⟩ ⟨m, 0⟩ := by
        intro d
        induction d with
        | zero =>
          intro n t hn
          subst hn
          exact Relation.ReflTransGen.single (by simp [mRef, xMF])
        | succ d ih =>
          intro n t hn
          subst hn
          have h1 : mRef xMF ⟨m + (d + 1) + 1, t⟩ ⟨m + d + 1, 0⟩ := by simp [mRef, xMF]; omega
          exact Relation.ReflTransGen.head h1 (ih _ 0 rfl)
      exact key (n - m - 1) n t (by omega)

def xK0 : Finset XB := {⟨0, 0⟩, ⟨1, 0⟩, ⟨2, 0⟩, ⟨2, 1⟩, ⟨3, 0⟩, ⟨4, 0⟩, ⟨5, 0⟩}
def xA : Finset XB := {⟨1, 0⟩, ⟨2, 1⟩}

theorem xAgainst_tag0 (Y : XB) (hY : Y.tag = 0) : ¬ Against xMF ⟨2, 0⟩ Y := by
  rintro ⟨W, U, hW, hU, hc, hne⟩
  obtain ⟨n, t⟩ := Y
  obtain ⟨m, s⟩ := W
  obtain ⟨m', s'⟩ := U
  simp only at hY; subst hY
  rw [xRefPast_iff] at hW hU
  apply hne
  simp only [xMF] at hc
  subst hc
  rcases hW with ⟨_, h⟩ | ⟨_, h⟩ <;> rcases hU with ⟨_, h'⟩ | ⟨_, h'⟩ <;> simp_all

theorem xAgainst_twin : Against xMF ⟨2, 0⟩ ⟨2, 1⟩ :=
  ⟨⟨2, 1⟩, ⟨2, 0⟩, Relation.ReflTransGen.refl, Relation.ReflTransGen.refl, rfl, by simp⟩

theorem x_against : against xMF xK0 ⟨2, 0⟩ = 1 := by
  unfold against
  have : xK0.filter (Against xMF ⟨2, 0⟩) = {⟨2, 1⟩} := by
    ext Y
    simp only [Finset.mem_filter, Finset.mem_singleton]
    constructor
    · rintro ⟨hY, ha⟩
      simp only [xK0, Finset.mem_insert, Finset.mem_singleton] at hY
      rcases hY with rfl | rfl | rfl | rfl | rfl | rfl | rfl
      all_goals first | rfl | exact absurd ha (xAgainst_tag0 _ rfl)
    · rintro rfl
      exact ⟨by simp [xK0], xAgainst_twin⟩
  rw [this]; rfl

theorem x_weight : mweight xMF xK0 ⟨2, 0⟩ = 4 := by
  unfold mweight
  have : xK0.filter (fun Y => mRefPast xMF Y ⟨2, 0⟩) = {⟨2, 0⟩, ⟨3, 0⟩, ⟨4, 0⟩, ⟨5, 0⟩} := by
    ext Y
    simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton]
    constructor
    · rintro ⟨hY, hr⟩
      simp only [xK0, Finset.mem_insert, Finset.mem_singleton] at hY
      rcases hY with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
        first | (exfalso; rw [xRefPast_iff] at hr; simp at hr; done) | simp
    · rintro (rfl | rfl | rfl | rfl) <;>
        refine ⟨by simp [xK0], ?_⟩ <;> rw [xRefPast_iff] <;> simp
  rw [this]; rfl

/-- **A7.** All hypotheses of `lock_in` hold in this instance (with `H = ∅`), and its
conclusion gives `sel` selecting the honest chain through `w` and `Z`. -/
theorem lockin_instance :
    (∀ V, xK0 ⊆ V → V ⊆ xK0 → ∀ U, mRefPast xMF ⟨2, 0⟩ U → sel xMF V (xMF.coord U) = some U) ∧
    sel xMF xK0 2 = some ⟨2, 0⟩ ∧ sel xMF xK0 1 = some ⟨1, 0⟩ ∧
    -- (a) the budget contains an on-weave block that honest blocks descend from
    ⟨1, 0⟩ ∈ xA ∧ mRefPast xMF ⟨2, 0⟩ ⟨1, 0⟩ ∧ mRefPast xMF ⟨3, 0⟩ ⟨1, 0⟩ ∧
    -- (b) and a competitor of an honest block
    ⟨2, 1⟩ ∈ xA ∧ xMF.coord (⟨2, 1⟩ : XB) = xMF.coord (⟨2, 0⟩ : XB) ∧ (⟨2, 1⟩ : XB) ≠ ⟨2, 0⟩ := by
  have hR : ∀ U, mRefPast xMF ⟨2, 0⟩ U → U ∈ xK0 := by
    rintro ⟨m, s⟩ h
    rw [xRefPast_iff] at h
    simp only [xK0, Finset.mem_insert, Finset.mem_singleton, XB.mk.injEq]
    omega
  have hVal : ∀ Y ∈ xK0, Valid xMF Y := by
    intro Y hY
    apply xValid
    simp only [xK0, Finset.mem_insert, Finset.mem_singleton] at hY
    rcases hY with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp
  have hconf : ∀ U U', mRefPast xMF ⟨2, 0⟩ U → mRefPast xMF ⟨2, 0⟩ U' →
      xMF.coord U = xMF.coord U' → U = U' := by
    rintro ⟨m, s⟩ ⟨m', s'⟩ h h' hc
    rw [xRefPast_iff] at h h'
    simp only [xMF] at hc
    subst hc
    rcases h with ⟨_, h1⟩ | ⟨_, h1⟩ <;> rcases h' with ⟨_, h2⟩ | ⟨_, h2⟩ <;> simp_all
  have hm : against xMF xK0 ⟨2, 0⟩ + xA.card < mweight xMF xK0 ⟨2, 0⟩ := by
    rw [x_against, x_weight]; decide
  have main := lock_in xMF xGenValid xK0 xK0 xA ∅ ⟨2, 0⟩ (fun _ => 0) (fun _ => xK0) hVal
    Finset.Subset.rfl (fun Y hY hn => absurd hY hn) hR hconf (by simp) hm
  have sel2 := main.2 xK0 Finset.Subset.rfl Finset.Subset.rfl ⟨2, 0⟩ Relation.ReflTransGen.refl
  have sel1 := main.2 xK0 Finset.Subset.rfl Finset.Subset.rfl ⟨1, 0⟩
    ((xRefPast_iff 2 0 1 0).2 (Or.inr ⟨by norm_num, rfl⟩))
  refine ⟨main.2, sel2, sel1, by simp [xA], (xRefPast_iff 2 0 1 0).2 (Or.inr ⟨by norm_num, rfl⟩),
    (xRefPast_iff 3 0 1 0).2 (Or.inr ⟨by norm_num, rfl⟩), by simp [xA], rfl, by simp⟩

end Margin
end Weave

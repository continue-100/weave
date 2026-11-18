/-
  Weave v2, Part B (round 2): single lineage under a growing circumference.

  Layer `t` has `P t ≥ 1` slots; the step from layer `t+1` down to layer `t` is a lifted map
  `q t : ℤ → ℤ` with
    (q1) `0 ≤ q t (z+1) - q t z ≤ 1`,   (q2) `q t (z + P (t+1)) = q t z + P t`.
  A block at layer `t+1`, lifted slot `z`, has left parent at slot `q t z` and right parent at
  slot `q t (z+1)`.  `q t = id` is the fixed lattice; `q t (z+1) = q t z` is an expansion.

  Coordinates are `(layer, slot mod P layer)`; slots of blocks are arbitrary integer
  representatives, and every relation between slots is stated modulo `P layer`.
-/
import Weave.Margin

namespace Weave
namespace Elastic

/-- A schedule of circumferences and lifted parent maps. -/
structure Sched where
  P : ℕ → ℕ
  q : ℕ → ℤ → ℤ
  P_pos : ∀ t, 0 < P t
  q1 : ∀ t z, 0 ≤ q t (z + 1) - q t z ∧ q t (z + 1) - q t z ≤ 1
  q2 : ∀ t z, q t (z + P (t + 1)) = q t z + P t

variable (S : Sched)

/-! ### Lifted walks -/

/-- Lifted end of a walk `w` (first element first) from lifted slot `z` at layer `t`.
`false` = left parent (`z ↦ q s z`), `true` = right parent (`z ↦ q s (z+1)`). -/
def lam : ℕ → List Bool → ℤ → ℤ
  | _, [], z => z
  | 0, _ :: _, z => z
  | t + 1, false :: w, z => lam t w (S.q t z)
  | t + 1, true :: w, z => lam t w (S.q t (z + 1))

/-- Lifted end of the pure-left walk of length `m`. -/
def Lend (t m : ℕ) (z : ℤ) : ℤ := lam S t (List.replicate m false) z
/-- Lifted end of the pure-right walk of length `m`. -/
def Rend (t m : ℕ) (z : ℤ) : ℤ := lam S t (List.replicate m true) z

theorem q_mono (t : ℕ) : Monotone (S.q t) :=
  monotone_int_of_le_succ fun z => by have := (S.q1 t z).1; omega

theorem q_lip (t : ℕ) (z z' : ℤ) (h : z ≤ z') : S.q t z' ≤ S.q t z + (z' - z) := by
  obtain ⟨k, rfl⟩ : ∃ k : ℕ, z' = z + k := ⟨(z' - z).toNat, by omega⟩
  induction k with
  | zero => simp
  | succ k ih =>
    have := (S.q1 t (z + k)).2
    have h2 := ih (by omega)
    push_cast at *
    rw [show z + ((k : ℤ) + 1) = z + k + 1 by ring]
    omega

theorem q2_int (t : ℕ) (k : ℤ) (z : ℤ) : S.q t (z + k * S.P (t + 1)) = S.q t z + k * S.P t := by
  induction k using Int.induction_on with
  | zero => simp
  | succ k ih =>
    have := S.q2 t (z + k * S.P (t + 1))
    rw [show z + ((k : ℤ) + 1) * S.P (t + 1) = z + k * S.P (t + 1) + S.P (t + 1) by ring, this, ih]
    ring
  | pred k ih =>
    have := S.q2 t (z + (-(k : ℤ) - 1) * S.P (t + 1))
    rw [show z + (-(k : ℤ) - 1) * S.P (t + 1) + S.P (t + 1) = z + (-(k : ℤ)) * S.P (t + 1) by ring,
      ih] at this
    linarith

theorem lam_mono : ∀ (w : List Bool) (t : ℕ) (z z' : ℤ), z ≤ z' → lam S t w z ≤ lam S t w z' := by
  intro w
  induction w with
  | nil => intro t z z' h; simpa [lam] using h
  | cons s w ih =>
    intro t z z' h
    cases t with
    | zero => simpa [lam] using h
    | succ t =>
      cases s
      · simp only [lam]; exact ih _ _ _ (q_mono S t h)
      · simp only [lam]; exact ih _ _ _ (q_mono S t (by omega))

theorem lam_lip : ∀ (w : List Bool) (t : ℕ) (z : ℤ), lam S t w (z + 1) ≤ lam S t w z + 1 := by
  intro w
  induction w with
  | nil => intro t z; simp [lam]
  | cons s w ih =>
    intro t z
    cases t with
    | zero => simp [lam]
    | succ t =>
      cases s
      · simp only [lam]
        have h1 := q_lip S t z (z + 1) (by omega)
        have h2 := lam_mono S w t (S.q t (z + 1)) (S.q t z + 1) (by omega)
        have := ih t (S.q t z)
        omega
      · simp only [lam]
        have h1 := q_lip S t (z + 1) (z + 1 + 1) (by omega)
        have h2 := lam_mono S w t (S.q t (z + 1 + 1)) (S.q t (z + 1) + 1) (by omega)
        have := ih t (S.q t (z + 1))
        omega

theorem Lend_le_Rend : ∀ (m t : ℕ) (z : ℤ), Lend S t m z ≤ Rend S t m z := by
  intro m
  induction m with
  | zero => intro t z; simp [Lend, Rend, lam]
  | succ m ih =>
    intro t z
    cases t with
    | zero => simp [Lend, Rend, lam, List.replicate_succ]
    | succ t =>
      simp only [Lend, Rend, List.replicate_succ, lam]
      have h1 := lam_mono S (List.replicate m false) t (S.q t z) (S.q t (z + 1))
        (q_mono S t (by omega))
      have h2 := ih t (S.q t (z + 1))
      unfold Lend Rend at h2
      omega

/-- (F1) Every walk of length `m ≤ t` ends between the pure-left and pure-right ends. -/
theorem lam_bounds : ∀ (w : List Bool) (t : ℕ) (z : ℤ), w.length ≤ t →
    Lend S t w.length z ≤ lam S t w z ∧ lam S t w z ≤ Rend S t w.length z := by
  intro w
  induction w with
  | nil => intro t z _; simp [Lend, Rend, lam]
  | cons s w ih =>
    intro t z hlen
    cases t with
    | zero => simp at hlen
    | succ t =>
      simp only [List.length_cons] at hlen ⊢
      have hq := q_mono S t (show z ≤ z + 1 by omega)
      cases s
      · simp only [lam, Lend, Rend, List.replicate_succ]
        obtain ⟨h1, h2⟩ := ih t (S.q t z) (by omega)
        refine ⟨h1, h2.trans ?_⟩
        exact lam_mono S _ t _ _ hq
      · simp only [lam, Lend, Rend, List.replicate_succ]
        obtain ⟨h1, h2⟩ := ih t (S.q t (z + 1)) (by omega)
        refine ⟨le_trans ?_ h1, h2⟩
        exact lam_mono S _ t _ _ hq

/-- (F2) Every integer between the two extreme ends is the end of some walk. -/
theorem lam_surj : ∀ (n t : ℕ) (z e : ℤ), n ≤ t → Lend S t n z ≤ e → e ≤ Rend S t n z →
    ∃ w : List Bool, w.length = n ∧ lam S t w z = e := by
  intro n
  induction n with
  | zero =>
    intro t z e _ h1 h2
    simp [Lend, Rend, lam] at h1 h2
    exact ⟨[], rfl, by simp [lam]; omega⟩
  | succ n ih =>
    intro t z e hn h1 h2
    cases t with
    | zero => omega
    | succ t =>
      simp only [Lend, Rend, List.replicate_succ, lam] at h1 h2
      have hq1 := S.q1 t z
      by_cases hcase : e ≤ Rend S t n (S.q t z)
      · obtain ⟨w, hw, he⟩ := ih t (S.q t z) e (by omega) h1 hcase
        exact ⟨false :: w, by simp [hw], by simp [lam, he]⟩
      · have hLR := Lend_le_Rend S n t (S.q t z)
        have hlip : Lend S t n (S.q t (z + 1)) ≤ Lend S t n (S.q t z) + 1 := by
          have h3 := lam_mono S (List.replicate n false) t (S.q t (z + 1)) (S.q t z + 1) (by omega)
          have h4 := lam_lip S (List.replicate n false) t (S.q t z)
          unfold Lend; omega
        obtain ⟨w, hw, he⟩ := ih t (S.q t (z + 1)) e (by omega) (by omega) h2
        exact ⟨true :: w, by simp [hw], by simp [lam, he]⟩

/-- Shift by whole periods. -/
theorem lam_shift : ∀ (w : List Bool) (t : ℕ) (k z : ℤ), w.length ≤ t →
    lam S t w (z + k * S.P t) = lam S t w z + k * S.P (t - w.length) := by
  intro w
  induction w with
  | nil => intro t k z _; simp [lam]
  | cons s w ih =>
    intro t k z hlen
    cases t with
    | zero => simp at hlen
    | succ t =>
      simp only [List.length_cons] at hlen ⊢
      have hsub : t + 1 - (w.length + 1) = t - w.length := by omega
      rw [hsub]
      cases s
      · simp only [lam]
        rw [q2_int S t k z]
        exact ih t k (S.q t z) (by omega)
      · simp only [lam]
        rw [show z + k * S.P (t + 1) + 1 = (z + 1) + k * S.P (t + 1) by ring, q2_int S t k (z + 1)]
        exact ih t k (S.q t (z + 1)) (by omega)

theorem lam_rep_false (n t : ℕ) (z : ℤ) : lam S t (List.replicate n false) z = Lend S t n z := rfl
theorem lam_rep_true (n t : ℕ) (z : ℤ) : lam S t (List.replicate n true) z = Rend S t n z := rfl


/-! ### Blocks and hereditary well-formedness -/

variable {B : Type}

/-- Blocks with layer, an integer representative of the slot, and parent pointers.
A pointer is a collision-free hash, so a block determines its parents. -/
structure EF (B : Type) where
  layer : B → ℕ
  slot : B → ℤ
  pa : B → Option B
  pb : B → Option B

variable (F : EF B)

/-- Left (`false`) / right (`true`) parent. -/
def EF.step : Bool → B → Option B
  | false => F.pa
  | true => F.pb

/-- Walk along parent pointers. -/
def ewalk : List Bool → B → Option B
  | [], b => some b
  | s :: w, b => (F.step s b).bind (ewalk w)

/-- Hereditary well-formedness for the elastic lattice.  `gen`: a genesis block (layer 0, no
parents).  `step`: parents at the right layer and slots (congruences modulo `P t`), both
well-formed, **Closure** (equal parent slots force equal parents, otherwise the
grandparents agree for `t ≥ 1`) and **Seam** (for every `m`, if the pure-left and pure-right
lifted walks of length `m` end exactly one period apart, the pure-left and pure-right
parent chains of length `m` meet).  Slots are compared modulo `P layer`; genesis needs no
normal form because uniqueness of ancestors is forced by Closure and Seam. -/
inductive WFe : B → Prop
  | gen {b : B} (h0 : F.layer b = 0) (hpa : F.pa b = none) (hpb : F.pb b = none) : WFe b
  | step {b l r : B} {t : ℕ}
      (hb : F.layer b = t + 1) (hpa : F.pa b = some l) (hpb : F.pb b = some r)
      (hl : F.layer l = t) (hr : F.layer r = t)
      (sl : F.slot l ≡ S.q t (F.slot b) [ZMOD S.P t])
      (sr : F.slot r ≡ S.q t (F.slot b + 1) [ZMOD S.P t])
      (wl : WFe l) (wr : WFe r)
      (cl1 : S.q t (F.slot b + 1) = S.q t (F.slot b) → l = r)
      (cl2 : S.q t (F.slot b + 1) ≠ S.q t (F.slot b) → 1 ≤ t → F.pb l = F.pa r)
      (seam : ∀ m, 1 ≤ m → m ≤ t + 1 →
        Rend S (t + 1) m (F.slot b) = Lend S (t + 1) m (F.slot b) + S.P (t + 1 - m) →
        follow F.pa m b = follow F.pb m b) : WFe b

/-- `z` is a lift of the slot of `b`. -/
def Base (b : B) (z : ℤ) : Prop := ∃ k : ℤ, z = F.slot b + k * S.P (F.layer b)

variable {S F}

theorem WFe.cases_succ {b : B} (h : WFe S F b) {t : ℕ} (hlay : F.layer b = t + 1) :
    ∃ l r, F.pa b = some l ∧ F.pb b = some r ∧ F.layer l = t ∧ F.layer r = t ∧
      F.slot l ≡ S.q t (F.slot b) [ZMOD S.P t] ∧ F.slot r ≡ S.q t (F.slot b + 1) [ZMOD S.P t] ∧
      WFe S F l ∧ WFe S F r ∧
      (S.q t (F.slot b + 1) = S.q t (F.slot b) → l = r) ∧
      (S.q t (F.slot b + 1) ≠ S.q t (F.slot b) → 1 ≤ t → F.pb l = F.pa r) ∧
      (∀ m, 1 ≤ m → m ≤ t + 1 →
        Rend S (t + 1) m (F.slot b) = Lend S (t + 1) m (F.slot b) + S.P (t + 1 - m) →
        follow F.pa m b = follow F.pb m b) := by
  cases h with
  | gen h0 _ _ => omega
  | @step b' l r t' hb hpa hpb hl hr sl sr wl wr cl1 cl2 seam =>
    have ht : t' = t := by omega
    subst ht
    exact ⟨l, r, hpa, hpb, hl, hr, sl, sr, wl, wr, cl1, cl2, seam⟩

theorem base_parent {a v z : ℤ} {t : ℕ} (hv : v ≡ S.q t a [ZMOD S.P t])
    (hz : ∃ k : ℤ, z = a + k * S.P (t + 1)) : ∃ k : ℤ, S.q t z = v + k * S.P t := by
  obtain ⟨k, rfl⟩ := hz
  obtain ⟨c, hc⟩ := Int.modEq_iff_dvd.1 hv
  refine ⟨c + k, ?_⟩
  rw [q2_int]
  linarith

theorem base_left {b l : B} {z : ℤ} {t : ℕ} (hlay : F.layer b = t + 1) (hl : F.layer l = t)
    (sl : F.slot l ≡ S.q t (F.slot b) [ZMOD S.P t]) (hz : Base S F b z) :
    Base S F l (S.q t z) := by
  obtain ⟨k, hk⟩ := hz
  rw [hlay] at hk
  obtain ⟨k', hk'⟩ := base_parent sl ⟨k, hk⟩
  exact ⟨k', by rw [hl]; exact hk'⟩

theorem base_right {b r : B} {z : ℤ} {t : ℕ} (hlay : F.layer b = t + 1) (hr : F.layer r = t)
    (sr : F.slot r ≡ S.q t (F.slot b + 1) [ZMOD S.P t]) (hz : Base S F b z) :
    Base S F r (S.q t (z + 1)) := by
  obtain ⟨k, hk⟩ := hz
  rw [hlay] at hk
  obtain ⟨k', hk'⟩ := base_parent sr (a := F.slot b + 1) (z := z + 1) ⟨k, by rw [hk]; ring⟩
  exact ⟨k', by rw [hr]; exact hk'⟩

theorem q_diff_base {b : B} {z : ℤ} {t : ℕ} (hlay : F.layer b = t + 1) (hz : Base S F b z) :
    (S.q t (z + 1) = S.q t z ↔ S.q t (F.slot b + 1) = S.q t (F.slot b)) := by
  obtain ⟨k, hk⟩ := hz
  rw [hlay] at hk
  have h1 : S.q t z = S.q t (F.slot b) + k * S.P t := by rw [hk]; exact q2_int S t k _
  have h2 : S.q t (z + 1) = S.q t (F.slot b + 1) + k * S.P t := by
    rw [show z + 1 = (F.slot b + 1) + k * S.P (t + 1) by rw [hk]; ring]; exact q2_int S t k _
  rw [h1, h2]; constructor <;> intro h <;> linarith

theorem follow_step (s : Bool) (n : ℕ) (b : B) :
    follow (F.step s) n b = ewalk F (List.replicate n s) b := by
  induction n generalizing b with
  | zero => simp [follow, ewalk]
  | succ n ih => simp [follow, ewalk, List.replicate_succ, ih]

theorem ewalk_append_cons (s : Bool) (w : List Bool) (b l : B) (h : F.step s b = some l) :
    ewalk F (s :: w) b = ewalk F w l := by simp [ewalk, h]

theorem ewalk_pa {b l : B} (h : F.pa b = some l) (w : List Bool) :
    ewalk F (false :: w) b = ewalk F w l := by simp [ewalk, EF.step, h]

theorem ewalk_pb {b r : B} (h : F.pb b = some r) (w : List Bool) :
    ewalk F (true :: w) b = ewalk F w r := by simp [ewalk, EF.step, h]

/-! ### Planar confluence -/

theorem cross_pc {m t : ℕ}
    (ih : ∀ (t : ℕ) (b : B), WFe S F b → F.layer b = t → m ≤ t → ∀ z, Base S F b z →
      ∀ w w' : List Bool, w.length = m → w'.length = m → lam S t w z = lam S t w' z →
        ewalk F w b = ewalk F w' b)
    {b l r : B} (hlay : F.layer b = t + 1) (hm : m + 1 ≤ t + 1)
    (hl : F.layer l = t) (hr : F.layer r = t)
    (sl : F.slot l ≡ S.q t (F.slot b) [ZMOD S.P t])
    (sr : F.slot r ≡ S.q t (F.slot b + 1) [ZMOD S.P t])
    (wl : WFe S F l) (wr : WFe S F r)
    (cl1 : S.q t (F.slot b + 1) = S.q t (F.slot b) → l = r)
    (cl2 : S.q t (F.slot b + 1) ≠ S.q t (F.slot b) → 1 ≤ t → F.pb l = F.pa r)
    {z : ℤ} (hz : Base S F b z) {w1 w1' : List Bool} (h1 : w1.length = m) (h1' : w1'.length = m)
    (he : lam S t w1 (S.q t z) = lam S t w1' (S.q t (z + 1))) :
    ewalk F w1 l = ewalk F w1' r := by
  have bl := base_left hlay hl sl hz
  have br := base_right hlay hr sr hz
  by_cases hq : S.q t (z + 1) = S.q t z
  · have := cl1 ((q_diff_base hlay hz).1 hq)
    subst this
    exact ih t l wl hl (by omega) (S.q t z) bl w1 w1' h1 h1' (by rw [he, hq])
  · have hq' : ¬ S.q t (F.slot b + 1) = S.q t (F.slot b) :=
      fun h => hq ((q_diff_base hlay hz).2 h)
    have ha' : S.q t (z + 1) = S.q t z + 1 := by have := S.q1 t z; omega
    cases m with
    | zero =>
      obtain rfl := List.length_eq_zero_iff.1 h1
      obtain rfl := List.length_eq_zero_iff.1 h1'
      simp only [lam] at he
      omega
    | succ m' =>
      obtain ⟨t', rfl⟩ : ∃ t', t = t' + 1 := ⟨t - 1, by omega⟩
      have hpg := cl2 hq' (by omega)
      obtain ⟨b1, b2⟩ := lam_bounds S w1 (t' + 1) (S.q (t' + 1) z) (by omega)
      obtain ⟨c1, c2⟩ := lam_bounds S w1' (t' + 1) (S.q (t' + 1) (z + 1)) (by omega)
      rw [h1] at b1 b2
      rw [h1'] at c1 c2
      have eL : Lend S (t' + 1) (m' + 1) (S.q (t' + 1) (z + 1)) =
          Lend S t' m' (S.q t' (S.q (t' + 1) (z + 1))) := by
        simp [Lend, lam, List.replicate_succ]
      have eR : Rend S (t' + 1) (m' + 1) (S.q (t' + 1) z) =
          Rend S t' m' (S.q t' (S.q (t' + 1) z + 1)) := by
        simp [Rend, lam, List.replicate_succ]
      rw [eL, ha'] at c1
      rw [eR] at b2
      have he' : lam S (t' + 1) w1 (S.q (t' + 1) z) =
          lam S (t' + 1) w1' (S.q (t' + 1) z + 1) := by rw [he, ha']
      obtain ⟨v, hv, hve⟩ := lam_surj S m' t' (S.q t' (S.q (t' + 1) z + 1))
        (lam S (t' + 1) w1 (S.q (t' + 1) z)) (by omega) (by rw [he']; exact c1) b2
      have hA : ewalk F w1 l = ewalk F (true :: v) l :=
        ih (t' + 1) l wl hl (by omega) (S.q (t' + 1) z) bl w1 (true :: v) h1 (by simp [hv])
          (by simp [lam, hve])
      have hB : ewalk F w1' r = ewalk F (false :: v) r :=
        ih (t' + 1) r wr hr (by omega) (S.q (t' + 1) (z + 1)) br w1' (false :: v) h1' (by simp [hv])
          (by simp only [lam, ha']; rw [hve]; exact he'.symm)
      rw [hA, hB]
      simp [ewalk, EF.step, hpg]

/-- **Planar confluence.** Two walks of equal length from a well-formed block with the same
lifted end reach the same block. -/
theorem pc : ∀ (m t : ℕ) (b : B), WFe S F b → F.layer b = t → m ≤ t → ∀ z, Base S F b z →
    ∀ w w' : List Bool, w.length = m → w'.length = m → lam S t w z = lam S t w' z →
      ewalk F w b = ewalk F w' b := by
  intro m
  induction m with
  | zero =>
    intro t b _ _ _ z _ w w' hw hw' _
    rw [List.length_eq_zero_iff.1 hw, List.length_eq_zero_iff.1 hw']
  | succ m ih =>
    intro t b hb hlay hm z hz w w' hw hw' he
    obtain ⟨t, rfl⟩ : ∃ t', t = t' + 1 := ⟨t - 1, by omega⟩
    obtain ⟨l, r, hpa, hpb, hl, hr, sl, sr, wl, wr, cl1, cl2, seam⟩ := hb.cases_succ hlay
    have bl := base_left hlay hl sl hz
    have br := base_right hlay hr sr hz
    cases w with
    | nil => simp at hw
    | cons s w1 =>
    cases w' with
    | nil => simp at hw'
    | cons s' w1' =>
    simp only [List.length_cons, Nat.add_right_cancel_iff] at hw hw'
    cases s <;> cases s'
    · simp only [lam] at he
      rw [ewalk_pa hpa, ewalk_pa hpa]
      exact ih t l wl hl (by omega) (S.q t z) bl w1 w1' hw hw' he
    · simp only [lam] at he
      rw [ewalk_pa hpa, ewalk_pb hpb]
      exact cross_pc ih hlay hm hl hr sl sr wl wr cl1 cl2 hz hw hw' he
    · simp only [lam] at he
      rw [ewalk_pb hpb, ewalk_pa hpa]
      exact (cross_pc ih hlay hm hl hr sl sr wl wr cl1 cl2 hz hw' hw he.symm).symm
    · simp only [lam] at he
      rw [ewalk_pb hpb, ewalk_pb hpb]
      exact ih t r wr hr (by omega) (S.q t (z + 1)) br w1 w1' hw hw' he

/-! ### Periodicity -/

theorem lend_lip (n t : ℕ) (a a' : ℤ) (h : a' ≤ a + 1) :
    Lend S t n a' ≤ Lend S t n a + 1 :=
  (lam_mono S _ t _ _ h).trans (lam_lip S _ t a)

theorem rend_lip (n t : ℕ) (a a' : ℤ) (h : a' ≤ a + 1) :
    Rend S t n a' ≤ Rend S t n a + 1 :=
  (lam_mono S _ t _ _ h).trans (lam_lip S _ t a)

/-- **Periodicity (one period).** Two walks of length `n` whose lifted ends differ by exactly
`P (t - n)` reach the same block. -/
theorem per : ∀ (n t : ℕ) (b : B), WFe S F b → F.layer b = t → n ≤ t → ∀ z, Base S F b z →
    ∀ w w' : List Bool, w.length = n → w'.length = n →
      lam S t w' z = lam S t w z + S.P (t - n) → ewalk F w b = ewalk F w' b := by
  intro n
  induction n with
  | zero =>
    intro t b _ _ _ z _ w w' hw hw' _
    rw [List.length_eq_zero_iff.1 hw, List.length_eq_zero_iff.1 hw']
  | succ n ih =>
    intro t b hb hlay hn z hz w w' hw hw' he
    obtain ⟨t, rfl⟩ : ∃ t', t = t' + 1 := ⟨t - 1, by omega⟩
    obtain ⟨l, r, hpa, hpb, hl, hr, sl, sr, wl, wr, cl1, cl2, seam⟩ := hb.cases_succ hlay
    have bl := base_left hlay hl sl hz
    have br := base_right hlay hr sr hz
    have hnle : n ≤ t := by omega
    have hP : 0 < S.P (t - n) := S.P_pos _
    have hsub : t + 1 - (n + 1) = t - n := by omega
    have hq := S.q1 t z
    cases w with
    | nil => simp at hw
    | cons s w1 =>
    cases w' with
    | nil => simp at hw'
    | cons s' w1' =>
    simp only [List.length_cons, Nat.add_right_cancel_iff] at hw hw'
    rw [hsub] at he
    cases s <;> cases s'
    · simp only [lam] at he
      rw [ewalk_pa hpa, ewalk_pa hpa]
      exact ih t l wl hl hnle (S.q t z) bl w1 w1' hw hw' he
    · -- left walk to `l`, right walk to `r`
      simp only [lam] at he
      obtain ⟨b1, b2⟩ := lam_bounds S w1 t (S.q t z) (by omega)
      obtain ⟨c1, c2⟩ := lam_bounds S w1' t (S.q t (z + 1)) (by omega)
      rw [hw] at b1 b2
      rw [hw'] at c1 c2
      by_cases s1 : lam S t w1 (S.q t z) + S.P (t - n) ≤ Rend S t n (S.q t z)
      · obtain ⟨w2, hw2, he2⟩ := lam_surj S n t (S.q t z) (lam S t w1 (S.q t z) + S.P (t - n))
          hnle (by omega) s1
        have h1 : ewalk F (true :: w1') b = ewalk F (false :: w2) b :=
          pc (n + 1) (t + 1) b hb hlay hn z hz _ _ (by simp [hw']) (by simp [hw2])
            (by simp only [lam]; rw [he2]; exact he)
        have h2 : ewalk F w1 l = ewalk F w2 l :=
          ih t l wl hl hnle _ bl w1 w2 hw hw2 (by rw [he2])
        calc ewalk F (false :: w1) b = ewalk F w1 l := ewalk_pa hpa w1
          _ = ewalk F w2 l := h2
          _ = ewalk F (false :: w2) b := (ewalk_pa hpa w2).symm
          _ = ewalk F (true :: w1') b := h1.symm
      · by_cases s2 : Lend S t n (S.q t (z + 1)) ≤ lam S t w1 (S.q t z)
        · obtain ⟨w2, hw2, he2⟩ := lam_surj S n t (S.q t (z + 1)) (lam S t w1 (S.q t z))
            hnle s2 (by omega)
          have h1 : ewalk F (false :: w1) b = ewalk F (true :: w2) b :=
            pc (n + 1) (t + 1) b hb hlay hn z hz _ _ (by simp [hw]) (by simp [hw2])
              (by simp only [lam]; rw [he2])
          have h2 : ewalk F w2 r = ewalk F w1' r :=
            ih t r wr hr hnle _ br w2 w1' hw2 hw' (by rw [he2]; exact he)
          calc ewalk F (false :: w1) b = ewalk F (true :: w2) b := h1
            _ = ewalk F w2 r := ewalk_pb hpb w2
            _ = ewalk F w1' r := h2
            _ = ewalk F (true :: w1') b := (ewalk_pb hpb w1').symm
        · -- extreme walks: the seam applies
          have l1 := lend_lip (S := S) n t (S.q t z) (S.q t (z + 1)) (by omega)
          have l2 := rend_lip (S := S) n t (S.q t z) (S.q t (z + 1)) (by omega)
          have hL : lam S t w1 (S.q t z) = Lend S t n (S.q t z) := by omega
          have hR : lam S t w1' (S.q t (z + 1)) = Rend S t n (S.q t (z + 1)) := by omega
          have e1 : ewalk F (false :: w1) b = ewalk F (List.replicate (n + 1) false) b :=
            pc (n + 1) (t + 1) b hb hlay hn z hz _ _ (by simp [hw]) (by simp)
              (by simp only [List.replicate_succ, lam]; rw [hL]; rfl)
          have e2 : ewalk F (true :: w1') b = ewalk F (List.replicate (n + 1) true) b :=
            pc (n + 1) (t + 1) b hb hlay hn z hz _ _ (by simp [hw']) (by simp)
              (by simp only [List.replicate_succ, lam]; rw [hR]; rfl)
          have hend : Rend S (t + 1) (n + 1) z = Lend S (t + 1) (n + 1) z + S.P (t + 1 - (n + 1)) := by
            have a1 : Rend S (t + 1) (n + 1) z = Rend S t n (S.q t (z + 1)) := by
              simp [Rend, lam, List.replicate_succ]
            have a2 : Lend S (t + 1) (n + 1) z = Lend S t n (S.q t z) := by
              simp [Lend, lam, List.replicate_succ]
            rw [a1, a2, hsub, ← hL, ← hR]; omega
          obtain ⟨k, hk⟩ := hz
          rw [hlay] at hk
          have sh1 := lam_shift S (List.replicate (n + 1) true) (t + 1) k (F.slot b) (by simp; omega)
          have sh2 := lam_shift S (List.replicate (n + 1) false) (t + 1) k (F.slot b) (by simp; omega)
          rw [← hk] at sh1 sh2
          simp only [List.length_replicate] at sh1 sh2
          have hseam := seam (n + 1) (by omega) (by omega) (by
            unfold Rend Lend at hend ⊢
            rw [sh1, sh2] at hend
            linarith)
          calc ewalk F (false :: w1) b = ewalk F (List.replicate (n + 1) false) b := e1
            _ = follow F.pa (n + 1) b := (follow_step (F := F) false (n + 1) b).symm
            _ = follow F.pb (n + 1) b := hseam
            _ = ewalk F (List.replicate (n + 1) true) b := follow_step (F := F) true (n + 1) b
            _ = ewalk F (true :: w1') b := e2.symm
    · -- left walk to `r`, right walk to `l`
      simp only [lam] at he
      obtain ⟨b1, b2⟩ := lam_bounds S w1 t (S.q t (z + 1)) (by omega)
      obtain ⟨c1, c2⟩ := lam_bounds S w1' t (S.q t z) (by omega)
      rw [hw] at b1 b2
      rw [hw'] at c1 c2
      have hmono : Lend S t n (S.q t z) ≤ Lend S t n (S.q t (z + 1)) :=
        lam_mono S _ t _ _ (q_mono S t (by omega))
      obtain ⟨w2, hw2, he2⟩ := lam_surj S n t (S.q t z) (lam S t w1 (S.q t (z + 1))) hnle
        (by omega) (by omega)
      have h1 : ewalk F (true :: w1) b = ewalk F (false :: w2) b :=
        pc (n + 1) (t + 1) b hb hlay hn z hz _ _ (by simp [hw]) (by simp [hw2])
          (by simp only [lam]; rw [he2])
      have h2 : ewalk F w2 l = ewalk F w1' l :=
        ih t l wl hl hnle _ bl w2 w1' hw2 hw' (by rw [he2]; exact he)
      calc ewalk F (true :: w1) b = ewalk F (false :: w2) b := h1
        _ = ewalk F w2 l := ewalk_pa hpa w2
        _ = ewalk F w1' l := h2
        _ = ewalk F (false :: w1') b := (ewalk_pa hpa w1').symm
    · simp only [lam] at he
      rw [ewalk_pb hpb, ewalk_pb hpb]
      exact ih t r wr hr hnle (S.q t (z + 1)) br w1 w1' hw hw' he

/-- **Periodicity.** Ends differing by `k` periods (`k : ℕ`) reach the same block. -/
theorem per_mul : ∀ (k : ℕ) (n t : ℕ) (b : B), WFe S F b → F.layer b = t → n ≤ t →
    ∀ z, Base S F b z → ∀ w w' : List Bool, w.length = n → w'.length = n →
      lam S t w' z = lam S t w z + (k : ℤ) * S.P (t - n) → ewalk F w b = ewalk F w' b := by
  intro k
  induction k with
  | zero =>
    intro n t b hb hlay hn z hz w w' hw hw' he
    exact pc n t b hb hlay hn z hz w w' hw hw' (by simpa using he.symm)
  | succ k ih =>
    intro n t b hb hlay hn z hz w w' hw hw' he
    obtain ⟨b1, b2⟩ := lam_bounds S w t z (by omega)
    obtain ⟨c1, c2⟩ := lam_bounds S w' t z (by omega)
    rw [hw] at b1 b2
    rw [hw'] at c1 c2
    have hP : (0 : ℤ) ≤ S.P (t - n) := by positivity
    have hk0 : (0 : ℤ) ≤ (k : ℤ) * S.P (t - n) := by positivity
    push_cast at he
    obtain ⟨w2, hw2, he2⟩ := lam_surj S n t z (lam S t w z + (k : ℤ) * S.P (t - n)) hn
      (by linarith) (by nlinarith)
    have h1 : ewalk F w b = ewalk F w2 b :=
      ih n t b hb hlay hn z hz w w2 hw hw2 he2
    have h2 : ewalk F w2 b = ewalk F w' b :=
      per n t b hb hlay hn z hz w2 w' hw2 hw' (by rw [he2]; linarith)
    exact h1.trans h2

/-! ### 1b elastic: single lineage -/

/-- Ancestors: reflexive-transitive closure of the parent relation. -/
def EF.Anc (b u : B) : Prop :=
  Relation.ReflTransGen (fun x y => F.pa x = some y ∨ F.pb x = some y) b u

theorem anc_iff {b u : B} : F.Anc b u ↔ ∃ w, ewalk F w b = some u := by
  constructor
  · intro h
    induction h with
    | refl => exact ⟨[], rfl⟩
    | @tail c d _ hcd ih =>
      obtain ⟨w, hw⟩ := ih
      have key : ∀ (w : List Bool) (b c : B), ewalk F w b = some c →
          ∀ s, F.step s c = some d → ewalk F (w ++ [s]) b = some d := by
        intro w
        induction w with
        | nil => intro b c h s hs; simp [ewalk] at h; subst h; simp [ewalk, hs]
        | cons s' w ih =>
          intro b c h s hs
          simp only [ewalk, Option.bind_eq_some_iff] at h
          obtain ⟨e, he, hw⟩ := h
          simp only [List.cons_append, ewalk]
          rw [he]; exact ih e c hw s hs
      rcases hcd with h | h
      · exact ⟨w ++ [false], key w b c hw false h⟩
      · exact ⟨w ++ [true], key w b c hw true h⟩
  · rintro ⟨w, hw⟩
    induction w generalizing b with
    | nil => simp [ewalk] at hw; subst hw; exact Relation.ReflTransGen.refl
    | cons s w ih =>
      simp only [ewalk, Option.bind_eq_some_iff] at hw
      obtain ⟨e, hse, hwe⟩ := hw
      refine Relation.ReflTransGen.head ?_ (ih hwe)
      cases s
      · exact Or.inl hse
      · exact Or.inr hse

theorem ewalk_slot : ∀ (w : List Bool) (b u : B), WFe S F b → ewalk F w b = some u →
    ∀ z, Base S F b z →
      w.length ≤ F.layer b ∧ F.layer u = F.layer b - w.length ∧
        Base S F u (lam S (F.layer b) w z) := by
  intro w
  induction w with
  | nil =>
    intro b u _ h z hz
    simp only [ewalk, Option.some.injEq] at h
    subst h
    exact ⟨by simp, by simp, by simpa [lam] using hz⟩
  | cons s w ih =>
    intro b u hb h z hz
    simp only [ewalk, Option.bind_eq_some_iff] at h
    obtain ⟨p, hsp, hwp⟩ := h
    obtain ⟨t, hlay⟩ : ∃ t, F.layer b = t + 1 := by
      cases h0 : F.layer b with
      | zero =>
        exfalso
        cases hb with
        | gen _ hpa hpb => cases s <;> simp [EF.step, hpa, hpb] at hsp
        | step hb' => omega
      | succ t => exact ⟨t, rfl⟩
    obtain ⟨l, r, hpa, hpb, hl, hr, sl, sr, wl, wr, -, -, -⟩ := hb.cases_succ hlay
    rw [hlay]
    cases s
    · simp only [EF.step, hpa, Option.some.injEq] at hsp
      subst hsp
      obtain ⟨h1, h2, h3⟩ := ih l u wl hwp (S.q t z) (base_left hlay hl sl hz)
      rw [hl] at h1 h2 h3
      exact ⟨by simp; omega, by simp; omega, by simpa [lam] using h3⟩
    · simp only [EF.step, hpb, Option.some.injEq] at hsp
      subst hsp
      obtain ⟨h1, h2, h3⟩ := ih r u wr hwp (S.q t (z + 1)) (base_right hlay hr sr hz)
      rw [hr] at h1 h2 h3
      exact ⟨by simp; omega, by simp; omega, by simpa [lam] using h3⟩

/-- **B1 (single lineage, elastic).** Two ancestors of a well-formed block with the same
coordinate (same layer, slots congruent modulo `P layer`) are equal. -/
theorem single_lineage_elastic {b u v : B} (hb : WFe S F b) (hu : F.Anc b u) (hv : F.Anc b v)
    (hl : F.layer u = F.layer v) (hs : F.slot u ≡ F.slot v [ZMOD S.P (F.layer u)]) : u = v := by
  obtain ⟨w, hw⟩ := (anc_iff).1 hu
  obtain ⟨w', hw'⟩ := (anc_iff).1 hv
  have hz : Base S F b (F.slot b) := ⟨0, by simp⟩
  obtain ⟨h1, h2, k, hk⟩ := ewalk_slot w b u hb hw _ hz
  obtain ⟨h1', h2', k', hk'⟩ := ewalk_slot w' b v hb hw' _ hz
  have hlen : w.length = w'.length := by omega
  obtain ⟨c, hc⟩ := Int.modEq_iff_dvd.1 hs
  have hP' : S.P (F.layer b - w.length) = S.P (F.layer u) := by rw [h2]
  have key : lam S (F.layer b) w' (F.slot b) =
      lam S (F.layer b) w (F.slot b) + (k' + c - k) * S.P (F.layer u) := by
    rw [← hl] at hk'
    rw [hk, hk']; linarith
  have hnle : w.length ≤ F.layer b := h1
  have hfin : ewalk F w b = ewalk F w' b := by
    rcases le_total 0 (k' + c - k) with hj | hj
    · refine per_mul (k' + c - k).toNat w.length (F.layer b) b hb rfl hnle _ hz w w' rfl hlen.symm ?_
      rw [hP', Int.toNat_of_nonneg hj]; exact key
    · refine (per_mul (-(k' + c - k)).toNat w.length (F.layer b) b hb rfl hnle _ hz w' w
        hlen.symm rfl ?_).symm
      rw [hP', Int.toNat_of_nonneg (by omega)]; linarith
  rw [hw, hw'] at hfin
  exact Option.some.inj hfin

/-! ### B2. The fixed-circumference lattice is the case `q = id` -/

/-- Constant circumference `n`, `q t = id`. -/
def fixedSched (n : ℕ) (hn : 0 < n) : Sched where
  P := fun _ => n
  q := fun _ z => z
  P_pos := fun _ => hn
  q1 := fun _ z => by omega
  q2 := fun _ z => by simp

theorem fixed_lam_rep (n : ℕ) (hn : 0 < n) :
    ∀ (m t : ℕ) (z : ℤ), m ≤ t →
      Lend (fixedSched n hn) t m z = z ∧ Rend (fixedSched n hn) t m z = z + m := by
  intro m
  induction m with
  | zero => intro t z _; simp [Lend, Rend, lam]
  | succ m ih =>
    intro t z hm
    obtain ⟨t, rfl⟩ : ∃ t', t = t' + 1 := ⟨t - 1, by omega⟩
    obtain ⟨h1, h2⟩ := ih t z (by omega)
    obtain ⟨h3, h4⟩ := ih t (z + 1) (by omega)
    refine ⟨?_, ?_⟩
    · simp only [Lend, List.replicate_succ, lam, fixedSched] at h1 ⊢; exact h1
    · simp only [Rend, List.replicate_succ, lam, fixedSched] at h4 ⊢; rw [h4]; push_cast; ring

/-- The `Weave.Frame` of `Lattice.lean` read as an elastic frame. -/
def frameEF {P : ℕ} [NeZero P] (F : Weave.Frame P B) : EF B where
  layer b := (F.coord b).1
  slot b := ((F.coord b).2.val : ℤ)
  pa := F.pa
  pb := F.pb

/-- **B2.** A block well-formed in the sense of `Lattice.lean` is well-formed in the elastic
sense for the constant schedule: Closure and Seam specialise exactly (the elastic Seam
hypothesis `Rend = Lend + P` reads `m = P`). -/
theorem frame_wfe {P : ℕ} [NeZero P] {F : Weave.Frame P B} {b : B} (h : Weave.WF F b) :
    WFe (fixedSched P (Nat.pos_of_ne_zero (NeZero.ne P))) (frameEF F) b := by
  induction h with
  | gen x => exact WFe.gen (by simp [frameEF, F.coord_gen]) (F.pa_gen x) (F.pb_gen x)
  | @step b l r t x hb hpa hpb hl hr wl wr closure seam ihl ihr =>
    have hbl : (frameEF F).layer b = t + 1 := by simp [frameEF, hb]
    refine WFe.step hbl hpa hpb (by simp [frameEF, hl]) (by simp [frameEF, hr]) ?_ ?_ ihl ihr
      ?_ ?_ ?_
    · simp only [fixedSched, frameEF, hl, hb]; exact Int.ModEq.refl _
    · simp only [fixedSched, frameEF, hr, hb]
      refine (ZMod.intCast_eq_intCast_iff _ _ P).1 ?_
      simp
    · intro hq; simp [fixedSched] at hq
    · intro _ ht; exact closure ht
    · intro m hm1 hm2 hend
      obtain ⟨e1, e2⟩ := fixed_lam_rep P (Nat.pos_of_ne_zero (NeZero.ne P)) m (t + 1) _ hm2
      rw [e1, e2] at hend
      simp only [fixedSched] at hend
      have hmP : m = P := by omega
      subst hmP
      obtain ⟨c, hc1, hc2⟩ := seam hm2
      change follow F.pa m b = follow F.pb m b
      rw [hc1, hc2]

/-! ### B3. The expansion step -/

/-- Lifted parent map of one expansion `P → P+1` at slot `e`: on the fundamental domain
`q z = z` for `z ≤ e`, `q z = z - 1` for `z > e`, extended by `q (z + (P+1)) = q z + P`. -/
def qE (P e : ℕ) (z : ℤ) : ℤ :=
  (z / (P + 1)) * P + (if z % (P + 1) ≤ e then z % (P + 1) else z % (P + 1) - 1)

theorem qE_q2 (P e : ℕ) (z : ℤ) : qE P e (z + (P + 1 : ℕ)) = qE P e z + P := by
  unfold qE
  have h : (0 : ℤ) < (P : ℤ) + 1 := by positivity
  have e1 : (z + ((P + 1 : ℕ) : ℤ)) / ((P : ℤ) + 1) = z / ((P : ℤ) + 1) + 1 := by
    push_cast
    rw [Int.add_ediv_of_dvd_right (dvd_refl _), Int.ediv_self h.ne']
  have e2 : (z + ((P + 1 : ℕ) : ℤ)) % ((P : ℤ) + 1) = z % ((P : ℤ) + 1) := by
    push_cast; exact Int.add_emod_right _ _
  rw [e1, e2]; ring

theorem qE_eval (P e : ℕ) (z : ℤ) (h0 : 0 ≤ z) (hP : z ≤ P) :
    qE P e z = if z ≤ e then z else z - 1 := by
  unfold qE
  have hlt : z < (P : ℤ) + 1 := by omega
  have e1 : z / ((P : ℤ) + 1) = 0 := Int.ediv_eq_zero_of_lt h0 hlt
  have e2 : z % ((P : ℤ) + 1) = z := Int.emod_eq_of_lt h0 hlt
  rw [e1, e2]; simp

theorem qE_q1 (P e : ℕ) (he : e < P) (z : ℤ) :
    0 ≤ qE P e (z + 1) - qE P e z ∧ qE P e (z + 1) - qE P e z ≤ 1 := by
  have hpos : (0 : ℤ) < (P : ℤ) + 1 := by positivity
  set d := z / ((P : ℤ) + 1) with hd
  set r := z % ((P : ℤ) + 1) with hr
  have hr0 : 0 ≤ r := Int.emod_nonneg _ hpos.ne'
  have hr1 : r < (P : ℤ) + 1 := Int.emod_lt_of_pos _ hpos
  have hz : z = r + ((P : ℤ) + 1) * d := by rw [hd, hr]; exact (Int.emod_add_mul_ediv z _).symm
  by_cases hrP : r < P
  · have u := (Int.ediv_emod_unique hpos (a := z + 1) (b := (P : ℤ) + 1) (r := r + 1) (q := d)).2
      ⟨by rw [hz]; ring, by omega, by omega⟩
    unfold qE
    rw [u.1, u.2, ← hd, ← hr]
    split_ifs <;> omega
  · have hrP' : r = P := by omega
    have u := (Int.ediv_emod_unique hpos (a := z + 1) (b := (P : ℤ) + 1) (r := 0) (q := d + 1)).2
      ⟨by rw [hz, hrP']; ring, by omega, by omega⟩
    unfold qE
    rw [u.1, u.2, ← hd, ← hr]
    have hdd : (d + 1) * (P : ℤ) = d * P + P := by ring
    split_ifs <;> omega

/-- **B3.** For `P ≥ 2` and `e < P`, the children (slots mod `P+1`, representatives
`0 ≤ z ≤ P`) having a parent at slot `e` are exactly `e-1`, `e`, `e+1` (cyclically), and child
`e` has both parents at slot `e`. -/
theorem expansion_children (P e : ℕ) (he : e < P) (z : ℤ) (h0 : 0 ≤ z) (hP : z ≤ P) :
    (qE P e z ≡ e [ZMOD P] ∨ qE P e (z + 1) ≡ e [ZMOD P]) ↔
      (z = e - 1 ∨ z = e ∨ z = e + 1 ∨ (e = 0 ∧ z = P)) := by
  have hq0 := qE_eval P e z h0 hP
  have hqP : qE P e (P : ℤ) = P - 1 := by
    rw [qE_eval P e P (by positivity) le_rfl]; split_ifs <;> omega
  have hq1 : z + 1 ≤ P → qE P e (z + 1) = if z + 1 ≤ e then z + 1 else z := by
    intro h; rw [qE_eval P e (z + 1) (by omega) h]; split_ifs <;> omega
  have hqPP : qE P e ((P : ℤ) + 1) = P := by
    have := qE_q2 P e 0
    simp only [zero_add, Nat.cast_add, Nat.cast_one] at this
    rw [this, qE_eval P e 0 le_rfl (by positivity)]; simp
  simp only [Int.modEq_iff_dvd]
  have hdv : ∀ a : ℤ, 0 ≤ a → a ≤ P → ((P : ℤ) ∣ (e : ℤ) - a ↔ (a = e ∨ (a = P ∧ e = 0))) := by
    intro a ha1 ha2
    have hPpos : (0 : ℤ) < P := by omega
    constructor
    · rintro ⟨c, hc⟩
      have h1 : c < 1 := by by_contra hh; push_neg at hh; nlinarith
      have h2 : -2 < c := by by_contra hh; push_neg at hh; nlinarith
      interval_cases c <;> omega
    · rintro (rfl | ⟨rfl, rfl⟩)
      · simp
      · exact ⟨-1, by ring⟩
  by_cases hzP : z = P
  · subst hzP
    rw [hqP, hqPP, hdv _ (by omega) (by omega), hdv _ (by omega) le_rfl]
    omega
  · have hz1 : z + 1 ≤ P := by omega
    rw [hq0, hq1 hz1, hdv _ (by split_ifs <;> omega) (by split_ifs <;> omega),
      hdv _ (by split_ifs <;> omega) (by split_ifs <;> omega)]
    split_ifs <;> omega

/-- Child `e` has both parents at slot `e`. -/
theorem expansion_child_e (P e : ℕ) (he : e < P) : qE P e e = e ∧ qE P e (e + 1) = e := by
  constructor
  · rw [qE_eval P e e (by positivity) (by omega)]; simp
  · rw [qE_eval P e (e + 1) (by positivity) (by omega)]; simp

/-- For `P ≥ 2` the three children `e-1`, `e`, `e+1` are distinct modulo `P+1`. -/
theorem expansion_three_distinct (P e : ℕ) (hP : 2 ≤ P) :
    ¬ ((e : ℤ) - 1 ≡ e [ZMOD (P + 1 : ℕ)]) ∧ ¬ ((e : ℤ) ≡ e + 1 [ZMOD (P + 1 : ℕ)]) ∧
      ¬ ((e : ℤ) - 1 ≡ e + 1 [ZMOD (P + 1 : ℕ)]) := by
  simp only [Int.modEq_iff_dvd]
  have hd : ∀ k : ℤ, 0 < k → k < ((P + 1 : ℕ) : ℤ) → ¬ (((P + 1 : ℕ) : ℤ) ∣ k) := by
    intro k hk1 hk2 ⟨c, hc⟩
    push_cast at hk2 hc
    have h1 : c < 1 := by by_contra hh; push_neg at hh; nlinarith
    have h2 : 0 < c := by by_contra hh; push_neg at hh; nlinarith
    omega
  refine ⟨?_, ?_, ?_⟩
  · intro h; apply hd 1 (by norm_num) (by push_cast; omega); convert h using 1; ring
  · intro h; apply hd 1 (by norm_num) (by push_cast; omega); convert h using 1; ring
  · intro h; apply hd 2 (by norm_num) (by push_cast; omega); convert h using 1; ring

/-! ### Canonical model: every block is well-formed -/

theorem q_cong (t : ℕ) {z z' : ℤ} (h : z ≡ z' [ZMOD S.P (t + 1)]) :
    S.q t z ≡ S.q t z' [ZMOD S.P t] := by
  obtain ⟨c, hc⟩ := Int.modEq_iff_dvd.1 h
  have : z' = z + c * S.P (t + 1) := by linarith
  rw [Int.modEq_iff_dvd, this, q2_int]
  exact ⟨c, by ring⟩

theorem lam_mod (w : List Bool) (t : ℕ) (hw : w.length ≤ t) (y : ℤ) :
    lam S t w (y % S.P t) % S.P (t - w.length) = lam S t w y % S.P (t - w.length) := by
  have h := lam_shift S w t (y / S.P t) (y % S.P t) hw
  rw [Int.emod_add_ediv_mul] at h
  rw [h, Int.add_mul_emod_self_right]

/-- Canonical blocks `(layer, slot)`; parents are the reduced lifted parent slots. -/
def canonEF (S : Sched) : EF (ℕ × ℤ) where
  layer b := b.1
  slot b := b.2
  pa b := match b.1 with
    | 0 => none
    | t + 1 => some (t, S.q t b.2 % S.P t)
  pb b := match b.1 with
    | 0 => none
    | t + 1 => some (t, S.q t (b.2 + 1) % S.P t)

theorem canon_pa_succ (t : ℕ) (z : ℤ) :
    (canonEF S).pa (t + 1, z) = some (t, S.q t z % S.P t) := rfl

theorem canon_pb_succ (t : ℕ) (z : ℤ) :
    (canonEF S).pb (t + 1, z) = some (t, S.q t (z + 1) % S.P t) := rfl

theorem canon_walk : ∀ (w : List Bool) (T : ℕ) (z : ℤ), w ≠ [] → w.length ≤ T →
    ewalk (canonEF S) w (T, z) = some (T - w.length, lam S T w z % S.P (T - w.length)) := by
  intro w
  induction w with
  | nil => intro T z h; exact absurd rfl h
  | cons s w ih =>
    intro T z _ hlen
    obtain ⟨T, rfl⟩ : ∃ T', T = T' + 1 := ⟨T - 1, by simp at hlen; omega⟩
    simp only [List.length_cons] at hlen ⊢
    by_cases hw : w = []
    · subst hw
      cases s <;> simp [ewalk, EF.step, canon_pa_succ, canon_pb_succ, lam]
    · have key : ∀ y, ewalk (canonEF S) w (T, y) =
          some (T - w.length, lam S T w y % S.P (T - w.length)) := fun y => ih T y hw (by omega)
      have hmod := lam_mod (S := S) w T (by omega)
      cases s
      · simp only [ewalk, EF.step, canon_pa_succ, canon_pb_succ, Option.bind_some, lam]
        rw [key, hmod, show T + 1 - (w.length + 1) = T - w.length by omega]
      · simp only [ewalk, EF.step, canon_pa_succ, canon_pb_succ, Option.bind_some, lam]
        rw [key, hmod, show T + 1 - (w.length + 1) = T - w.length by omega]

theorem canon_wfe : ∀ (t : ℕ) (z : ℤ), WFe S (canonEF S) (t, z) := by
  intro t
  induction t with
  | zero => intro z; exact WFe.gen rfl rfl rfl
  | succ t ih =>
    intro z
    have hP := S.P_pos
    refine WFe.step (l := (t, S.q t z % S.P t)) (r := (t, S.q t (z + 1) % S.P t)) (t := t)
      rfl rfl rfl rfl rfl ?_ ?_ (ih _) (ih _) ?_ ?_ ?_
    · exact Int.mod_modEq _ _
    · exact Int.mod_modEq _ _
    · intro h; simp only [canonEF] at h ⊢; rw [h]
    · intro hne ht
      obtain ⟨t', rfl⟩ : ∃ t', t = t' + 1 := ⟨t - 1, by omega⟩
      simp only [canonEF] at hne ⊢
      have hq1 : S.q (t' + 1) (z + 1) = S.q (t' + 1) z + 1 := by
        have := S.q1 (t' + 1) z; omega
      have hc1 : S.q (t' + 1) z % S.P (t' + 1) + 1 ≡ S.q (t' + 1) (z + 1) [ZMOD S.P (t' + 1)] := by
        rw [hq1]; exact (Int.mod_modEq _ _).add_right 1
      have hc2 : S.q (t' + 1) (z + 1) % S.P (t' + 1) ≡ S.q (t' + 1) (z + 1) [ZMOD S.P (t' + 1)] :=
        Int.mod_modEq _ _
      have := q_cong t' (hc1.trans hc2.symm)
      show some (t', S.q t' (S.q (t' + 1) z % S.P (t' + 1) + 1) % S.P t') =
        some (t', S.q t' (S.q (t' + 1) (z + 1) % S.P (t' + 1)) % S.P t')
      rw [this]
    · intro m hm1 hm2 hend
      have fa := canon_walk (S := S) (List.replicate m false) (t + 1) z
        (by simp; omega) (by simpa using hm2)
      have fb := canon_walk (S := S) (List.replicate m true) (t + 1) z
        (by simp; omega) (by simpa using hm2)
      simp only [List.length_replicate] at fa fb
      have e1 : follow (canonEF S).pa m (t + 1, z) =
          ewalk (canonEF S) (List.replicate m false) (t + 1, z) :=
        follow_step (F := canonEF S) false m _
      have e2 : follow (canonEF S).pb m (t + 1, z) =
          ewalk (canonEF S) (List.replicate m true) (t + 1, z) :=
        follow_step (F := canonEF S) true m _
      rw [e1, e2, fa, fb]
      change Rend S (t + 1) m z = Lend S (t + 1) m z + S.P (t + 1 - m) at hend
      have : lam S (t + 1) (List.replicate m true) z % S.P (t + 1 - m) =
          lam S (t + 1) (List.replicate m false) z % S.P (t + 1 - m) := by
        have h1 : lam S (t + 1) (List.replicate m true) z = Rend S (t + 1) m z := rfl
        have h2 : lam S (t + 1) (List.replicate m false) z = Lend S (t + 1) m z := rfl
        rw [h1, h2, hend]
        have := Int.add_mul_emod_self_left (Lend S (t + 1) m z) (S.P (t + 1 - m) : ℤ) 1
        simpa using this
      rw [this]

/-! ### B4. A concrete model with a real expansion -/

/-- `P 0 = 2`, one expansion between layers `1` and `0` (`P 1 = 3`), constant afterwards. -/
def exSched : Sched where
  P := fun t => if t = 0 then 2 else 3
  q := fun t z => if t = 0 then qE 2 1 z else z
  P_pos := by intro t; split_ifs <;> norm_num
  q1 := by
    intro t z
    by_cases ht : t = 0
    · subst ht; simpa using qE_q1 2 1 (by norm_num) z
    · simp [ht]
  q2 := by
    intro t z
    by_cases ht : t = 0
    · subst ht
      have := qE_q2 2 1 z
      simpa using this
    · simp [ht]

/-- **B4.** Every block of the canonical model of `exSched` is well-formed; the schedule has a
genuine expansion (`q 0 (1+1) = q 0 1`), and the Seam premise holds non-vacuously after it:
at the block `(4,1)` the pure-left and pure-right walks of length `4` end one period of layer
`0` apart, and those of length `3` one period of layer `1` apart. -/
theorem exModel :
    (∀ b : ℕ × ℤ, WFe exSched (canonEF exSched) b) ∧
    exSched.q 0 (1 + 1) = exSched.q 0 1 ∧
    Rend exSched 4 4 1 = Lend exSched 4 4 1 + exSched.P 0 ∧
    Rend exSched 4 3 1 = Lend exSched 4 3 1 + exSched.P 1 ∧
    (∃ c, follow (canonEF exSched).pa 4 (4, 1) = some c ∧
      follow (canonEF exSched).pb 4 (4, 1) = some c) := by
  have h4 : Rend exSched 4 4 1 = Lend exSched 4 4 1 + exSched.P 0 := by
    simp [Rend, Lend, lam, exSched, qE]
  refine ⟨fun b => canon_wfe b.1 b.2, ?_, h4, ?_, ?_⟩
  · simp [exSched, qE]
  · simp [Rend, Lend, lam, exSched, qE]
  · have fa := canon_walk (S := exSched) (List.replicate 4 false) 4 1 (by simp) (by simp)
    have fb := canon_walk (S := exSched) (List.replicate 4 true) 4 1 (by simp) (by simp)
    have v1 : lam exSched 4 (List.replicate 4 false) 1 = 1 := by simp [lam, exSched, qE]
    have v2 : lam exSched 4 (List.replicate 4 true) 1 = 3 := by simp [lam, exSched, qE]
    rw [v1] at fa
    rw [v2] at fb
    simp only [List.length_replicate] at fa fb
    refine ⟨(0, 1), ?_, ?_⟩
    · exact (follow_step (F := canonEF exSched) false 4 (4, 1)).trans
        (fa.trans (by simp [exSched]))
    · exact (follow_step (F := canonEF exSched) true 4 (4, 1)).trans
        (fb.trans (by simp [exSched]))

/-! ### B5. Margin schedules from an elastic schedule -/

/-- Normalised coordinates `(layer, slot ∈ [0, P layer))`. -/
def Cx (S : Sched) := {c : ℕ × ℤ // 0 ≤ c.2 ∧ c.2 < S.P c.1}

instance (S : Sched) : DecidableEq (Cx S) := fun a b => decidable_of_iff (a.1 = b.1) Subtype.ext_iff.symm

/-- An elastic schedule is a `Margin` schedule: coordinates are normalised
`(layer, slot)`, `cl c`/`cr c` the reduced lifted parent slots. Types line up, so Margin's
theorems A3 to A6 apply under expansion; the only thing to supply is the genesis map. -/
def toMF (S : Sched) {B : Type} (F : EF B) (votes : B → Finset B) (gen : Cx S → B)
    (hgen : ∀ c : Cx S, c.1.1 = 0 → F.layer (gen c) = 0 ∧ F.slot (gen c) % S.P 0 = c.1.2) :
    Margin.MF (Cx S) B where
  layer c := c.1.1
  cl c := ⟨(c.1.1 - 1, S.q (c.1.1 - 1) c.1.2 % S.P (c.1.1 - 1)),
    Int.emod_nonneg _ (by have := S.P_pos (c.1.1 - 1); omega),
    Int.emod_lt_of_pos _ (by have := S.P_pos (c.1.1 - 1); omega)⟩
  cr c := ⟨(c.1.1 - 1, S.q (c.1.1 - 1) (c.1.2 + 1) % S.P (c.1.1 - 1)),
    Int.emod_nonneg _ (by have := S.P_pos (c.1.1 - 1); omega),
    Int.emod_lt_of_pos _ (by have := S.P_pos (c.1.1 - 1); omega)⟩
  coord b := ⟨(F.layer b, F.slot b % S.P (F.layer b)),
    Int.emod_nonneg _ (by have := S.P_pos (F.layer b); omega),
    Int.emod_lt_of_pos _ (by have := S.P_pos (F.layer b); omega)⟩
  pa := F.pa
  pb := F.pb
  votes := votes
  gen := gen
  coord_gen := by
    intro c hc
    obtain ⟨h1, h2⟩ := hgen c hc
    apply Subtype.ext
    obtain ⟨⟨t, x⟩, hx1, hx2⟩ := c
    simp only at hc h1 h2 hx1 hx2 ⊢
    subst hc
    rw [h1, h2]
  layer_cl := by intro c hc; simp only at hc ⊢; omega
  layer_cr := by intro c hc; simp only at hc ⊢; omega

/-- The left parent of a well-formed block sits at the schedule's left parent coordinate. -/
theorem toMF_cl {B : Type} {S : Sched} {F : EF B} {b l : B} {t : ℕ} (hlay : F.layer b = t + 1)
    (hl : F.layer l = t) (sl : F.slot l ≡ S.q t (F.slot b) [ZMOD S.P t]) :
    F.slot l % S.P t = S.q t (F.slot b % S.P (t + 1)) % S.P t := by
  have h1 : S.q t (F.slot b % S.P (t + 1)) ≡ S.q t (F.slot b) [ZMOD S.P t] :=
    q_cong t (Int.mod_modEq _ _)
  exact sl.trans h1.symm

end Elastic
end Weave

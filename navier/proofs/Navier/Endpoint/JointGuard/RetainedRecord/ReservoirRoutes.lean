import Navier.Endpoint.JointGuard.Isolation
import Mathlib.Analysis.Normed.Module.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! A revealed reservoir pair determines which fixed physical guard first reaches its threshold. -/

noncomputable section

namespace Navier.Endpoint.JointGuard.RetainedRecord.Reservoir

open Set Finset

abbrev Parameter (d : ℕ) := Fin d → ℝ
abbrev Cell (d : ℕ) := Bool ⊕ (Fin d × Bool)
abbrev State (d : ℕ) := Cell d → ℝ

variable {d : ℕ}

def Admissible (b : Parameter d) : Prop := ∀ r, |b r| < 1/20

/-- False labels the first leading cell and the plus member of each reservoir pair. -/
def initial (b : Parameter d) : State d
  | .inl false => 41/40
  | .inl true => 39/40
  | .inr (r,false) => 39/20 + b r
  | .inr (r,true) => 41/20 - b r

def pairDifference (q : Fin d) (x : State d) : ℝ := x (.inr (q,false)) - x (.inr (q,true))

/-- The route reads its selected pair in the autonomous affine velocity law. -/
def velocity (q : Fin d) (x : State d) : State d
  | .inl false => 1 + pairDifference q x / 2
  | .inl true => 1 - pairDifference q x / 2
  | .inr (r,_) => if r = q then -1 else 0

def elapsed (E t : ℝ) : ℝ := max 0 (t-E)

def history (b : Parameter d) (q : Fin d) (E t : ℝ) : State d :=
  initial b + elapsed E t • velocity q (initial b)

def inventory (x : State d) : ℝ :=
  x (.inl false) + x (.inl true) + ∑ r, (x (.inr (r,false)) + x (.inr (r,true)))

theorem inventory_eq_sum (x : State d) : inventory x = ∑ k, x k := by
  simp [inventory, Fintype.sum_sum_type, Fintype.sum_prod_type, add_comm]

theorem prefix_constant (b : Parameter d) (q : Fin d) {E t : ℝ} (ht : t ≤ E) :
    history b q E t = initial b := by simp [history, elapsed, max_eq_left (sub_nonpos.mpr ht)]

theorem history_injective (q : Fin d) (E : ℝ) : Function.Injective (fun b : Parameter d => history b q E) := by
  intro b c h
  funext r
  have equal := congrFun (congrFun h E) (.inr (r,false))
  simpa only [prefix_constant _ _ (le_refl E), initial, add_right_inj] using equal

theorem continuous_history (b : Parameter d) (q : Fin d) (E : ℝ) : Continuous (history b q E) := by
  unfold history elapsed
  fun_prop

theorem selected_pair (b : Parameter d) (q : Fin d) (E t : ℝ) :
    pairDifference q (history b q E t) = -1/10 + 2*b q := by
  simp [pairDifference, history, initial, velocity, smul_eq_mul]
  ring

theorem suffix_advance (b : Parameter d) (q : Fin d) {E t h : ℝ} (ht : E ≤ t) (hh : 0 ≤ h) :
    history b q E (t+h) = history b q E t + h • velocity q (history b q E t) := by
  have hv : velocity q (history b q E t) = velocity q (initial b) := by
    funext k
    obtain l | ⟨r,l⟩ := k
    · cases l <;> simp only [velocity, selected_pair] <;> simp [pairDifference, initial] <;> ring
    · rfl
  rw [hv]
  funext k
  simp only [history, elapsed, max_eq_right (sub_nonneg.mpr ht),
    max_eq_right (show 0 ≤ t+h-E by linarith), Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  ring

theorem inventory_history (b : Parameter d) (q : Fin d) (E t : ℝ) :
    inventory (history b q E t) = 2+4*(d:ℝ) := by
  have pair (r : Fin d) : history b q E t (.inr (r,false)) + history b q E t (.inr (r,true)) =
      4 - (if r = q then 2*elapsed E t else 0) := by
    by_cases he : r = q <;> simp [history, initial, velocity, he, smul_eq_mul] <;> ring
  simp only [inventory, pair, sum_sub_distrib, sum_const, card_univ, Fintype.card_fin,
    nsmul_eq_mul, sum_ite_eq']
  simp [history, initial, velocity, pairDifference, smul_eq_mul]
  ring

def slope (z : ℝ) : Bool → ℝ
  | false => 19/20 + z
  | true => 21/20 - z

def deficit : Bool → ℝ
  | false => 19/40
  | true => 21/40

def guards (b : Parameter d) (q : Fin d) (E t : ℝ) (l : Bool) : ℝ :=
  history b q E t (.inl l) - 3/2

theorem guard_formula (b : Parameter d) (q : Fin d) (E t : ℝ) (l : Bool) :
    guards b q E t l = elapsed E t * slope (b q) l - deficit l := by
  cases l <;> simp [guards, history, initial, velocity, pairDifference, slope, deficit, smul_eq_mul] <;> ring

theorem incoming_guards (b : Parameter d) (q : Fin d) (E : ℝ) {t : ℝ} (ht : t ≤ E) :
    guards b q E t false = -19/40 ∧ guards b q E t true = -21/40 ∧
      guards b q E t false - guards b q E t true = 1/20 := by
  norm_num [guards, prefix_constant b q ht, initial]

private theorem slope_pos {z : ℝ} (hz : |z| < 1/20) (l : Bool) : 0 < slope z l := by
  obtain ⟨hn,hp⟩ := abs_lt.mp hz
  cases l <;> dsimp [slope] <;> linarith

theorem physical_positive {b : Parameter d} (hb : Admissible b) (q : Fin d) {E t : ℝ}
    (ht : t ≤ E+1) : ∀ k, 9/10 < history b q E t k := by
  have hlo : 0 ≤ elapsed E t := le_max_left _ _
  have hhi : elapsed E t ≤ 1 := max_le (by norm_num) (by linarith)
  rintro (l | ⟨r,l⟩)
  · have hs := mul_nonneg hlo (slope_pos (hb q) l).le
    have hg := guard_formula b q E t l
    unfold guards at hg
    cases l <;> dsimp [deficit] at hg <;> linarith
  · obtain ⟨hn,hp⟩ := abs_lt.mp (hb r)
    cases l <;> by_cases h : r = q <;> simp [history, initial, velocity, h, smul_eq_mul] at * <;> linarith

def root (z : ℝ) (l : Bool) : ℝ := deficit l / slope z l

private theorem root_pos {z : ℝ} (hz : |z| < 1/20) (l : Bool) : 0 < root z l :=
  div_pos (by cases l <;> norm_num [deficit]) (slope_pos hz l)

theorem root_in_suffix {z : ℝ} (hz : |z| < 1/20) (l : Bool) : root z l ∈ Set.Ioo 0 1 := by
  obtain ⟨hn,hp⟩ := abs_lt.mp hz
  refine ⟨root_pos hz l, (div_lt_iff₀ (slope_pos hz l)).2 ?_⟩
  cases l <;> dsimp [slope, deficit] <;> linarith

theorem root_order {z : ℝ} (hz : |z| < 1/20) :
    (root z false < root z true ↔ 0 < z) ∧ (root z true < root z false ↔ z < 0) := by
  unfold root
  rw [div_lt_div_iff₀ (slope_pos hz false) (slope_pos hz true),
    div_lt_div_iff₀ (slope_pos hz true) (slope_pos hz false)]
  simp only [deficit, slope]
  constructor <;> constructor <;> intro h <;> linarith

theorem guard_reached_iff {b : Parameter d} (hb : Admissible b) (q : Fin d) (E t : ℝ) (l : Bool) :
    0 ≤ guards b q E t l ↔ E + root (b q) l ≤ t := by
  rw [guard_formula, sub_nonneg, ← div_le_iff₀ (slope_pos (hb q) l)]
  change root (b q) l ≤ max 0 (t-E) ↔ _
  rw [le_max_iff, or_iff_right (not_le_of_gt (root_pos (hb q) l))]
  constructor <;> intro h <;> linarith

theorem label_first_reach {b : Parameter d} (hb : Admissible b) (q : Fin d) {E : ℝ} (hE : 0 ≤ E)
    (l : Bool) : FirstReach.IsFirstReach (fun t => guards b q E t l) 0 (E+root (b q) l) :=
  ⟨add_nonneg hE (root_pos (hb q) l).le, (guard_reached_iff hb q E _ l).2 le_rfl,
    fun t ht => lt_of_not_ge fun reached => ht.2.not_ge ((guard_reached_iff hb q E t l).1 reached)⟩

theorem guard_at_root {b : Parameter d} (hb : Admissible b) (q : Fin d) (E : ℝ) (l : Bool) :
    guards b q E (E+root (b q) l) l = 0 := by
  rw [guard_formula, elapsed, add_sub_cancel_left, max_eq_right (root_pos (hb q) l).le, root,
    div_mul_cancel₀ _ (slope_pos (hb q) l).ne', sub_self]

def firstTime (z E : ℝ) : ℝ := E + min (root z false) (root z true)

private theorem firstTime_le (z E : ℝ) (l : Bool) : firstTime z E ≤ E + root z l := by
  cases l
  · exact add_le_add_right (min_le_left ..) _
  · exact add_le_add_right (min_le_right ..) _

theorem first_contact {b : Parameter d} (hb : Admissible b) (q : Fin d) {E : ℝ} (hE : 0 ≤ E) :
    FirstContact (guards b q E) 0 (firstTime (b q) E) := by
  refine ⟨add_nonneg hE (le_min (root_pos (hb q) false).le (root_pos (hb q) true).le), ?_, ?_⟩
  · rcases le_total (root (b q) false) (root (b q) true) with h | h
    · exact ⟨false, (guard_reached_iff hb q E _ false).2 (by simp [firstTime, min_eq_left h])⟩
    · exact ⟨true, (guard_reached_iff hb q E _ true).2 (by simp [firstTime, min_eq_right h])⟩
  · intro t ht l
    exact lt_of_not_ge fun h =>
      ht.2.not_ge ((firstTime_le _ _ l).trans ((guard_reached_iff hb q E t l).1 h))

theorem first_contact_time {b : Parameter d} (hb : Admissible b) (q : Fin d) {E t : ℝ}
    (hE : 0 ≤ E) (h : FirstContact (guards b q E) 0 t) : t = firstTime (b q) E := by
  have canonical := first_contact hb q hE
  obtain ⟨l,hl⟩ := h.reached
  obtain ⟨k,hk⟩ := canonical.reached
  exact le_antisymm (le_of_not_gt fun ht => (h.earlier _ ⟨canonical.after_origin,ht⟩ k).not_ge hk)
    (le_of_not_gt fun ht => (canonical.earlier _ ⟨h.after_origin,ht⟩ l).not_ge hl)

/-- The first label set is a singleton on either open sign half and both labels at zero. -/
def signLabels (z : ℝ) : Set Bool :=
  if 0 < z then {false} else if z < 0 then {true} else univ

theorem physical_first_labels {b : Parameter d} (hb : Admissible b) (q : Fin d) (E : ℝ) :
    contactLabels (guards b q E) (firstTime (b q) E) = signLabels (b q) := by
  have ord := root_order (hb q)
  ext l
  change 0 ≤ guards b q E (firstTime (b q) E) l ↔ _
  rw [guard_reached_iff hb q, firstTime, add_le_add_iff_left]
  rcases lt_trichotomy (b q) 0 with hn | he | hp
  · have ho := ord.2.2 hn
    cases l <;> simp [signLabels, hn, hn.not_gt, min_eq_right ho.le, ho.not_ge]
  · cases l <;> norm_num [he, signLabels, root, slope, deficit]
  · have ho := ord.1.2 hp
    cases l <;> simp [signLabels, hp, min_eq_left ho.le, ho.not_ge]

theorem firstTime_bracket {z E : ℝ} (hz : |z| < 1/20) :
    E+19/40 < firstTime z E ∧ firstTime z E ≤ E+1/2 := by
  obtain ⟨hn,hp⟩ := abs_lt.mp hz
  have lower (l : Bool) : 19/40 < root z l := by
    apply (lt_div_iff₀ (slope_pos hz l)).2
    cases l <;> dsimp [slope, deficit] <;> linarith
  refine ⟨add_lt_add_right (lt_min (lower false) (lower true)) _, add_le_add_right ?_ _⟩
  rcases le_total 0 z with h | h
  · apply (min_le_left ..).trans
    apply (div_le_iff₀ (slope_pos hz false)).2
    dsimp [slope, deficit]
    linarith
  · apply (min_le_right ..).trans
    apply (div_le_iff₀ (slope_pos hz true)).2
    dsimp [slope, deficit]
    linarith

/-- Opposite labels can have exactly the same physical first timestamp. -/
theorem matched_firstTime (E u : ℝ) (hu : 0 < u) (hp : |19*u| < 1/20) (hn : |(-21)*u| < 1/20) :
    firstTime (19*u) E = firstTime ((-21)*u) E := by
  have hpos := (root_order hp).1.2 (show 0 < 19*u by positivity)
  have hneg := (root_order hn).2.2 (show (-21)*u < 0 by linarith)
  simp only [firstTime, min_eq_left hpos.le, min_eq_right hneg.le]
  congr 1
  apply (div_eq_div_iff (slope_pos hp false).ne' (slope_pos hn true).ne').2
  dsimp [slope, deficit]
  ring

theorem selected_read_recovers (b : Parameter d) (q : Fin d) (E t : ℝ) :
    (pairDifference q (history b q E t) + 1/10)/2 = b q := by rw [selected_pair]; ring

theorem later_guard_recovers (b : Parameter d) (q : Fin d) (E : ℝ) {s : ℝ} (hs : 0 < s) :
    (guards b q E (E+s) false + 19/40)/s - 19/20 = b q := by
  rw [guard_formula]
  simp only [elapsed, add_sub_cancel_left, max_eq_right hs.le, slope, deficit, sub_add_cancel]
  field_simp [hs.ne']
  ring

theorem exact_roots :
    root (-1/40) false = 19/37 ∧ root (-1/40) true = 21/43 ∧
    root (1/40) false = 19/39 ∧ root (1/40) true = 21/41 ∧
    root 0 false = 1/2 ∧ root 0 true = 1/2 := by norm_num [root, slope, deficit]

theorem rational_clock_control (E : ℝ) :
    firstTime (19/980) E = E+49/100 ∧ firstTime (-3/140) E = E+49/100 ∧
      signLabels (19/980) = {false} ∧ signLabels (-3/140) = {true} := by
  norm_num [firstTime, root, slope, deficit, signLabels]

end Navier.Endpoint.JointGuard.RetainedRecord.Reservoir

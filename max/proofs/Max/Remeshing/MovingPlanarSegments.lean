import Max.Remeshing.MovingPlanar
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith

/-! Exact closed-segment contact and designated-endpoint incidence in the plane. -/

namespace Max.MovingPlanar

set_option autoImplicit false

variable {F : Type*}

def InCoordinateBox [Ring F] [LE F] (a b p : Point F) : Prop :=
  (p.1 - a.1) * (p.1 - b.1) ≤ 0 ∧ (p.2 - a.2) * (p.2 - b.2) ≤ 0

def EndpointContact [Ring F] [LE F] (a b p : Point F) : Prop :=
  orientation a b p = 0 ∧ InCoordinateBox a b p

def ProperCross [Ring F] [LT F] (a b c d : Point F) : Prop :=
  orientation a b c * orientation a b d < 0 ∧ orientation c d a * orientation c d b < 0

/-- A proper crossing or a contact witnessed by one of the four endpoints. -/
def ClosedContact [Ring F] [LE F] [LT F] (a b c d : Point F) : Prop :=
  ProperCross a b c d ∨ EndpointContact a b c ∨ EndpointContact a b d ∨
    EndpointContact c d a ∨ EndpointContact c d b

instance [Ring F] [LE F] [DecidableLE F] (a b p : Point F) : Decidable (InCoordinateBox a b p) := by
  unfold InCoordinateBox
  infer_instance

instance [Ring F] [LE F] [DecidableLE F] [DecidableEq F] (a b p : Point F) :
    Decidable (EndpointContact a b p) := by
  unfold EndpointContact
  infer_instance

instance [Ring F] [LT F] [DecidableLT F] (a b c d : Point F) : Decidable (ProperCross a b c d) := by
  unfold ProperCross
  infer_instance

instance [Ring F] [LE F] [LT F] [DecidableLE F] [DecidableLT F] [DecidableEq F]
    (a b c d : Point F) : Decidable (ClosedContact a b c d) := by
  unfold ClosedContact
  infer_instance

private theorem scalar_bounds (a b t : ℝ) (hl : 0 ≤ t) (hr : t ≤ 1) :
    (a ≤ a + t * (b - a) ∧ a + t * (b - a) ≤ b) ∨
    (b ≤ a + t * (b - a) ∧ a + t * (b - a) ≤ a) := by
  rcases le_total a b with h | h
  · exact Or.inl ⟨by linarith [mul_nonneg hl (sub_nonneg.mpr h)],
      by nlinarith [mul_nonneg (sub_nonneg.mpr hr) (sub_nonneg.mpr h)]⟩
  · exact Or.inr ⟨by nlinarith [mul_nonneg (sub_nonneg.mpr hr) (sub_nonneg.mpr h)],
      by nlinarith [mul_nonneg hl (sub_nonneg.mpr h)]⟩

private theorem in_bounds_iff (a b x : ℝ) :
    (x - a) * (x - b) ≤ 0 ↔ (a ≤ x ∧ x ≤ b) ∨ (b ≤ x ∧ x ≤ a) := by
  rw [mul_nonpos_iff]
  simp only [sub_nonneg, sub_nonpos]
  tauto

private theorem fraction_in_unit {a b x : ℝ} (hne : b - a ≠ 0)
    (inside : (x - a) * (x - b) ≤ 0) : 0 ≤ (x - a) / (b - a) ∧ (x - a) / (b - a) ≤ 1 := by
  have h := (in_bounds_iff a b x).mp inside
  rcases lt_or_gt_of_ne hne with neg | pos
  · exact ⟨div_nonneg_of_nonpos (by rcases h with h | h <;> linarith) neg.le,
      (div_le_one_of_neg neg).mpr (by rcases h with h | h <;> linarith)⟩
  · exact ⟨div_nonneg (by rcases h with h | h <;> linarith) pos.le,
      (div_le_one₀ pos).mpr (by rcases h with h | h <;> linarith)⟩

private theorem param_x {a b p : Point ℝ} (hx : b.1 - a.1 ≠ 0) (line : orientation a b p = 0) :
    segmentPoint a b ((p.1 - a.1) / (b.1 - a.1)) = p := by
  apply Prod.ext
  · simp [segmentPoint, div_mul_cancel₀ _ hx]
  · dsimp [segmentPoint]
    field_simp [hx]
    unfold orientation at line
    linear_combination -line

private theorem param_y {a b p : Point ℝ} (hy : b.2 - a.2 ≠ 0) (line : orientation a b p = 0) :
    segmentPoint a b ((p.2 - a.2) / (b.2 - a.2)) = p := by
  apply Prod.ext
  · dsimp [segmentPoint]
    field_simp [hy]
    unfold orientation at line
    linear_combination line
  · simp [segmentPoint, div_mul_cancel₀ _ hy]

private theorem diff_axis {a b : Point ℝ} (hne : a ≠ b) : b.1 - a.1 ≠ 0 ∨ b.2 - a.2 ≠ 0 := by
  by_contra! h
  exact hne (Prod.ext (sub_eq_zero.mp h.1).symm (sub_eq_zero.mp h.2).symm)

private theorem has_parameter {a b p : Point ℝ} (hne : a ≠ b) (line : orientation a b p = 0) :
    ∃ t, segmentPoint a b t = p := by
  rcases diff_axis hne with hx | hy
  · exact ⟨_, param_x hx line⟩
  · exact ⟨_, param_y hy line⟩

theorem segmentPoint_injective {a b : Point ℝ} (hne : a ≠ b) : Function.Injective (segmentPoint a b) := by
  intro t u same
  rcases diff_axis hne with hx | hy
  · exact mul_right_cancel₀ hx (add_left_cancel (congrArg Prod.fst same))
  · exact mul_right_cancel₀ hy (add_left_cancel (congrArg Prod.snd same))

private theorem nested_param (a b : Point ℝ) (u v t : ℝ) :
    segmentPoint (segmentPoint a b u) (segmentPoint a b v) t = segmentPoint a b (u + t * (v - u)) := by
  apply Prod.ext <;> dsimp [segmentPoint] <;> ring

private theorem on_left (a b : Point ℝ) : OnSegment a b a := ⟨0, le_rfl, zero_le_one, segmentPoint_zero _ _⟩

private theorem on_right (a b : Point ℝ) : OnSegment a b b := ⟨1, zero_le_one, le_rfl, segmentPoint_one _ _⟩

theorem onSegment_iff_endpointContact (a b p : Point ℝ) : OnSegment a b p ↔ EndpointContact a b p := by
  constructor
  · intro on
    refine ⟨orientation_onSegment on, ?_⟩
    obtain ⟨t, hl, hr, rfl⟩ := on
    exact ⟨(in_bounds_iff _ _ _).mpr (scalar_bounds a.1 b.1 t hl hr),
      (in_bounds_iff _ _ _).mpr (scalar_bounds a.2 b.2 t hl hr)⟩
  · rintro ⟨line, hx, hy⟩
    by_cases h : a = b
    · subst b
      have h₁ := (in_bounds_iff _ _ _).mp hx
      have h₂ := (in_bounds_iff _ _ _).mp hy
      have heq : p = a := Prod.ext (by rcases h₁ with h | h <;> exact le_antisymm h.2 h.1)
        (by rcases h₂ with h | h <;> exact le_antisymm h.2 h.1)
      simpa [heq] using on_left a a
    · rcases diff_axis h with h | h
      · exact ⟨_, (fraction_in_unit h hx).1, (fraction_in_unit h hx).2, param_x h line⟩
      · exact ⟨_, (fraction_in_unit h hy).1, (fraction_in_unit h hy).2, param_y h line⟩

/-- A strict common side excludes every point of the two closed segments. -/
theorem disjoint_of_sameSide {a b c d : Point ℝ} (side : 0 < orientation a b c * orientation a b d) :
    ¬Intersect a b c d := by
  rintro ⟨p, left, t, hl, hr, rfl⟩
  have zero := orientation_onSegment left
  rw [orientation_segmentPoint] at zero
  have mix : orientation a b c + t * (orientation a b d - orientation a b c) = 0 := by
    linarith only [zero]
  have bounds := scalar_bounds (orientation a b c) (orientation a b d) t hl hr
  rw [mix] at bounds
  have h := (in_bounds_iff _ _ _).mpr bounds
  simpa using (not_le.mpr side) (by simpa using h)

theorem meetOnly_of_orientation_ne {s u v : Point ℝ} (hne : orientation s u v ≠ 0) :
    MeetOnlyAt s u v := by
  rintro p left ⟨t, _, _, rfl⟩
  have zero := orientation_onSegment left
  rw [orientation_segmentPoint, orientation_first] at zero
  have ht : t = 0 := (mul_eq_zero.mp (by simpa using zero)).resolve_right hne
  simp [ht]

private theorem scale_zero_of_straddle {a b t w : ℝ} (side : a * b < 0) (ht : 0 ≤ t) (hw : 0 ≤ w)
    (same : t * a = w * b) : t = 0 := by
  by_contra ht₀
  have pos := lt_of_le_of_ne ht (Ne.symm ht₀)
  rcases mul_neg_iff.mp side with ⟨ha, hb⟩ | ⟨ha, hb⟩
  · linarith [mul_pos pos ha, mul_nonpos_of_nonneg_of_nonpos hw hb.le]
  · linarith [mul_neg_of_pos_of_neg pos ha, mul_nonneg hw hb.le]

theorem meetOnly_of_x_straddle {s u v : Point ℝ} (side : (u.1 - s.1) * (v.1 - s.1) < 0) :
    MeetOnlyAt s u v := by
  rintro p ⟨t, ht, _, rfl⟩ ⟨w, hw, _, same⟩
  have h : t = 0 := scale_zero_of_straddle side ht hw (add_left_cancel (congrArg Prod.fst same.symm))
  simp [h]

theorem meetOnly_of_y_straddle {s u v : Point ℝ} (side : (u.2 - s.2) * (v.2 - s.2) < 0) :
    MeetOnlyAt s u v := by
  rintro p ⟨t, ht, _, rfl⟩ ⟨w, hw, _, same⟩
  have h : t = 0 := scale_zero_of_straddle side ht hw (add_left_cancel (congrArg Prod.snd same.symm))
  simp [h]

private theorem orientation_difference (a b c d : Point ℝ) :
    orientation c d a - orientation c d b = -(orientation a b c - orientation a b d) := by
  unfold orientation
  ring

private theorem opposite_ne {x y : ℝ} (h : x * y < 0) : x ≠ y := by
  rintro rfl
  nlinarith only [h, sq_nonneg x]

private theorem zero_weight {x y : ℝ} (opposite : x * y < 0) : 0 ≤ x / (x - y) ∧ x / (x - y) ≤ 1 := by
  rcases mul_neg_iff.mp opposite with ⟨hx, hy⟩ | ⟨hx, hy⟩
  · have pos : 0 < x - y := by linarith
    exact ⟨div_nonneg hx.le pos.le, (div_le_one₀ pos).mpr (by linarith)⟩
  · have neg : x - y < 0 := by linarith
    exact ⟨div_nonneg_of_nonpos hx.le neg.le, (div_le_one_of_neg neg).mpr (by linarith)⟩

private theorem intersect_of_properCross {a b c d : Point ℝ} (cross : ProperCross a b c d) :
    Intersect a b c d := by
  obtain ⟨hs, ht⟩ := cross
  have den := sub_ne_zero.mpr (opposite_ne hs)
  obtain ⟨sl, sr⟩ := zero_weight ht
  obtain ⟨tl, tr⟩ := zero_weight hs
  refine ⟨_, ⟨_, sl, sr, rfl⟩, ⟨_, tl, tr, ?_⟩⟩
  rw [orientation_difference a b c d]
  apply Prod.ext <;> dsimp [segmentPoint] <;> field_simp [den] <;> unfold orientation <;> ring

private theorem opposite_of_interior_zero {x y t : ℝ} (hl : 0 < t) (hr : t < 1) (diff : x ≠ y)
    (zero : (1 - t) * x + t * y = 0) : x * y < 0 := by
  rcases lt_or_gt_of_ne diff with h | h
  · have l := mul_pos hl (sub_pos.mpr h)
    have r := mul_pos (sub_pos.mpr hr) (sub_pos.mpr h)
    exact mul_neg_of_neg_of_pos (by nlinarith only [l, zero]) (by nlinarith only [r, zero])
  · have l := mul_pos hl (sub_pos.mpr h)
    have r := mul_pos (sub_pos.mpr hr) (sub_pos.mpr h)
    exact mul_neg_of_pos_of_neg (by nlinarith only [l, zero]) (by nlinarith only [r, zero])

/-- Overlapping parameter intervals contain an endpoint of one of the intervals. -/
private theorem interval_endpoint {u v s t : ℝ} (sl : 0 ≤ s) (sr : s ≤ 1) (tl : 0 ≤ t) (tr : t ≤ 1)
    (same : u + t * (v - u) = s) :
    (0 ≤ u ∧ u ≤ 1) ∨ (0 ≤ v ∧ v ≤ 1) ∨ ∃ w, 0 ≤ w ∧ w ≤ 1 ∧ u + w * (v - u) = 0 := by
  by_cases hu : 0 ≤ u ∧ u ≤ 1
  · exact Or.inl hu
  by_cases hv : 0 ≤ v ∧ v ≤ 1
  · exact Or.inr (Or.inl hv)
  have limits := scalar_bounds u v t tl tr
  rw [same] at limits
  have ne : v - u ≠ 0 := by
    rintro zero
    have eq : v = u := sub_eq_zero.mp zero
    have us : u = s := by simpa [eq] using same
    exact hu (us ▸ ⟨sl, sr⟩)
  have within : (0 - u) * (0 - v) ≤ 0 := by
    apply (in_bounds_iff _ _ _).mpr
    rcases limits with ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩
    · left
      exact ⟨le_of_not_ge fun h => hu ⟨h, h₁.trans sr⟩, sl.trans h₂⟩
    · right
      exact ⟨le_of_not_ge fun h => hv ⟨h, h₁.trans sr⟩, sl.trans h₂⟩
  obtain ⟨wl, wr⟩ := fraction_in_unit ne within
  exact Or.inr (Or.inr ⟨_, wl, wr, by rw [div_mul_cancel₀ _ ne]; ring⟩)

private theorem collinear_contact {a b c d : Point ℝ} (on : Intersect a b c d)
    (hc : orientation a b c = 0) (hd : orientation a b d = 0) :
    EndpointContact a b c ∨ EndpointContact a b d ∨ EndpointContact c d a ∨ EndpointContact c d b := by
  simp only [← onSegment_iff_endpointContact]
  by_cases hab : a = b
  · subst b
    obtain ⟨p, ⟨s, _, _, eq⟩, hp⟩ := on
    have ap : a = p := by simpa [segmentPoint] using eq
    exact Or.inr (Or.inr (Or.inl (ap ▸ hp)))
  obtain ⟨u, rfl⟩ := has_parameter hab hc
  obtain ⟨v, rfl⟩ := has_parameter hab hd
  obtain ⟨p, ⟨s, sl, sr, rfl⟩, ⟨t, tl, tr, same⟩⟩ := on
  rw [nested_param] at same
  rcases interval_endpoint sl sr tl tr (segmentPoint_injective hab same) with ⟨ul, ur⟩ | ⟨vl, vr⟩ | ⟨w, wl, wr, zero⟩
  · exact Or.inl ⟨u, ul, ur, rfl⟩
  · exact Or.inr (Or.inl ⟨v, vl, vr, rfl⟩)
  · exact Or.inr (Or.inr (Or.inl ⟨w, wl, wr, by rw [nested_param, zero, segmentPoint_zero]⟩))

/-- The closed determinant-and-box predicate is exact, including overlap and point segments. -/
theorem intersect_iff_closedContact (a b c d : Point ℝ) : Intersect a b c d ↔ ClosedContact a b c d := by
  constructor
  · intro on
    obtain ⟨p, left, right⟩ := on
    obtain ⟨s, sl, sr, sp⟩ := left
    obtain ⟨t, tl, tr, tp⟩ := right
    by_cases s0 : s = 0
    · have eq : a = p := by simpa [s0] using sp
      exact Or.inr (Or.inr (Or.inr (Or.inl ((onSegment_iff_endpointContact c d a).mp
        ⟨t, tl, tr, tp.trans eq.symm⟩))))
    by_cases s1 : s = 1
    · have eq : b = p := by simpa [s1] using sp
      exact Or.inr (Or.inr (Or.inr (Or.inr ((onSegment_iff_endpointContact c d b).mp
        ⟨t, tl, tr, tp.trans eq.symm⟩))))
    by_cases t0 : t = 0
    · have eq : c = p := by simpa [t0] using tp
      exact Or.inr (Or.inl ((onSegment_iff_endpointContact a b c).mp ⟨s, sl, sr, sp.trans eq.symm⟩))
    by_cases t1 : t = 1
    · have eq : d = p := by simpa [t1] using tp
      exact Or.inr (Or.inr (Or.inl ((onSegment_iff_endpointContact a b d).mp ⟨s, sl, sr, sp.trans eq.symm⟩)))
    have zero₁ : (1 - t) * orientation a b c + t * orientation a b d = 0 := by
      rw [← orientation_segmentPoint, tp]
      exact orientation_onSegment ⟨s, sl, sr, sp⟩
    have zero₂ : (1 - s) * orientation c d a + s * orientation c d b = 0 := by
      rw [← orientation_segmentPoint, sp]
      exact orientation_onSegment ⟨t, tl, tr, tp⟩
    by_cases common : orientation a b c = orientation a b d
    · rw [common] at zero₁
      have zd : orientation a b d = 0 := by linarith only [zero₁]
      exact Or.inr (collinear_contact ⟨p, ⟨s, sl, sr, sp⟩, ⟨t, tl, tr, tp⟩⟩ (common.trans zd) zd)
    · have other : orientation c d a ≠ orientation c d b := by
        intro eq
        have h := orientation_difference a b c d
        rw [eq, sub_self] at h
        exact common (by linarith only [h])
      exact Or.inl ⟨opposite_of_interior_zero (lt_of_le_of_ne tl (Ne.symm t0)) (lt_of_le_of_ne tr t1) common zero₁,
        opposite_of_interior_zero (lt_of_le_of_ne sl (Ne.symm s0)) (lt_of_le_of_ne sr s1) other zero₂⟩
  · rintro (cross | cOn | dOn | aOn | bOn)
    · exact intersect_of_properCross cross
    · exact ⟨c, (onSegment_iff_endpointContact a b c).mpr cOn, on_left c d⟩
    · exact ⟨d, (onSegment_iff_endpointContact a b d).mpr dOn, on_right c d⟩
    · exact ⟨a, on_left a b, (onSegment_iff_endpointContact c d a).mpr aOn⟩
    · exact ⟨b, on_right a b, (onSegment_iff_endpointContact c d b).mpr bOn⟩

/-- The executable rational contact decision tests intersection of the corresponding real segments. -/
theorem intersect_rational_iff_closedContact (a b c d : Point ℚ) :
    Intersect (a.1, a.2) (b.1, b.2) (c.1, c.2) (d.1, d.2) ↔ ClosedContact a b c d := by
  rw [intersect_iff_closedContact]
  dsimp only [ClosedContact, ProperCross, EndpointContact, InCoordinateBox, orientation]
  norm_cast

def outwardDot [Ring F] (s u v : Point F) : F :=
  (u.1 - s.1) * (v.1 - s.1) + (u.2 - s.2) * (v.2 - s.2)

theorem meetOnly_of_outwardDot_neg {s u v : Point ℝ} (dot : outwardDot s u v < 0) :
    MeetOnlyAt s u v := by
  by_cases x : (u.1 - s.1) * (v.1 - s.1) < 0
  · exact meetOnly_of_x_straddle x
  · apply meetOnly_of_y_straddle
    unfold outwardDot at dot
    linarith only [le_of_not_gt x, dot]

/-- Noncollapsed incident edges meet just at their common endpoint precisely
when their outward vectors are noncollinear or have negative dot product. -/
theorem meetOnly_iff_orientation_ne_or_outwardDot_neg {s u v : Point ℝ} (hu : s ≠ u) (hv : s ≠ v) :
    MeetOnlyAt s u v ↔ orientation s u v ≠ 0 ∨ outwardDot s u v < 0 := by
  constructor
  · intro only
    by_cases line : orientation s u v = 0
    · right
      obtain ⟨t, rfl⟩ := has_parameter hu line
      have normPos : 0 < (u.1 - s.1) ^ 2 + (u.2 - s.2) ^ 2 := by
        rcases diff_axis hu with hx | hy
        · exact add_pos_of_pos_of_nonneg (sq_pos_of_ne_zero hx) (sq_nonneg _)
        · exact add_pos_of_nonneg_of_pos (sq_nonneg _) (sq_pos_of_ne_zero hy)
      have neg : t < 0 := by
        by_contra! nonneg
        by_cases within : t ≤ 1
        · exact hv ((only _ ⟨t, nonneg, within, rfl⟩ (on_right _ _)).symm)
        · have pos : 0 < t := by linarith
          have back : segmentPoint s (segmentPoint s u t) (1 / t) = u := by
            apply Prod.ext <;> dsimp [segmentPoint] <;> field_simp [pos.ne'] <;> ring
          exact hu ((only u (on_right s u) ⟨1 / t, by positivity, (div_le_one₀ pos).mpr (le_of_not_ge within),
            back⟩).symm)
      calc
        outwardDot s u (segmentPoint s u t) = t * ((u.1 - s.1) ^ 2 + (u.2 - s.2) ^ 2) := by
          dsimp [outwardDot, segmentPoint]
          ring
        _ < 0 := mul_neg_of_neg_of_pos neg normPos
    · exact Or.inl line
  · rintro (angle | dot)
    · exact meetOnly_of_orientation_ne angle
    · exact meetOnly_of_outwardDot_neg dot

/-- The same determinant and dot product test decides incidence for noncollapsed rational edges. -/
theorem meetOnly_rational_iff (s u v : Point ℚ) (hu : s ≠ u) (hv : s ≠ v) :
    MeetOnlyAt (s.1, s.2) (u.1, u.2) (v.1, v.2) ↔ orientation s u v ≠ 0 ∨ outwardDot s u v < 0 := by
  have cast_ne (a b : Point ℚ) (different : a ≠ b) : ((a.1 : ℝ), (a.2 : ℝ)) ≠ ((b.1 : ℝ), (b.2 : ℝ)) := by
    intro eq
    apply different
    have hx : (a.1 : ℝ) = (b.1 : ℝ) := congrArg Prod.fst eq
    have hy : (a.2 : ℝ) = (b.2 : ℝ) := congrArg Prod.snd eq
    exact Prod.ext (by exact_mod_cast hx) (by exact_mod_cast hy)
  rw [meetOnly_iff_orientation_ne_or_outwardDot_neg (cast_ne s u hu) (cast_ne s v hv)]
  dsimp only [orientation, outwardDot]
  norm_cast

namespace SegmentControls

/-- All four orientations vanish on both fixtures. Their coordinate bounds distinguish them. -/
theorem collinear_overlap_and_separation :
    ¬ProperCross ((0, 0) : Point ℚ) (2, 0) (1, 0) (3, 0) ∧
    ClosedContact ((0, 0) : Point ℚ) (2, 0) (1, 0) (3, 0) ∧
    ¬ClosedContact ((0, 0) : Point ℚ) (2, 0) (3, 0) (4, 0) := by decide +kernel

theorem straight_and_retraced :
    MeetOnlyAt (0, 0) (2, 0) (-1, 0) ∧ ¬MeetOnlyAt (0, 0) (2, 0) (1, 0) := by
  constructor
  · apply meetOnly_of_x_straddle
    norm_num
  · intro only
    have h := only (1, 0) ⟨1/2, by norm_num, by norm_num, by norm_num [segmentPoint]⟩ (on_right _ _)
    norm_num at h

end SegmentControls

end Max.MovingPlanar

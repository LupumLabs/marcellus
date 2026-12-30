import Max.Hypotheses.PolyMax.Scratch.Maxima.Duality.Inversion

/-! # The radial polynomial test for S1

For fixed direction θ of radius 1/|d| the first jet contributes a polynomial of
degree at most two in the distance ratio t and the second contributes t³ times
another such polynomial. Both have angular degree at most two. This formula holds
for every paired functional, before imposing any sign or annihilation constraint.
-/

namespace Max.Hypotheses.PolyMax.Scratch.Maxima.Duality.Pencil

open Jet Cone Limits Exclusion Inversion Module
set_option autoImplicit false
noncomputable section

variable {x y p a b d z θ : V} {t : ℝ} {L : Dual ℝ Two}

/-- A common expression for the two quadratic contributions. -/
def piece (s : ℝ) (v : V) : One := (s • v, outer v)

/-- The angular polynomial in the physical ratio t. -/
def radial (d : V) (L : Dual ℝ Two) (t : ℝ) (θ : V) : ℝ :=
  L (piece t (t • invert d - reflect d θ), t ^ 3 • piece 1 (t • θ - invert d))

/-- Physical distance ratio as a function of the inverted point. -/
def scale (d z : V) : ℝ := radius d * radius z

/-- A fixed inverted point, with direction normalized to radius 1/|d|. -/
def value (d : V) (L : Dual ℝ Two) (z : V) : ℝ :=
  radial d L (scale d z) ((scale d z)⁻¹ • z)

/-- Global angular sign constraint on the full cylinder, including the point
corresponding to a source at infinity. -/
def Positive (d : V) (L : Dual ℝ Two) : Prop :=
  ∀ t : ℝ, 0 < t → ∀ θ : V, radius d * radius θ = 1 → 0 ≤ radial d L t θ

theorem scale_pos (hd : d ≠ 0) (hz : z ≠ 0) : 0 < scale d z :=
  mul_pos (radius_pos hd) (radius_pos hz)

theorem value_ray (d : V) (L : Dual ℝ Two) (ht : 0 < t) (hθ : radius d * radius θ = 1) :
    value d L (t • θ) = radial d L t θ := by
  have h : scale d (t • θ) = t := by
    rw [scale, radius_smul ht.le, mul_left_comm, hθ, mul_one]
  rw [value, h, inv_smul_smul₀ ht.ne']

theorem value_anchor (hd : d ≠ 0) (L : Dual ℝ Two) : value d L (invert d) = 0 := by
  have h : scale d (invert d) = 1 := by
    rw [scale, radius_invert, mul_inv_cancel₀ (radius_pos hd).ne']
  rw [value, h, inv_one, one_smul, radial, reflect_anchor]
  simp only [piece, one_smul, sub_self, one_pow, outer, Prod.fst_zero, Prod.snd_zero,
    zero_pow (by decide : 2 ≠ 0), mul_zero]
  exact map_zero L

theorem positive_iff (hd : d ≠ 0) :
    Positive d L ↔ ∀ z ≠ (0 : V), 0 ≤ value d L z := by
  constructor
  · intro h v hv
    have ht := scale_pos hd hv
    apply h _ ht
    rw [radius_smul (inv_pos.mpr ht).le, mul_left_comm]
    exact inv_mul_cancel₀ ht.ne'
  intro h s hs u hu
  have e : s • u ≠ 0 := by
    apply smul_ne_zero hs.ne'
    intro e
    simp [e, radius] at hu
  rw [← value_ray d L hs hu]
  exact h _ e

private theorem scale_atom (hv : z ≠ 0) :
    radius z • atom z = piece 1 (invert z) := by
  have h := radius_pos hv
  rw [atom, piece, invert, outer_smul, Prod.smul_mk, one_smul, smul_smul, smul_smul]
  congr 2 <;> field_simp

private theorem piece_scale (s : ℝ) (v : V) : s ^ 2 • piece 1 v = piece s (s • v) := by
  rw [piece, piece, one_smul, outer_smul, smul_smul, Prod.smul_mk, sq]

private theorem first_displacement (xy : x ≠ y) (px : p ≠ x) (py : p ≠ y) :
    ratio x y p • invert (p - x) =
      ratio x y p • anchor x y -
        reflect (y - x) ((ratio x y p)⁻¹ • chart x y p) := by
  have ht := ratio_pos px py
  rw [reflect_smul, reflect_chart xy px py, smul_smul, sq, inv_mul_cancel_left₀ ht.ne',
    smul_sub, sub_sub_cancel]

/-- Exact rescaling identity for any paired linear form. -/
theorem evaluated (xy : x ≠ y) (px : p ≠ x) (py : p ≠ y) (L : Dual ℝ Two) :
    value (y - x) L (chart x y p) =
      ratio x y p ^ 2 * radius (p - x) * L (source x y p) := by
  have ht := ratio_pos px py
  have hs := radius_pos (sub_ne_zero.mpr py)
  have h : scale (y - x) (chart x y p) = ratio x y p := (ratio_eq xy py).symm
  have e : ratio x y p ^ 2 * radius (p - x) = ratio x y p ^ 3 * radius (p - y) := by
    unfold ratio
    field_simp
  rw [value, h, radial, smul_inv_smul₀ ht.ne', ← smul_eq_mul, ← map_smul,
    source]
  congr 1
  apply Prod.ext
  · rw [Prod.smul_fst, ← smul_smul, scale_atom (sub_ne_zero.mpr px), piece_scale,
      first_displacement xy px py]
    rfl
  rw [Prod.smul_snd, e, ← smul_smul, scale_atom (sub_ne_zero.mpr py)]
  change _ • piece 1 (anchor x y + invert (p - y) - anchor x y) = _
  rw [add_sub_cancel_left]

private theorem recover_ne_second (h : z ≠ anchor x y) : recover x y z ≠ y := by
  intro he
  apply h
  rw [← chart_recover x y z, he, chart_second]

private theorem recover_ne_first (y : V) (hz : z ≠ 0) : recover x y z ≠ x := by
  intro he
  apply hz
  rw [← chart_recover x y z, he, chart_first]

/-- Equivalence of the angular polynomial and physical sign constraints. -/
theorem nonnegative_iff (xy : x ≠ y) :
    Nonnegative x y L ↔ Positive (y - x) L := by
  have hd := sub_ne_zero.mpr xy.symm
  rw [positive_iff hd]
  constructor
  · intro h u hu
    by_cases he : u = anchor x y
    · rw [he, anchor, value_anchor hd]
    have px : recover x y u ≠ x := recover_ne_first y hu
    have py := recover_ne_second he
    have e := evaluated xy px py L
    rw [chart_recover] at e
    rw [e]
    exact mul_nonneg (mul_nonneg (sq_nonneg _) (radius_pos (sub_ne_zero.mpr px)).le) (h _ px py)
  intro h s sx sy
  have hs := h _ (chart_ne_zero sx y)
  rw [evaluated xy sx sy] at hs
  exact nonneg_of_mul_nonneg_right hs
    (mul_pos (pow_pos (ratio_pos sx sy) _) (radius_pos (sub_ne_zero.mpr sx)))

theorem zero_iff (xy : x ≠ y) (px : p ≠ x) (py : p ≠ y) :
    value (y - x) L (chart x y p) = 0 ↔ L (source x y p) = 0 := by
  have c := mul_pos (pow_pos (ratio_pos px py) 2) (radius_pos (sub_ne_zero.mpr px))
  rw [evaluated xy px py, mul_eq_zero, or_iff_right c.ne']

/-- Two zero contacts in the inverted coordinates plus global radial positivity. -/
def Fits (d a b : V) (L : Dual ℝ Two) : Prop :=
  L ≠ 0 ∧ Positive d L ∧ value d L a = 0 ∧ value d L b = 0

/-- Neither contact is an added assumption. Continuity of the original test gives
the two equalities in the forward direction. -/
theorem certificate_iff (opp : Opposite a b x y) :
    Certificate x y a b L ↔ Fits (y - x) (chart x y a) (chart x y b) L := by
  obtain ⟨xy, ax, ay, bx, by'⟩ := distinct opp
  rw [Fits, ← nonnegative_iff xy, zero_iff xy ax ay, zero_iff xy bx by']
  constructor
  · intro c
    exact ⟨c.ne, extend c, marked_zero c ax ay bx by'⟩
  rintro ⟨ne, h, ha, hb⟩
  exact ⟨ne, ha.le, hb.le, fun p px py _ _ => h p px py⟩

/-- Open radial problem. Through the three distinct points on any circle enclosing
zero, with the anchor invert d distinguished, find a nonzero positive radial test
which vanishes at the other two points. The anchor is an automatic zero. -/
def CircleTest : Prop :=
  ∀ d a b : V, d ≠ 0 → a ≠ b → a ≠ invert d → b ≠ invert d →
    Encloses (invert d) a b → ∃ L, Fits d a b L

/-- Exact reduction of the full source separation conjecture to the radial problem.
No assumption on the rank, contact radii or relative angles is required. -/
theorem separates_iff : Separates ↔ CircleTest := by
  constructor
  · intro sep v u w hv uw hu hw h
    have a : anchor 0 v = invert v := by rw [anchor, sub_zero]
    have pu : recover 0 v u ≠ v := recover_ne_second (a ▸ hu)
    have pw : recover 0 v w ≠ v := recover_ne_second (a ▸ hw)
    have ne : recover 0 v u ≠ recover 0 v w := by
      intro he
      apply uw
      rw [← chart_recover 0 v u, ← chart_recover 0 v w, he]
    have opp : Opposite (recover 0 v u) (recover 0 v w) 0 v :=
      (opposite_iff hv.symm pu pw).mpr (by rwa [chart_recover, chart_recover, a])
    obtain ⟨K, hK⟩ := sep _ _ _ _ ne opp
    have cert := (certificate_iff opp).mp hK
    rw [sub_zero, chart_recover, chart_recover] at cert
    exact ⟨K, cert⟩
  intro test u w X Y uw opp
  obtain ⟨xy, _, ay, _, by'⟩ := distinct opp
  obtain ⟨K, hK⟩ := test _ _ _ (sub_ne_zero.mpr xy.symm)
    ((chart_injective X Y).ne uw) (chart_ne_anchor ay X) (chart_ne_anchor by' X)
    (encloses opp)
  exact ⟨K, (certificate_iff opp).mpr hK⟩

end
end Max.Hypotheses.PolyMax.Scratch.Maxima.Duality.Pencil

import Max.Hypotheses.PolyMax.Scratch.Maxima.Duality.Exclusion

/-! # Inversion with the second observation as centre

Write d = y−x, e = d/|d|². Invert the source p about y and translate it by e.
The point x goes to zero and infinity to e. The radii in these coordinates are the
physical distance ratios divided by |d|. The line of the two marked sites becomes
a circle through e, with the origin in its interior for opposite observations.
-/

namespace Max.Hypotheses.PolyMax.Scratch.Maxima.Duality.Inversion

open Jet Exclusion
set_option autoImplicit false
noncomputable section

variable {x y p a b z : V}

/-- Unit inversion in the Euclidean plane. We use the formula only away from its pole. -/
def invert (v : V) : V := (1 / radius v ^ 2) • v

/-- The image of infinity in the translated inversion. -/
def anchor (x y : V) : V := invert (y - x)

/-- Inversion centred at y, translated to send x to zero. -/
def chart (x y p : V) : V := anchor x y + invert (p - y)

/-- Recover the source position from the inverted point. -/
def recover (x y z : V) : V := y + invert (z - anchor x y)

/-- Physical distance ratio. -/
def ratio (x y p : V) : ℝ := radius (p - x) / radius (p - y)

/-- Reflection in the span of d for d nonzero. -/
def reflect (d z : V) : V := (2 * dot d z) • invert d - z

private theorem dot_self (v : V) : dot v v = radius v ^ 2 := by
  rw [radius_sq]
  unfold dot
  ring

private theorem dot_smul (v u : V) (t : ℝ) : dot v (t • u) = t * dot v u := by
  simp [dot]
  ring

private theorem dot_add (v u w : V) : dot v (u + w) = dot v u + dot v w := by
  simp [dot]
  ring

private theorem sq_add (v w : V) :
    radius (v + w) ^ 2 = radius v ^ 2 + 2 * dot v w + radius w ^ 2 := by
  simp only [radius_sq, dot, Prod.fst_add, Prod.snd_add]
  ring

theorem radius_invert (v : V) : radius (invert v) = (radius v)⁻¹ := by
  rw [invert, radius_smul (by positivity)]
  by_cases h : radius v = 0
  · simp [h]
  field_simp

theorem invert_invert (v : V) : invert (invert v) = v := by
  by_cases hv : v = 0
  · simp [hv, invert]
  have h := radius_pos hv
  rw [invert, radius_invert, invert, smul_smul]
  convert! one_smul ℝ v using 2
  field_simp

theorem invert_ne (hz : z ≠ 0) : invert z ≠ 0 := by
  intro h
  apply hz
  rw [← invert_invert z, h]
  simp [invert]

theorem recover_chart (x y p : V) : recover x y (chart x y p) = p := by
  simp [recover, chart, invert_invert, add_sub_cancel_left, add_sub_cancel]

theorem chart_recover (x y z : V) : chart x y (recover x y z) = z := by
  simp [recover, chart, invert_invert, add_sub_cancel_left, add_sub_cancel]

theorem chart_injective (x y : V) : Function.Injective (chart x y) :=
  Function.LeftInverse.injective (recover_chart x y)

theorem chart_first (x y : V) : chart x y x = 0 := by
  have e : radius (x - y) = radius (y - x) := by
    simp only [radius, Prod.fst_sub, Prod.snd_sub]
    congr 1
    ring
  simp only [chart, anchor, invert, e, ← smul_add, sub_add_sub_cancel, sub_self, smul_zero]

theorem chart_second (x y : V) : chart x y y = anchor x y := by
  simp [chart, invert]

theorem chart_ne_zero (px : p ≠ x) (y : V) : chart x y p ≠ 0 :=
  fun h => px (chart_injective x y (h.trans (chart_first x y).symm))

theorem chart_ne_anchor (py : p ≠ y) (x : V) : chart x y p ≠ anchor x y :=
  fun h => py (chart_injective x y (h.trans (chart_second x y).symm))

theorem ratio_pos (px : p ≠ x) (py : p ≠ y) : 0 < ratio x y p :=
  div_pos (radius_pos (sub_ne_zero.mpr px)) (radius_pos (sub_ne_zero.mpr py))

private theorem add_inv (u v : V) (hu : u ≠ 0) (hv : v ≠ 0) :
    radius (invert u + invert v) ^ 2 * radius u ^ 2 * radius v ^ 2 =
      radius (u + v) ^ 2 := by
  have h := radius_pos hu
  have k := radius_pos hv
  have dot_eq : dot (invert u) (invert v) =
      (1 / radius u ^ 2) * (1 / radius v ^ 2) * dot u v := by
    simp [invert, dot]
    ring
  rw [sq_add, radius_invert, radius_invert, dot_eq, sq_add]
  field_simp
  ring

/-- Radius in the inverted plane records the full physical distance ratio. -/
theorem ratio_eq (xy : x ≠ y) (py : p ≠ y) :
    ratio x y p = radius (y - x) * radius (chart x y p) := by
  have h := add_inv _ _ (sub_ne_zero.mpr xy.symm) (sub_ne_zero.mpr py)
  rw [add_comm (y - x), sub_add_sub_cancel] at h
  have k := radius_pos (sub_ne_zero.mpr py)
  have h₁ : 0 ≤ radius (y - x) * radius (chart x y p) := by unfold radius; positivity
  have h₂ : 0 ≤ ratio x y p := by unfold ratio radius; positivity
  apply (sq_eq_sq₀ h₂ h₁).mp
  rw [ratio, div_pow, div_eq_iff (pow_ne_zero 2 k.ne'), mul_pow]
  exact h.symm.trans (by rw [chart, anchor, mul_comm (radius (y - x) ^ 2)])

private theorem reflect_add (u v : V) (hu : u ≠ 0) (hv : v ≠ 0) (h : u + v ≠ 0) :
    reflect u (invert u + invert v) =
      (radius (u + v) / radius v) ^ 2 • (invert u - invert (u + v)) := by
  have h₁ := radius_pos hu
  have h₂ := radius_pos hv
  have h₃ := radius_pos h
  have hi : (radius (u + v) / radius v) ^ 2 • invert (u + v) =
      (1 / radius v ^ 2) • (u + v) := by
    rw [invert, smul_smul]
    congr 1
    field_simp
  rw [reflect, dot_add, smul_sub, hi, div_pow, sq_add]
  unfold invert
  rw [dot_smul, dot_smul, dot_self]
  ext <;> simp only [Prod.fst_sub, Prod.snd_sub, Prod.fst_add, Prod.snd_add,
    Prod.smul_fst, Prod.smul_snd, smul_eq_mul] <;> field_simp <;> ring

/-- The two inversions at the observations are related by a single reflection
and reciprocal squared radial scaling. -/
theorem reflect_chart (xy : x ≠ y) (px : p ≠ x) (py : p ≠ y) :
    reflect (y - x) (chart x y p) =
      ratio x y p ^ 2 • (anchor x y - invert (p - x)) := by
  have e : y - x + (p - y) = p - x := by abel
  have h := reflect_add _ _ (sub_ne_zero.mpr xy.symm) (sub_ne_zero.mpr py)
    (e ▸ sub_ne_zero.mpr px)
  rwa [e] at h

theorem reflect_smul (d z : V) (t : ℝ) : reflect d (t • z) = t • reflect d z := by
  rw [reflect, reflect, dot_smul, smul_sub, smul_smul, mul_left_comm]

/-- Signed circle power through e. The centre is e − m/2. -/
def power (e m z : V) : ℝ := radius (z - e) ^ 2 + dot m (z - e)

/-- A circle through the anchor and the two marked images, enclosing the origin. -/
def Encloses (e a b : V) : Prop :=
  ∃ m : V, power e m a = 0 ∧ power e m b = 0 ∧ power e m 0 < 0

theorem power_anchor (e m : V) : power e m e = 0 := by simp [power, radius, dot]

/-- Formula in original source coordinates. -/
theorem power_chart (x : V) (n a : V) (hy : dot n (y - a) ≠ 0) (py : p ≠ y) :
    power (anchor x y) ((1 / dot n (y - a)) • n) (chart x y p) =
      dot n (p - a) / (dot n (y - a) * radius (p - y) ^ 2) := by
  have h := radius_pos (sub_ne_zero.mpr py)
  have e : dot n (p - a) = dot n (y - a) + dot n (p - y) := by
    rw [← dot_add, show y - a + (p - y) = p - a by abel]
  have f (u : V) (t : ℝ) : dot (t • n) u = t * dot n u := by simp [dot]; ring
  rw [power, chart, add_sub_cancel_left, radius_invert, f, invert, dot_smul, e]
  field_simp

/-- Strict separation of the observations by a line becomes a circle condition. -/
theorem encloses (opp : Opposite a b x y) :
    Encloses (anchor x y) (chart x y a) (chart x y b) := by
  obtain ⟨xy, _, ay, _, by'⟩ := distinct opp
  obtain ⟨n, h, ha, hb⟩ := opp
  refine ⟨(1 / dot n (y - a)) • n, ?_, ?_, ?_⟩
  · rw [power_chart x n a hb.ne ay]
    simp [dot]
  · rw [power_chart x n a hb.ne by', h, zero_div]
  rw [← chart_first x y, power_chart x n a hb.ne xy]
  exact div_neg_of_pos_of_neg ha (mul_neg_of_neg_of_pos hb
    (pow_pos (radius_pos (sub_ne_zero.mpr xy)) 2))

private theorem power_image (x : V) (m : V) (py : p ≠ y) :
    power (anchor x y) m (chart x y p) * radius (p - y) ^ 2 = 1 + dot m (p - y) := by
  have h := radius_pos (sub_ne_zero.mpr py)
  rw [power, chart, add_sub_cancel_left, radius_invert, invert, dot_smul]
  field_simp

/-- The circle condition characterizes separation for admissible marked points. -/
theorem opposite_iff (xy : x ≠ y) (ay : a ≠ y) (by' : b ≠ y) :
    Opposite a b x y ↔ Encloses (anchor x y) (chart x y a) (chart x y b) := by
  refine ⟨encloses, ?_⟩
  rintro ⟨m, ma, mb, h⟩
  have ha := power_image x m ay
  have hb := power_image x m by'
  rw [ma, zero_mul] at ha
  rw [mb, zero_mul] at hb
  have hx := power_image x m xy
  rw [chart_first] at hx
  have hn := mul_neg_of_neg_of_pos h (pow_pos (radius_pos (sub_ne_zero.mpr xy)) 2)
  rw [hx] at hn
  refine ⟨-m, ?_, ?_, ?_⟩ <;>
    simp only [dot, Prod.fst_sub, Prod.snd_sub, Prod.fst_neg, Prod.snd_neg] at * <;>
    linarith only [ha, hb, hn]

theorem reflect_anchor (d : V) : reflect d (invert d) = invert d := by
  by_cases hd : d = 0
  · simp [hd, reflect, invert]
  have h := radius_pos hd
  have e : dot d (invert d) = 1 := by
    rw [invert, dot_smul, dot_self]
    field_simp
  rw [reflect, e, mul_one, two_smul, add_sub_cancel_right]

end
end Max.Hypotheses.PolyMax.Scratch.Maxima.Duality.Inversion

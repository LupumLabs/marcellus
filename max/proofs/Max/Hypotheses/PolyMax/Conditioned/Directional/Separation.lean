import Max.Hypotheses.PolyMax.Conditioned.Directional.Laurent
import Max.Hypotheses.PolyMax.Conditioned.Directional.Maximum

/-! # Separating the inside and outside sources

Boundary estimates for the *sum* on two spheres suffice. The inner
field gains a radial factor on the outer sphere. The maximum principle
therefore bounds both harmonic pieces with absolute constants.
-/

namespace Max.Hypotheses.PolyMax.Conditioned.Directional.Laurent

set_option autoImplicit false
noncomputable section

variable {P : Laurent} {b : Space →L[ℝ] ℝ} {R S B β : ℝ} {v : Space}

/-- The ordinary and Kelvin radii are in reciprocal units. -/
structure Valid (P : Laurent) (R S : ℝ) : Prop where
  outer_pos : 0 < R
  inner_pos : 0 < S
  wide : 4 ≤ R*S
  outside : ∀ b : Space →L[ℝ] ℝ, ∀ z, ‖z‖ ≤ R → Harm (b ∘ P.outer) z
  inside : ∀ b : Space →L[ℝ] ℝ, ∀ z, ‖z‖ ≤ S → Harm (b ∘ P.inner) z

private theorem separate (h : P.Valid R S)
    (big : ∀ z, ‖z‖ = R → |b (P.value z)| ≤ B)
    (little : ∀ z, ‖z‖ = 1/S → |b (P.value z)| ≤ B) :
    (∀ z, ‖z‖ ≤ R → |b (P.outer z)| ≤ 2*B) ∧
    (∀ z, ‖z‖ ≤ S → |b (P.inner z)| ≤ 4*B/S) := by
  have hr := h.outer_pos
  have hs := h.inner_pos
  obtain ⟨x,hx,lo⟩ := Harm.maximum (x := 0) hr (fun z hz => h.outside b z
    (by simpa using hz))
  obtain ⟨y,hy,li⟩ := Harm.maximum (x := 0) hs (fun z hz => h.inside b z
    (by simpa using hz))
  simp only [dist_zero_left, Function.comp_apply] at hx hy lo li
  have hb := (abs_nonneg _).trans (big x hx)
  have vx : 1/R ≤ S := (div_le_iff₀ hr).mpr (by linarith [h.wide])
  have vy : 1/S ≤ R := (div_le_iff₀ hs).mpr (by linarith [h.wide])
  have a : |b (P.outer x)| ≤ B + |b (P.inner y)| / R := by
    have eq : b (P.outer x) = b (P.value x) - R⁻¹ * b (P.inner (flip x)) := by
      rw [value, map_add, map_smul, smul_eq_mul, hx, add_sub_cancel_right]
    rw [eq]
    refine (abs_sub ..).trans (add_le_add (big x hx) ?_)
    rw [abs_mul, abs_of_pos (by positivity : 0 < R⁻¹), inv_mul_eq_div]
    exact div_le_div_of_nonneg_right (li _ (by rwa [norm_flip,hx])) hr.le
  have e : S * |b (P.inner y)| ≤ B + |b (P.outer x)| := by
    have eq : S * b (P.inner y) = b (P.value (flip y)) - b (P.outer (flip y)) := by
      rw [value, map_add, map_smul, smul_eq_mul, flip_flip, norm_flip,hy,one_div,
        inv_inv,add_sub_cancel_left]
    rw [← abs_of_pos hs, ← abs_mul, eq]
    exact (abs_sub ..).trans (add_le_add (little _ (by rw [norm_flip,hy]))
      (lo _ (by rwa [norm_flip,hy])))
  have c : |b (P.inner y)| / R * 4 ≤ S * |b (P.inner y)| := by
    rw [div_mul_eq_mul_div, div_le_iff₀ hr]
    linarith only [mul_le_mul_of_nonneg_right h.wide (abs_nonneg (b (P.inner y)))]
  exact ⟨fun z hz => (lo z hz).trans (by linarith),
    fun z hz => (li z hz).trans ((le_div_iff₀ hs).mpr (by linarith))⟩

/-- The same two Taylor polynomials apply to every choice of the two radii. -/
theorem error_le (h : P.Valid R S)
    (big : ∀ z, ‖z‖ = R → |b (P.value z)| ≤ B)
    (little : ∀ z, ‖z‖ = 1/S → |b (P.value z)| ≤ B)
    (hb : 0 ≤ B) (hv : v ≠ 0) (hβ : β ≤ 1)
    (ox : 2048 * ‖v‖ / R ≤ β) (ix : 2048 * ‖flip v‖ / S ≤ β)
    {d : ℕ} (hd : 0 < d) :
    |b (P.value v - (P.trunc d).value v)| ≤ β^d * (8*B) := by
  have hr := h.outer_pos
  have hs := h.inner_pos
  have hn : 0 < ‖v‖ := norm_pos_iff.mpr hv
  have sv : ‖v‖ ≤ R/2 := by linarith [(div_le_iff₀ hr).mp (ox.trans hβ)]
  have si : ‖flip v‖ ≤ S/2 := by linarith [(div_le_iff₀ hs).mp (ix.trans hβ)]
  obtain ⟨a,e⟩ := separate h big little
  have ox' := error (F := P.outer) (x := 0)
    (smooth_of_projections fun l => h.outside l 0 (by simpa using hr.le))
    b hr d hd (fun z hz => h.outside b z (by simpa using hz))
    (fun z hz => a z (by simpa using hz)) sv
  have ix' := error (F := P.inner) (x := 0)
    (smooth_of_projections fun l => h.inside l 0 (by simpa using hs.le))
    b hs d hd (fun z hz => h.inside b z (by simpa using hz))
    (fun z hz => e z (by simpa using hz)) si
  rw [zero_add] at ox' ix'
  have outer := ox'.trans (mul_le_mul_of_nonneg_right
    (pow_le_pow_left₀ (by positivity) ox d) (by positivity))
  have inner := ix'.trans (mul_le_mul_of_nonneg_right
    (pow_le_pow_left₀ (by positivity) ix d) (by positivity))
  have bp : 0 ≤ β := (by positivity : 0 ≤ 2048 * ‖v‖ / R).trans ox
  have low : ‖v‖⁻¹ ≤ S := by rw [norm_flip,one_div] at si; linarith
  change |b (P.outer v + ‖v‖⁻¹ • P.inner (flip v) -
    (approx P.outer 0 d v + ‖v‖⁻¹ • approx P.inner 0 d (flip v)))| ≤ _
  rw [add_sub_add_comm, ← smul_sub, map_add,map_smul,smul_eq_mul]
  refine (abs_add_le ..).trans ?_
  rw [abs_mul, abs_of_pos (by positivity : 0 < ‖v‖⁻¹)]
  refine (add_le_add outer (mul_le_mul low inner (abs_nonneg _) hs.le)).trans ?_
  rw [mul_left_comm S, mul_div_cancel₀ _ hs.ne']
  linarith only [mul_nonneg (pow_nonneg bp d) hb]

end
end Max.Hypotheses.PolyMax.Conditioned.Directional.Laurent

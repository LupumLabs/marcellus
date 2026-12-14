import Max.Hypotheses.Electrostatics.FourCapsProfile
import Max.Hypotheses.Electrostatics.ProfileProjection
import Mathlib.Analysis.Calculus.LagrangeMultipliers
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.InnerProductSpace.Dual

/-! # Constrained critical points of the three-source profile -/

namespace Max.Hypotheses.Electrostatics.ProfileCritical

open FourCaps

set_option autoImplicit false
noncomputable section

variable {b : Fin 3 → Point} {A : Fin 3 → ℝ} {x : Point}

private def coeff (b : Fin 3 → Point) (A : Fin 3 → ℝ) (x : Point) (i : Fin 3) :=
  3 * A i / (2 * Real.sqrt (1 - inner ℝ (b i) x) ^ 5)

def gradient (b : Fin 3 → Point) (A : Fin 3 → ℝ) (x : Point) : Point :=
  ∑ i, coeff b A x i • b i

private theorem positive (inside : ∀ i, ‖b i‖ < 1) (hx : ‖x‖ = 1) (i : Fin 3) :
    0 < 1 - inner ℝ (b i) x := by
  apply sub_pos.mpr
  exact (real_inner_le_norm _ _).trans_lt (by simpa [hx] using inside i)

theorem derivative (inside : ∀ i, ‖b i‖ < 1) (hx : ‖x‖ = 1) (A : Fin 3 → ℝ) :
    HasStrictFDerivAt (profile b A) (innerSL ℝ (gradient b A x)) x := by
  have term (i : Fin 3) :
      HasStrictFDerivAt (fun y => A i / Real.sqrt (1 - inner ℝ (b i) y) ^ 3)
        (coeff b A x i • innerSL ℝ (b i)) x := by
    have hp := positive inside hx i
    have hs := ((innerSL ℝ (b i)).hasStrictFDerivAt (x := x)).const_sub (1 : ℝ)
    have hn := hs.sqrt hp.ne'
    have h := (hasStrictDerivAt_const (Real.sqrt (1 - inner ℝ (b i) x)) (A i)).div
      (hasStrictDerivAt_pow 3 _) (pow_ne_zero 3 (Real.sqrt_pos.mpr hp).ne')
    convert! h.comp_hasStrictFDerivAt x hn using 1
    ext v
    simp [coeff]
    field_simp
  convert! HasStrictFDerivAt.sum (u := Finset.univ) (fun i _ => term i) using 1
  ext v
  simp [gradient]

theorem continuous (inside : ∀ i, ‖b i‖ < 1) (A : Fin 3 → ℝ) :
    ContinuousOn (profile b A) (Metric.sphere 0 1) :=
  fun _ hx => (derivative inside (by simpa using hx) A).continuousAt.continuousWithinAt

def Critical (b : Fin 3 → Point) (A : Fin 3 → ℝ) (x : Point) : Prop :=
  ∃ r : ℝ, gradient b A x = r • x

theorem of_extremum (inside : ∀ i, ‖b i‖ < 1) (hx : ‖x‖ = 1)
    (extremum : IsLocalExtrOn (profile b A) (Metric.sphere 0 1) x) : Critical b A x := by
  have sphere : Metric.sphere (0 : Point) 1 = {y | ‖y‖ ^ 2 = ‖x‖ ^ 2} := by
    ext y
    simp only [Metric.mem_sphere, dist_zero_right, Set.mem_setOf_eq, hx, sq_eq_sq₀ (norm_nonneg y) zero_le_one]
  rw [sphere] at extremum
  obtain ⟨a, c, ne, h⟩ := extremum.exists_multipliers_of_hasStrictFDerivAt_1d
    (hasStrictFDerivAt_norm_sq x) (derivative inside hx A)
  have eq : (2 * a) • x + c • gradient b A x = 0 := by
    apply ext_inner_right ℝ
    intro y
    have e := DFunLike.congr_fun h y
    simp [inner_add_left, real_inner_smul_left] at e ⊢
    linarith
  have hc : c ≠ 0 := by
    rintro rfl
    have nx : x ≠ 0 := norm_ne_zero_iff.mp (by rw [hx]; norm_num)
    simp [nx] at eq
    exact ne (by simp [eq])
  refine ⟨-(2*a)/c, ?_⟩
  apply (smul_right_injective _ hc)
  dsimp only
  rw [← mul_smul, mul_div_cancel₀ _ hc, neg_smul]
  exact eq_neg_of_add_eq_zero_right eq

private theorem system_of_critical (li : LinearIndependent ℝ b) (inside : ∀ i, ‖b i‖ < 1)
    (nz : ∀ i, A i ≠ 0) (hx : ‖x‖ = 1) (hc : Critical b A x) :
    ∃ v, System b A 1 v ∧ ∀ i, gap b 1 v i = ↑(1 - inner ℝ (b i) x) := by
  obtain ⟨r, hr⟩ := hc
  have ne : r ≠ 0 := by
    rintro rfl
    rw [zero_smul] at hr
    have h := Fintype.linearIndependent_iff.mp li (coeff b A x) hr 0
    have hp := (Real.sqrt_pos.mpr (positive inside hx 0)).ne'
    simp [coeff, hp, nz 0] at h
  let w (i : Fin 3) := r⁻¹ * coeff b A x i
  have split_x : ∑ i, w i • b i = x := by
    simp only [w, mul_smul, ← Finset.smul_sum]
    change r⁻¹ • gradient b A x = x
    rw [hr, inv_smul_smul₀ ne]
  let v (i : Fin 3) : ℂ := w i
  have gaps (i) : gap b 1 v i = ↑(1 - inner ℝ (b i) x) := by
    simp [v, gap, row_real, split_x]
  have common (i) : w i ^ 2 * (1 - inner ℝ (b i) x) ^ 5 =
      (r⁻¹ * 3 / 2) ^ 2 * A i ^ 2 := by
    have hp := positive inside hx i
    let u := Real.sqrt (1 - inner ℝ (b i) x)
    have hu : 0 < u := Real.sqrt_pos.mpr hp
    change (r⁻¹ * (3 * A i / (2 * u ^ 5))) ^ 2 * _ = _
    rw [← show u ^ 2 = 1 - inner ℝ (b i) x from Real.sq_sqrt hp.le]
    field_simp
  refine ⟨v, ⟨?_, ?_⟩, gaps⟩
  · simp only [v, row_real, ← Complex.ofReal_mul, ← Complex.ofReal_sum, energy]
    simp [split_x, hx]
  · intro i j
    rw [gaps, gaps]
    unfold v
    norm_cast
    rw [common, common]
    ring

theorem finite_critical (li : LinearIndependent ℝ b) (inside : ∀ i, ‖b i‖ < 1)
    (nz : ∀ i, A i ≠ 0) :
    {x | x ∈ Metric.sphere 0 1 ∧ Critical b A x}.Finite := by
  let f (x : Point) (i : Fin 3) : ℂ := ↑(1 - inner ℝ (b i) x)
  have inj : Function.Injective f := by
    intro x y e
    apply InnerProductSpace.ext_inner_left_basis (basisOfLinearIndependentOfCardEqFinrank li (by simp [Point]))
    rw [coe_basisOfLinearIndependentOfCardEqFinrank]
    intro i
    simpa [f] using congrFun e i
  apply ((Set.Finite.pi' (finite_gaps li inside nz)).preimage inj.injOn).subset
  rintro x ⟨hx, hc⟩ i
  obtain ⟨v, hv, he⟩ := system_of_critical li inside nz (by simpa using hx) hc
  exact ⟨v, hv, he i⟩

theorem finite_extrema (li : LinearIndependent ℝ b) (inside : ∀ i, ‖b i‖ < 1)
    (nz : ∀ i, A i ≠ 0) :
    {x | x ∈ Metric.sphere 0 1 ∧ IsLocalExtrOn (profile b A) (Metric.sphere 0 1) x}.Finite :=
  (finite_critical li inside nz).subset fun _ ⟨hx, he⟩ =>
    ⟨hx, of_extremum inside (by simpa using hx) he⟩

/-- A noncritical point has a tangent direction with nonzero differential. -/
theorem tangent (inside : ∀ i, ‖b i‖ < 1) (hx : ‖x‖ = 1) (reg : ¬ Critical b A x) :
    ∃ v, inner ℝ x v = 0 ∧ fderiv ℝ (profile b A) x v ≠ 0 := by
  let g := gradient b A x
  let r := inner ℝ x g
  let v := g - r • x
  have ortho : inner ℝ x v = 0 := by
    simp [v, inner_sub_right, real_inner_smul_right, hx, r]
  refine ⟨v, ortho, ?_⟩
  rw [(derivative inside hx A).hasFDerivAt.fderiv]
  intro h
  change inner ℝ g v = 0 at h
  have h0 : inner ℝ v v = 0 := by
    change inner ℝ (g - r • x) v = 0
    rw [inner_sub_left, h, real_inner_smul_left, ortho, mul_zero, sub_zero]
  exact reg ⟨r, sub_eq_zero.mp (inner_self_eq_zero.mp h0)⟩

end
end Max.Hypotheses.Electrostatics.ProfileCritical

import Max.Hypotheses.Electrostatics.CommonCapDisk
import Max.Hypotheses.Electrostatics.CommonCapTaylor
import Max.Hypotheses.Electrostatics.CommonCapKernel
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds

/-! # A log-free common-cap bound at physical half radius -/

namespace Max.Hypotheses.Electrostatics.SpherePolynomial.RepresentedKernel.PolarGap

set_option autoImplicit false
noncomputable section

open Polynomial Finset

open MeasureTheory JetControl
open scoped RealInnerProductSpace

variable {μ ν : ℝ[X] →ₗ[ℝ] ℝ} {D n m : ℕ} {h b : ℝ}

private theorem index_scale (size : 16 ≤ (n:ℝ)^2*h) (hh : 0 < h) (hn : 4 ≤ n)
    (hm : m = 2^68*n) : 512 ≤ h * (2:ℝ)^(2*(2*m)) := by
  have count : (n:ℝ) ≤ (2:ℝ)^n := by exact_mod_cast (Nat.lt_two_pow_self (n := n)).le
  calc
    _ ≤ h * (32*(n:ℝ)^2) := by linarith
    _ ≤ h * (32*((2:ℝ)^n)^2) := by gcongr
    _ ≤ _ := by
      apply mul_le_mul_of_nonneg_left _ hh.le
      rw [show (32:ℝ) = 2^5 by norm_num, ← pow_mul, ← pow_add]
      exact pow_le_pow_right₀ (by norm_num) (by omega)

private theorem count_degrees {l : ℕ}
    (hh : 0 < h) (hu : h ≤ 1) (scale : (n:ℝ) * Real.sqrt h ≤ 5)
    (hm : m = 2^68*n) (kernel : (l:ℝ)*Real.sqrt h ≤ 8)
    (budget : D < 2*m + 2*(10*(2*m)*l)) :
    (D:ℝ)*h < 2^79 := by
  have hs := Real.sqrt_pos.mpr hh
  have sq := Real.sq_sqrt hh.le
  have lin : (1+20*(l:ℝ))*Real.sqrt h ≤ 161 := by
    linarith [Real.sqrt_le_one.mpr hu]
  have d : (D:ℝ) < 2*(m:ℝ) + 2*(10*(2*(m:ℝ))*l) := by exact_mod_cast budget
  have meq : (m:ℝ) = 2^68*(n:ℝ) := by exact_mod_cast hm
  calc
    _ < (2*(m:ℝ) + 2*(10*(2*(m:ℝ))*l))*h := mul_lt_mul_of_pos_right d hh
    _ = 2^69 * ((n:ℝ)*Real.sqrt h) * ((1+20*(l:ℝ))*Real.sqrt h) := by
      rw [meq]
      linear_combination -2^69 * (n:ℝ) * (1+20*(l:ℝ)) * sq
    _ ≤ 2^69 * (5:ℝ) * 161 := by gcongr
    _ < _ := by norm_num

/-- Large localized energy precludes a degree budget covering both tests.
The same scale M controls the active outer sites and the global error. -/
private theorem small_cap (pair : Completed μ ν (1/2) (1-h) D)
    (hh : 0 < h) (tiny : h ≤ 1 / (2:ℝ)^64) :
    (D:ℝ)*h < 2^79 := by
  have hu : h ≤ 1 := by linarith
  let n := ⌈4 / Real.sqrt h⌉₊
  have hs := Real.sqrt_pos.mpr hh
  have low : 4 ≤ (n:ℝ)*Real.sqrt h := (div_le_iff₀ hs).mp (Nat.le_ceil _)
  have high : (n:ℝ)*Real.sqrt h ≤ 5 := by
    have le : (n:ℝ) < 4 / Real.sqrt h + 1 := Nat.ceil_lt_add_one (by positivity)
    have lt := mul_lt_mul_of_pos_right le hs
    rw [add_mul, div_mul_cancel₀ _ hs.ne'] at lt
    linarith [Real.sqrt_le_one.mpr hu]
  have hn : 4 ≤ n := by
    have le := low.trans (mul_le_of_le_one_right (Nat.cast_nonneg _) (Real.sqrt_le_one.mpr hu))
    exact_mod_cast le
  have size : 16 ≤ (n:ℝ)^2*h := by
    have sq := pow_le_pow_left₀ (by norm_num) low 2
    rwa [mul_pow, Real.sq_sqrt hh.le, show (4:ℝ)^2 = 16 by norm_num] at sq
  by_cases budget : 2*n ≤ D
  · let m := 2^68*n
    have hm : m = 2^68*n := rfl
    obtain ⟨large, coef⟩ := pair.half_coeff hh hu size hn budget hm
    have total (x : ℝ) (hx : x ∈ Set.Icc (-1:ℝ) 1) : |(density μ D).eval x| ≤ 128 := by
      rw [← norm_aeval_real]
      exact pair.half_disk (by linarith) x hx x (by simp)
    obtain ⟨H, degree, kernel, big⟩ := cap_kernel hh hu
    obtain ⟨p, i, M, deg, hi, mass, scale, outer, error⟩ :=
      localized_taylor hh tiny (by omega) total large coef kernel
    have energy := cap_energy hh hu (by omega) (index_scale size hh hn hm) deg hi mass scale big
    apply count_degrees hh hu high hm degree
    by_contra! fits
    let L := H^(10*(2*m))
    have dl : L.natDegree ≤ 10*(2*m)*H.natDegree := natDegree_pow_le
    have bound : (p*L).natDegree + L.natDegree ≤ D :=
      (Nat.add_le_add_right natDegree_mul_le L.natDegree).trans (by omega)
    have pos (x : ℝ) (hx : x ∈ Set.Icc (-1:ℝ) (1-h)) : 0 ≤ L.eval x := by
      unfold L
      rw [eval_pow]
      exact pow_nonneg (kernel x ⟨hx.1, by linarith [hx.2]⟩).1 _
    have upper := pair.energy bound pos outer
    let s := M / (2:ℝ)^(25*(2*m))
    have err : mean ((p*L - L*density μ D)^2) ≤ mean (C (s^2)) := by
      apply mean_mono
      intro x hx
      rw [eval_pow, eval_C, ← sq_abs]
      exact pow_le_pow_left₀ (abs_nonneg _) (error x hx) 2
    have const : mean (C (s^2)) = s^2 := by simp [mean_apply]; ring
    change 2*s^2 < mean ((p*L)^2) at energy
    linarith only [energy, upper, err, const]
  · have d : (D:ℝ) < 2*(n:ℝ) := by exact_mod_cast lt_of_not_ge budget
    have le : h ≤ Real.sqrt h := by nlinarith [Real.sq_sqrt hh.le, Real.sqrt_le_one.mpr hu]
    linarith [mul_lt_mul_of_pos_right d hh, mul_le_mul_of_nonneg_left le (Nat.cast_nonneg n)]

/-- Uniform over all mass splits, including either empty shell. -/
theorem Completed.half_bound (pair : Completed μ ν (1/2) b D)
    (hb : 0 ≤ b) (hu : b ≤ 1) : (D:ℝ)*(1-b) < 2^143 := by
  rcases hu.eq_or_lt with eq | lt
  · rw [eq, sub_self, mul_zero]
    norm_num
  by_cases tiny : 1-b ≤ 1 / (2:ℝ)^64
  · have h := small_cap (h := 1-b) (by rwa [sub_sub_cancel]) (sub_pos.mpr lt) tiny
    exact h.trans (by norm_num)
  · have h := small_cap (pair.enlarge (show b ≤ 1 - 1/(2:ℝ)^64 by linarith))
      (by norm_num) le_rfl
    linarith [mul_nonneg (Nat.cast_nonneg D) hb]

/-- Finite nonnegative Borel measures, with no restriction on the number of atoms. -/
theorem half_radius_bound {σ τ : Measure ℝ} [IsFiniteMeasure σ] [IsFiniteMeasure τ]
    (hb : 0 ≤ b) (hu : b ≤ 1)
    (outer : ∀ᵐ x ∂σ, x ∈ Set.Icc (-1:ℝ) b)
    (inner : ∀ᵐ x ∂τ, x ∈ Set.Icc (-1:ℝ) b)
    (mass : σ.real Set.univ + τ.real Set.univ = 1)
    (rows : ∀ d : ℕ, 0 < d → d ≤ D →
      (∫ x, (normalized d).eval x ∂σ) + (1/2:ℝ)^d * (∫ x, (normalized d).eval x ∂τ) = 0) :
    (D:ℝ)*(1-b) < 2^143 :=
  (completed_of_measures outer inner mass rows).half_bound hb hu

theorem half_radius_projection {ι κ : Type*} [Fintype ι] [Fintype κ]
    {x : κ → UnitNode Ambient} {y : ι → UnitNode Ambient} {w : κ → ℝ} {v : ι → ℝ}
    (mom : TwoRadius x y w v (1/2) D) (a : UnitNode Ambient)
    (hb : 0 ≤ b) (hu : b ≤ 1)
    (outer : ∀ i, 0 < w i → ⟪a.val,(x i).val⟫ ≤ b)
    (inner : ∀ i, 0 < v i → ⟪a.val,(y i).val⟫ ≤ b) :
    (D:ℝ)*(1-b) < 2^143 :=
  (completed_of_projection mom a outer inner).half_bound hb hu

theorem Completed.half_angle (pair : Completed μ ν (1/2) b D)
    (hb : 0 ≤ b) (hu : b ≤ 1) : (D:ℝ)*(Real.arccos b)^2 < 2^142 * Real.pi^2 := by
  have h := Real.cos_le_one_sub_mul_cos_sq
    (show |Real.arccos b| ≤ Real.pi by rw [abs_of_nonneg (Real.arccos_nonneg _)]; exact Real.arccos_le_pi b)
  rw [Real.cos_arccos (by linarith) hu] at h
  have bound : 2 / Real.pi^2 * (Real.arccos b)^2 ≤ 1-b := by linarith
  have lt := (mul_le_mul_of_nonneg_left bound (Nat.cast_nonneg D)).trans_lt (pair.half_bound hb hu)
  field_simp at lt
  linarith

end
end Max.Hypotheses.Electrostatics.SpherePolynomial.RepresentedKernel.PolarGap

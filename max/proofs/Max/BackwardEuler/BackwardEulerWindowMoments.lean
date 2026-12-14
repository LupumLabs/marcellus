import Max.BackwardEuler.ImplicitEulerLossRelative
import Mathlib.Analysis.Convex.Combination
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.LinearAlgebra.Eigenspace.Minpoly

/-! # Power-moment evidence for a backward Euler window -/

namespace Max.LossRelative

open Matrix Polynomial Set
open scoped NNReal

set_option autoImplicit false
noncomputable section

/-- A finite Taylor lower bound at a nonnegative argument certifies the cutoff
for a positive mixture. The premise can be checked over the rationals. -/
theorem exp_neg_le_of_taylor_lower {q b : ℝ} {terms : ℕ} (hq : 0 ≤ q) (hb : 0 ≤ b)
    (lower : 1 ≤ b * ∑ i ∈ Finset.range terms, q ^ i / (i.factorial : ℝ)) :
    Real.exp (-q) ≤ b := by
  rw [Real.exp_neg, ← one_div, div_le_iff₀ (Real.exp_pos q)]
  exact lower.trans (mul_le_mul_of_nonneg_left (Real.sum_le_exp_of_nonneg hq terms) hb)

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {L : Matrix ι ι ℝ}

/-- A checked annihilator gives a covering list of rates with common spacing `rate`.
Listed rates may be absent from the spectrum. -/
theorem eigenvalues_covered_of_power_annihilator (hL : L.PosSemidef)
    {rate : ℝ} {degrees : Finset ℕ}
    (vanishes : aeval L (X * ∏ d ∈ degrees, (X - C ((d : ℝ) * rate))) = 0) (i : ι) :
    hL.isHermitian.eigenvalues i = 0 ∨
      ∃ d ∈ degrees, hL.isHermitian.eigenvalues i = (d : ℝ) * rate := by
  let p : Polynomial ℝ := X * ∏ d ∈ degrees, (X - C ((d : ℝ) * rate))
  let μ := hL.isHermitian.eigenvalues i
  let v := (hL.isHermitian.eigenvectorBasis i).ofLp
  have hv : v ≠ 0 := by
    intro hz
    apply hL.isHermitian.eigenvectorBasis.toBasis.ne_zero i
    apply WithLp.ofLp_injective 2
    exact hz
  have eig : Matrix.toLinAlgEquiv' L v = μ • v :=
    hL.isHermitian.mulVec_eigenvectorBasis i
  have hp : aeval (Matrix.toLinAlgEquiv' L) p = 0 := by
    rw [aeval_algHom_apply Matrix.toLinAlgEquiv', vanishes, map_zero]
  have hz : p.eval μ • v = 0 := by
    rw [← Module.End.aeval_apply_of_mem_apply_eq_smul eig, hp]
    rfl
  have root := (smul_eq_zero.mp hz).resolve_right hv
  simpa only [p, eval_mul, eval_X, eval_prod, eval_sub, eval_C, mul_eq_zero,
    Finset.prod_eq_zero_iff, sub_eq_zero] using root

/-- Match the resolvent multipliers at all covered rates. A base node represents
physical time `-log node / rate`, and normalization matches zero eigenvalues. -/
theorem implicitEuler_mem_convexHull_exactFlow_of_power_moments (hL : L.PosSemidef)
    (h H : ℝ≥0) {rate : ℝ} (hrate : 0 < rate) {degrees : Finset ℕ}
    (cover : ∀ i, hL.isHermitian.eigenvalues i = 0 ∨
      ∃ d ∈ degrees, hL.isHermitian.eigenvalues i = (d : ℝ) * rate)
    {J : Type*} [Fintype J] (node weight : J → ℝ)
    (bounded : ∀ j, node j ∈ Icc (Real.exp (-((H : ℝ) * rate))) 1)
    (nonneg : ∀ j, 0 ≤ weight j) (normalized : ∑ j, weight j = 1)
    (moments : ∀ d ∈ degrees,
      ∑ j, weight j * node j ^ d = (1 + (h : ℝ) * ((d : ℝ) * rate))⁻¹) :
    implicitEuler L h ∈ convexHull ℝ (exactFlow L '' Iic H) := by
  have pos (j : J) : 0 < node j := (Real.exp_pos _).trans_le (bounded j).1
  let time (j : J) : ℝ≥0 := ⟨-Real.log (node j) / rate,
    div_nonneg (neg_nonneg.mpr (Real.log_nonpos (pos j).le (bounded j).2)) hrate.le⟩
  have deadline (j : J) : time j ≤ H := by
    change -Real.log (node j) / rate ≤ (H : ℝ)
    apply (div_le_iff₀ hrate).2
    have hb := Real.log_le_log (Real.exp_pos _) (bounded j).1
    rw [Real.log_exp] at hb
    linarith only [hb]
  have power (j : J) (d : ℕ) :
      Real.exp (-((time j : ℝ) * ((d : ℝ) * rate))) = node j ^ d := by
    have exponent : -((time j : ℝ) * ((d : ℝ) * rate)) = (d : ℝ) * Real.log (node j) := by
      change -((-Real.log (node j) / rate) * ((d : ℝ) * rate)) = _
      field_simp
    rw [exponent, Real.exp_nat_mul, Real.exp_log (pos j)]
  let μ := hL.isHermitian.eigenvalues
  have moment (i : ι) :
      ∑ j, weight j * Real.exp (-((time j : ℝ) * μ i)) = (1 + (h : ℝ) * μ i)⁻¹ := by
    rcases cover i with hz | ⟨d, hd, he⟩
    · change μ i = 0 at hz
      simp [hz, normalized]
    · change μ i = (d : ℝ) * rate at he
      rw [he]
      simpa only [power] using moments d hd
  have same : (∑ j, weight j • exactFlow L (time j)) = implicitEuler L h := by
    apply hL.isHermitian.eigenvectorBasis.toBasis.ext
    intro i
    have eig : L.toEuclideanLin (hL.isHermitian.eigenvectorBasis i) =
        μ i • hL.isHermitian.eigenvectorBasis i :=
      WithLp.ofLp_injective 2 (hL.isHermitian.mulVec_eigenvectorBasis i)
    simp only [OrthonormalBasis.coe_toBasis, implicitEuler_apply_of_eigen hL h
      (hL.eigenvalues_nonneg i) eig, LinearMap.sum_apply, LinearMap.smul_apply,
      exactFlow_apply_of_eigen _ eig, smul_smul, ← Finset.sum_smul, moment]
    rfl
  exact mem_convexHull_of_exists_fintype weight (fun j => exactFlow L (time j)) nonneg
    normalized (fun j => ⟨time j, deadline j, rfl⟩) same

/-- A window law must match each rate proved present in the actual spectrum.
Every extracted power moment uses the same times and weights. -/
theorem exists_power_moments_of_implicitEuler_mem_convexHull (hL : L.PosSemidef)
    {h H : ℝ≥0} {rate : ℝ} (hrate : 0 < rate) {degrees : Finset ℕ}
    (present : ∀ d ∈ degrees, ∃ i, hL.isHermitian.eigenvalues i = (d : ℝ) * rate)
    (feasible : implicitEuler L h ∈ convexHull ℝ (exactFlow L '' Iic H)) :
    ∃ (J : Type) (_ : Fintype J) (node weight : J → ℝ),
      (∀ j, node j ∈ Icc (Real.exp (-((H : ℝ) * rate))) 1) ∧
      (∀ j, 0 ≤ weight j) ∧ (∑ j, weight j = 1) ∧
      ∀ d ∈ degrees, ∑ j, weight j * node j ^ d = (1 + (h : ℝ) * ((d : ℝ) * rate))⁻¹ := by
  obtain ⟨J, inst, weight, flow, nonneg, normalized, listed, combined⟩ :=
    mem_convexHull_iff_exists_fintype.mp feasible
  change ∀ j, ∃ t : ℝ≥0, t ≤ H ∧ exactFlow L t = flow j at listed
  choose time bounded hflow using listed
  let node (j : J) : ℝ := Real.exp (-((time j : ℝ) * rate))
  have support (j : J) : node j ∈ Icc (Real.exp (-((H : ℝ) * rate))) 1 :=
    ⟨Real.exp_le_exp.mpr (neg_le_neg (mul_le_mul_of_nonneg_right (bounded j) hrate.le)),
      Real.exp_le_one_iff.mpr (neg_nonpos.mpr (mul_nonneg (time j).coe_nonneg hrate.le))⟩
  have same : (∑ j, weight j • exactFlow L (time j)) = implicitEuler L h := by
    simpa only [hflow] using combined
  refine ⟨J, inst, node, weight, support, nonneg, normalized, ?_⟩
  intro d hd
  obtain ⟨i, value⟩ := present d hd
  let v := hL.isHermitian.eigenvectorBasis i
  have eigen : L.toEuclideanLin v = ((d : ℝ) * rate) • v := by
    rw [← value]
    apply WithLp.ofLp_injective 2
    exact hL.isHermitian.mulVec_eigenvectorBasis i
  have exponent (j : J) : Real.exp (-((time j : ℝ) * ((d : ℝ) * rate))) = node j ^ d := by
    change Real.exp (-((time j : ℝ) * ((d : ℝ) * rate))) = Real.exp (-((time j : ℝ) * rate)) ^ d
    rw [← Real.exp_nat_mul]
    congr 1
    ring
  have v_ne_zero : v ≠ 0 := hL.isHermitian.eigenvectorBasis.toBasis.ne_zero i
  apply smul_left_injective ℝ v_ne_zero
  simpa only [LinearMap.sum_apply, LinearMap.smul_apply, exactFlow_apply_of_eigen _ eigen,
    implicitEuler_apply_of_eigen hL h (mul_nonneg (Nat.cast_nonneg d) hrate.le) eigen,
    smul_smul, ← Finset.sum_smul, exponent] using
    congrArg (fun F : Module.End ℝ (EuclideanSpace ℝ ι) => F v) same

private theorem rational_window_diag_one_two :
    let L : Matrix (Fin 2) (Fin 2) ℝ := diagonal ![1, 2]
    implicitEuler L 1 ∈ convexHull ℝ (exactFlow L '' Iic (11 / 10)) := by
  let L : Matrix (Fin 2) (Fin 2) ℝ := diagonal ![1, 2]
  have psd : L.PosSemidef := PosSemidef.diagonal (fun i => by fin_cases i <;> norm_num)
  let degrees := ({1, 2} : Finset ℕ)
  have vanishes : aeval L (X * ∏ d ∈ degrees, (X - C ((d : ℝ) * 1))) = 0 := by
    rw [show (∏ d ∈ degrees, (X - C ((d : ℝ) * 1))) = (X - C 1) * (X - C 2) by
      rw [Finset.prod_pair (by decide : (1 : ℕ) ≠ 2)]
      norm_num]
    simp only [map_mul, map_sub, aeval_X, aeval_C, Algebra.algebraMap_eq_smul_one, one_smul]
    ext i j
    fin_cases i <;> fin_cases j <;>
      norm_num [L, Matrix.mul_apply, Fin.sum_univ_two, Matrix.diagonal_apply]
  let node : Fin 2 → ℝ := ![1, 1 / 3]
  let weight : Fin 2 → ℝ := ![1 / 4, 3 / 4]
  change implicitEuler L 1 ∈ _
  refine implicitEuler_mem_convexHull_exactFlow_of_power_moments psd 1 (11 / 10) (rate := 1)
    (by norm_num) (eigenvalues_covered_of_power_annihilator psd vanishes) node weight ?_ ?_ ?_ ?_
  · have threshold : Real.exp (-(11 / 10 : ℝ)) ≤ 1 / 3 := by
      apply exp_neg_le_of_taylor_lower (terms := 6) <;>
        norm_num [Finset.sum_range_succ, Nat.factorial]
    intro j
    simp only [mem_Icc, NNReal.coe_div, NNReal.coe_ofNat, mul_one]
    fin_cases j
    · exact ⟨threshold.trans (by norm_num [node]), by norm_num [node]⟩
    · exact ⟨threshold, by norm_num [node]⟩
  · intro j
    fin_cases j <;> norm_num [weight]
  · norm_num [Fin.sum_univ_two, weight]
  · intro d hd
    change d ∈ ({1, 2} : Finset ℕ) at hd
    simp only [Finset.mem_insert, Finset.mem_singleton] at hd
    rcases hd with rfl | rfl <;> norm_num [Fin.sum_univ_two, node, weight]

end

/-- info: 'Max.LossRelative.exp_neg_le_of_taylor_lower' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms exp_neg_le_of_taylor_lower

/-- info: 'Max.LossRelative.eigenvalues_covered_of_power_annihilator' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms eigenvalues_covered_of_power_annihilator

/-- info: 'Max.LossRelative.implicitEuler_mem_convexHull_exactFlow_of_power_moments' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms implicitEuler_mem_convexHull_exactFlow_of_power_moments

/-- info: 'Max.LossRelative.exists_power_moments_of_implicitEuler_mem_convexHull' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms exists_power_moments_of_implicitEuler_mem_convexHull

end Max.LossRelative

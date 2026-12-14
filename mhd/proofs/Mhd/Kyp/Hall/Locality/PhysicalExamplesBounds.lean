import Mhd.Kyp.Hall.Locality.PhysicalAffineSamples

/-!
# Scalar tests at the two adjacent radii

The velocity entry costs one site more than its polynomial degree alone
would suggest. In the converse direction, a constant correction to the
undifferentiated entry can save one site in the scalar construction.
-/

namespace Mhd.Kyp.Hall.Model.Cycle.Physical.Affine
noncomputable section

open Polynomial Sampled Mhd.Kyp.Hall.Locality.CosineExchange
open Mhd.Certificates.Polynomial.SignedMoments

variable {m d R : ℕ}

theorem Test.velocity {y u p w v : ℝ} (h : Test y u p w v) (hy : 0 < y) :
    1 < 4*y*u ∧ 4*y*u < 9/5 := by
  obtain ⟨ha,hb,hc,hd⟩ := h
  have h₁ := pos_of_mul_pos_right (lt_of_le_of_lt (by positivity) hb) ha.le
  have h₂ := pos_of_mul_pos_right (lt_of_le_of_lt (by positivity) hd) hc.le
  exact ⟨by linarith only [hc],by linarith only [h₁,h₂,ha]⟩

/-- For even R the velocity test loses one degree against the magnetic test. -/
theorem Fits.velocity (h : Fits m R) : PassesAt m ((R+1)/2) (2/7) := by
  obtain ⟨D,hD⟩ := h
  let y : ℝ[X] := Polynomial.C (1/2) * (1-X)
  let p := 1 - Polynomial.C (20/7) * ((X * D.u).comp y)
  have hd : (X * D.u).natDegree ≤ (R+1)/2 := by
    by_cases hu : D.u = 0
    · simp [hu]
    rw [natDegree_X_mul hu]
    have := D.hu.resolve_left hu
    omega
  have hp : p.natDegree ≤ (R+1)/2 := by
    have hy : y.natDegree ≤ 1 := (natDegree_C_mul_le _ _).trans
      ((natDegree_sub_le _ _).trans (by simp))
    refine (natDegree_sub_le _ _).trans (max_le (by simp) ((natDegree_C_mul_le _ _).trans
      (natDegree_comp_le.trans ?_)))
    simpa using Nat.mul_le_mul hd hy
  let a : Coeff ((R+1)/2) := fun i => p.coeff i.val
  have ha (x) : value a x = p.eval x := by
    rw [eval_eq_sum_range' (Nat.lt_succ_of_le hp),← Fin.sum_univ_eq_sum_range]
    rfl
  refine ⟨a,by rw [ha]; simp [p,y],fun i => ?_⟩
  have he : y.eval (node m i) = gap (m := m) i := by
    simp [y,gap]
    ring
  obtain ⟨hl,hu⟩ := Test.velocity (hD i) (gap_pos _)
  rw [ha,abs_lt]
  simp only [p,eval_sub,eval_one,eval_mul,eval_C,eval_comp,he,eval_X]
  constructor <;> linarith only [hl,hu]

private theorem divide_residual (a : Coeff (d+1)) (ha : value a 1 = 1) :
    ∃ u : ℝ[X], u.natDegree ≤ d ∧
      ∀ y : ℝ, 4*y*u.eval y = 6/5*(1-value a (1-2*y)) := by
  let p : ℝ[X] := ∑ i, Polynomial.C (a i) * X^i.val
  let q : ℝ[X] := 1 - Polynomial.C 2 * X
  let g := Polynomial.C (3/10) * (1-p.comp q)
  have hp (x : ℝ) : p.eval x = value a x := by
    simp only [p,value,eval_finsetSum,eval_mul,eval_C,eval_pow,eval_X]
  have hq (x : ℝ) : q.eval x = 1-2*x := by simp [q]
  have hg : g.natDegree ≤ d+1 := by
    have hp' : p.natDegree ≤ d+1 := natDegree_sum_le_of_forall_le _ _ fun i _ =>
      (natDegree_C_mul_X_pow_le _ _).trans (Nat.le_of_lt_succ i.isLt)
    have hq' : q.natDegree ≤ 1 := (natDegree_sub_le _ _).trans
      (max_le (by simp) ((natDegree_C_mul_le _ _).trans (by simp)))
    exact (natDegree_C_mul_le _ _).trans ((natDegree_sub_le _ _).trans
      (max_le (by simp) (natDegree_comp_le.trans (by simpa using Nat.mul_le_mul hp' hq'))))
  have he (x : ℝ) : g.eval x = 3/10*(1-value a (1-2*x)) := by
    rw [show g = Polynomial.C (3/10) * (1-p.comp q) from rfl,
      eval_mul,eval_C,eval_sub,eval_one,eval_comp,hp,hq]
  obtain ⟨u,hu⟩ := X_dvd_iff.mpr (show g.coeff 0 = 0 by rw [coeff_zero_eq_eval_zero,he]; simp [ha])
  refine ⟨u,?_,fun y => ?_⟩
  · by_cases hz : u = 0
    · simp [hz]
    rw [hu,natDegree_X_mul hz] at hg
    omega
  have h := he y
  rw [hu,eval_mul,eval_X] at h
  linarith only [h]

private theorem balanced {y u q : ℝ} (h : 4*y*u = 6/5*(1-q))
    (hy : 0 < y) (hq : (36+9*y)*q^2 < 1) :
    Test y u (2*u) (2*u-3/10) (-u) := by
  have hs : 36*q^2 < 1 := by linarith only [hq,mul_nonneg hy.le (sq_nonneg q)]
  have hl : 0 < 4*y*u-1 := by linarith only [h,hs,sq_nonneg (6*q-1)]
  have hm : 4*y*(3/10-y*u)^2 < (4*y*u-1)*(7/5-4*y*u) := by
    rw [show 3/10-y*u = 3/10*q by linarith only [h],h]
    linarith only [hq]
  unfold Test
  rw [show 2*u-u = u by ring,show 2*u-(2*u-3/10) = 3/10 by ring,
    mul_neg,← sub_eq_add_neg,show 2*u+-u = u by ring,mul_neg,← sub_eq_add_neg]
  exact ⟨hl,hm,hl,hm⟩

/-- Save one physical site by choosing w = p - 3/10. The two determinant
conditions then coincide, with a slightly cheaper test at low frequencies. -/
theorem fits_of_residual {a : Coeff (d+1)} (ha : value a 1 = 1)
    (hb : ∀ i, (36+9*gap (m := m) i)*(value a (node m i))^2 < 1) :
    Fits m (2*d+1) := by
  obtain ⟨u,hu,he⟩ := divide_residual a ha
  let p := Polynomial.C 2 * u
  have hp : p.natDegree ≤ d := (natDegree_C_mul_le _ _).trans hu
  have hw : (p - Polynomial.C (3/10)).natDegree ≤ d :=
    (natDegree_sub_le _ _).trans (max_le hp (by simp))
  let D : Design (2*d+1) :=
    ⟨u,p,p-Polynomial.C (3/10),-u,Or.inr (by omega),by omega,by omega,
      Or.inr (by rw [natDegree_neg]; omega)⟩
  refine ⟨D,fun i => ?_⟩
  have hi := he (gap (m := m) i)
  rw [show 1-2*gap (m := m) i = node m i by unfold gap; ring] at hi
  simpa only [Design.Passes,D,p,eval_mul,eval_C,eval_sub,eval_neg] using
    balanced hi (gap_pos _) (hb i)

/-- In particular, error at most 1/7 suffices uniformly. -/
theorem fits_of_seventh {a : Coeff (d+1)} (ha : Primal (node m) a (1/7)) :
    Fits m (2*d+1) := by
  refine fits_of_residual ha.1 fun i => ?_
  have hg : gap (m := m) i ≤ 1 := by
    unfold gap node
    linarith only [Real.neg_one_le_cos (angle m i)]
  have hs := pow_le_pow_left₀ (abs_nonneg _) (ha.2 i) 2
  rw [sq_abs] at hs
  linarith only [hs,mul_le_mul_of_nonneg_right hg (sq_nonneg (value a (node m i)))]

end
end Mhd.Kyp.Hall.Model.Cycle.Physical.Affine

import Mhd.Kyp.Hall.Locality.PhysicalAffineMode
import Mhd.Kyp.Hall.Locality.SampledScalar

/-!
# A weighted obstruction at the last odd radius

Two opposite tests of the residual blocks give a scalar polynomial
with a smaller tolerance at every live frequency. The correction uses
only p and w, so multiplication by the squared frequency costs one degree.
-/

namespace Mhd.Kyp.Hall.Model.Cycle.Physical.Affine
noncomputable section

open Real Finset Polynomial Sampled Mhd.Kyp.Hall.Locality.CosineExchange
open Mhd.Certificates.Polynomial.SignedMoments
open Mhd.Certificates.Polynomial.SignedMoments.Exchange

variable {y u p w v : ℝ} {m d R : ℕ}

private theorem direction {a b z : ℝ} (hy : 0 ≤ y) (hb : 0 < b)
    (h : y*z^2 < 4*a*b) (t : ℝ) : t*y*z < a+t^2*y*b := by
  apply lt_of_mul_lt_mul_left _ hb.le
  linarith only [h,mul_nonneg hy (sq_nonneg (z-2*t*b))]

private theorem project {a b c e x : ℝ} (hy : 0 ≤ y) (hu : y ≤ 1)
    (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (he : 0 < e)
    (hs : a+b+c+e = 4/5) (h : y*(x-a)^2 < 4*a*e) (h' : y*(x-2/5+b)^2 < 4*b*c) :
    128/451*y*(x-1/5) + 2/55*y < 5/2*(a+c) := by
  have h₁ := direction hy he h (3/20)
  have h₂ := direction hy hb (a := c) (by rw [mul_right_comm 4 c b]; exact h') (-11/500)
  linarith only [h₁,h₂,congrArg (y * ·) hs,mul_nonneg (sub_nonneg.mpr hu) ha.le,
    mul_nonneg hy hb.le,mul_nonneg hy hc.le,hc]

/-- The signed correction uses the difference of the two undifferentiated entries. -/
theorem Test.odd_bound (h : Test y u p w v) (hy : 0 ≤ y) (hu : y ≤ 1) :
    |6-10*y*p+128/451*y*(4*(p-w)-6/5)| < 1-2/55*y := by
  obtain ⟨hc,hbc,ha,hae⟩ := h
  have hb : 0 < 7/5+4*y*v := pos_of_mul_pos_right
    (lt_of_le_of_lt (by positivity) hbc) hc.le
  have he : 0 < 7/5-4*y*(p+v) := pos_of_mul_pos_right
    (lt_of_le_of_lt (by positivity) hae) ha.le
  rw [abs_lt]
  constructor
  · have ht := project (x := 7/5-4*(p-w)) hy hu hb ha he hc (by ring)
      (by linarith only [hbc]) (by linarith only [hae])
    linarith only [ht]
  have ht := project (x := 4*(p-w)-1) hy hu ha hb hc he (by ring)
    (by linarith only [hae]) (by linarith only [hbc])
  linarith only [ht]

/-- A scalar consequence of the affine design. The target is x=1 and
the live variable is y=(1-x)/2. The value at the target is six. -/
theorem Design.odd_envelope {D : Design R} (hr : R < 2*d)
    (h : ∀ i, D.Passes (gap (m := m) i)) :
    ∃ f : ℝ[X], f.natDegree ≤ d ∧ f.eval 1 = 6 ∧
      ∀ i, |f.eval (node m i)| < 1-2/55*gap (m := m) i := by
  let q : ℝ[X] := Polynomial.C (-10)*D.p +
    Polynomial.C (128/451)*(Polynomial.C 4*(D.p-D.w)-Polynomial.C (6/5))
  have hp : D.p.natDegree ≤ d-1 := by have := D.hp; omega
  have hw : D.w.natDegree ≤ d-1 := by have := D.hw; omega
  have hq : q.natDegree ≤ d-1 := by
    apply (natDegree_add_le _ _).trans
    refine max_le ((natDegree_C_mul_le _ _).trans hp) ((natDegree_C_mul_le _ _).trans ?_)
    apply (natDegree_sub_le _ _).trans
    exact max_le ((natDegree_C_mul_le _ _).trans ((natDegree_sub_le _ _).trans (max_le hp hw)))
      (by simp)
  let f := (Polynomial.C 6+X*q).comp (Polynomial.C (1/2)*(1-X))
  refine ⟨f,?_,by simp [f],?_⟩
  · refine natDegree_comp_le.trans ?_
    have h1 : (Polynomial.C (1/2)*(1-X) : ℝ[X]).natDegree ≤ 1 :=
      (natDegree_C_mul_le _ _).trans ((natDegree_sub_le _ _).trans (by simp))
    have h2 : (Polynomial.C 6+X*q).natDegree ≤ d := by
      refine (natDegree_add_le _ _).trans (max_le (by simp) (natDegree_mul_le.trans ?_))
      rw [natDegree_X]
      omega
    exact (Nat.mul_le_mul h2 h1).trans (Nat.mul_one d).le
  intro i
  have hu : gap (m := m) i ≤ 1 := by
    unfold gap node
    linarith only [neg_one_le_cos (angle m i)]
  have he : f.eval (node m i) =
      6-10*gap (m := m) i * D.p.eval (gap (m := m) i) +
      128/451*gap (m := m) i*(4*(D.p.eval (gap (m := m) i)-D.w.eval (gap (m := m) i))-6/5) := by
    simp only [f,q,eval_comp,eval_add,eval_mul,eval_sub,eval_one,eval_C,eval_X,
      show 1/2*(1-node m i) = gap (m := m) i by unfold gap; ring]
    ring
  rw [he]
  exact Test.odd_bound (h i) (gap_pos i).le hu

/-- A degree d rule with insufficient weighted variation excludes the
last odd radius 2d-1 and everything below it. -/
theorem Design.odd_mass {D : Design R} (hr : R < 2*d)
    (h : ∀ i, D.Passes (gap (m := m) i)) {a : Fin (m/2) → ℝ}
    (ha : Moments d (node m) a) :
    6 + 2/55 * ∑ i, |a i| * gap (m := m) i < mass a := by
  obtain ⟨f,hf,h1,hb⟩ := D.odd_envelope hr h
  obtain ⟨k,hk⟩ : ∃ i, a i ≠ 0 := by
    by_contra! hz
    have ht := ha.total
    simp [hz] at ht
  have hu : 6 < ∑ i, |a i| * (1-2/55*gap (m := m) i) := by
    calc
      (6:ℝ) = ∑ i, a i * f.eval (node m i) :=
        (reproduce_polynomial ha (Nat.lt_succ_of_le hf)).trans h1 |>.symm
      _ ≤ ∑ i, |a i * f.eval (node m i)| := sum_le_sum fun _ _ => le_abs_self _
      _ < _ := by
        simp only [abs_mul]
        exact sum_lt_sum (fun i _ => mul_le_mul_of_nonneg_left (hb i).le (abs_nonneg _))
          ⟨k,mem_univ _,mul_lt_mul_of_pos_left (hb k) (abs_pos.mpr hk)⟩
  simp only [mul_sub,mul_one,mul_left_comm (|a _|) (2/55),sum_sub_distrib,← Finset.mul_sum] at hu
  exact lt_sub_iff_add_lt.mp hu

end
end Mhd.Kyp.Hall.Model.Cycle.Physical.Affine

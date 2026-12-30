import Mathlib.Data.Finset.Max
import Mathlib.Algebra.Order.Field.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.GCongr

/-! # Finding a dominant order before a prescribed scale loss

Start at any positive maximizing order m at radius T. An inward step by R
controls all larger orders. A second step either confirms every lower order
was small enough at the middle radius, or produces a strictly smaller winner.
The number of steps is controlled by m even for a much longer list.
-/

namespace Max.Hypotheses.PolyMax.Scratch.Resolution.BranchJetSelect

open Finset

set_option autoImplicit false
noncomputable section

variable {n m k j : ℕ} {f : ℕ → ℝ} {R T t : ℝ}

structure Best (f : ℕ → ℝ) (n : ℕ) (T : ℝ) (m : ℕ) : Prop where
  index : m < n
  pos : 0 < T^m * f m
  upper : ∀ j < n, T^j * f j ≤ T^m * f m

theorem choose (live : ∃ j < n, 0 < f j) (tp : 0 < T) : ∃ m, Best f n T m := by
  obtain ⟨j,hj,nz⟩ := live
  obtain ⟨m,hm,le⟩ := exists_max_image (range n) (fun i => T^i * f i) ⟨j,mem_range.mpr hj⟩
  exact ⟨m,mem_range.mp hm,(mul_pos (pow_pos tp j) nz).trans_le (le j (mem_range.mpr hj)),
    fun i hi => le i (mem_range.mpr hi)⟩

private theorem higher (r : 1 ≤ R) (tp : 0 < t) (nn : 0 ≤ f j)
    (b : Best f n (R*t) m) (hj : j < n) (lt : m < j) :
    R * (t^j * f j) ≤ t^m * f m := by
  have rp := zero_lt_one.trans_le r
  apply le_of_mul_le_mul_left _ (pow_pos rp m)
  rw [← mul_assoc,← pow_succ]
  have h := b.upper j hj
  rw [mul_pow,mul_pow,mul_assoc,mul_assoc] at h
  exact (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ r lt) (by positivity)).trans h

private theorem lower (r : 1 ≤ R) (tp : 0 < t) (nn : 0 ≤ f j)
    (b : Best f n t m) (hj : j < n) (lt : j < m) :
    R * ((R*t)^j * f j) ≤ (R*t)^m * f m := by
  rw [mul_pow,mul_pow,mul_assoc (R^j),mul_assoc (R^m),← mul_assoc,mul_comm R,← pow_succ]
  have rp := zero_lt_one.trans_le r
  exact (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ r lt) (by positivity)).trans
    (mul_le_mul_of_nonneg_left (b.upper j hj) (pow_nonneg rp.le _))

/-- At most 2m−1 contractions suffice if the constant term vanishes. -/
theorem select (nn : ∀ j < n, 0 ≤ f j) (zero : f 0 = 0) (r : 1 ≤ R)
    (tp : 0 < T) (best : Best f n T m) :
    ∃ t k, 0 < t ∧ t ≤ T ∧ T ≤ R^(2*m-1)*t ∧ k ≤ m ∧ Best f n t k ∧
      ∀ j < n, j ≠ k → R * (t^j * f j) ≤ t^k * f k := by
  induction m using Nat.strong_induction_on generalizing T with
  | h m ih =>
    have rp := zero_lt_one.trans_le r
    have mp : 0 < m := by
      by_contra! eq
      have h := best.pos
      simp [Nat.eq_zero_of_le_zero eq,zero] at h
    let t := T/R
    let a := t/R
    have tl : 0 < t := div_pos tp rp
    have al : 0 < a := div_pos tl rp
    have tm : t ≤ T := div_le_self tp.le r
    have am : a ≤ t := div_le_self tl.le r
    have e : R*t = T := mul_div_cancel₀ _ rp.ne'
    have d : R*a = t := mul_div_cancel₀ _ rp.ne'
    have live : 0 < f m := pos_of_mul_pos_right best.pos (pow_nonneg tp.le _)
    obtain ⟨k,b⟩ := choose ⟨m,best.index,live⟩ al
    by_cases lt : k < m
    · obtain ⟨u,l,up,ua,lo,lk,w,z⟩ := ih k lt al b
      refine ⟨u,l,up,ua.trans (am.trans tm),?_,lk.trans lt.le,w,z⟩
      have kp : 0 < k := by
        by_contra! eq
        have h := b.pos
        simp [Nat.eq_zero_of_le_zero eq,zero] at h
      calc
        T = R^2 * a := by rw [sq,mul_assoc,d,e]
        _ ≤ R^2 * (R^(2*k-1) * u) := by gcongr
        _ = R^(2+(2*k-1))*u := by rw [pow_add,mul_assoc]
        _ ≤ R^(2*m-1)*u := by gcongr; omega
    have h : Best f n (R*t) m := by rwa [e]
    have larger (j) (hj : j < n) (jm : m ≤ j) : t^j * f j ≤ t^m * f m := by
      obtain rfl | less := jm.eq_or_lt
      · exact le_rfl
      exact (le_mul_of_one_le_left (mul_nonneg (pow_nonneg tl.le _) (nn j hj)) r).trans
        (higher r tl (nn j hj) h hj less)
    have all (j) (hj : j < n) (ne : j ≠ m) : R * (t^j * f j) ≤ t^m * f m := by
      rcases ne.lt_or_gt with less | more
      · have z := lower r al (nn j hj) b hj (less.trans_le (le_of_not_gt lt))
        rw [d] at z
        exact z.trans (larger k b.index (le_of_not_gt lt))
      exact higher r tl (nn j hj) h hj more
    refine ⟨t,m,tl,tm,?_,le_rfl,⟨best.index,mul_pos (pow_pos tl _) live,?_⟩,all⟩
    · exact e.ge.trans (mul_le_mul_of_nonneg_right
        (by simpa using pow_le_pow_right₀ r (show 1 ≤ 2*m-1 by omega)) tl.le)
    intro j hj
    by_cases eq : j = m
    · exact le_of_eq (by rw [eq])
    exact (le_mul_of_one_le_left (mul_nonneg (pow_nonneg tl.le _) (nn j hj)) r).trans
      (all j hj eq)

end
end Max.Hypotheses.PolyMax.Scratch.Resolution.BranchJetSelect

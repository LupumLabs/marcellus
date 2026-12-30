import Max.Hypotheses.PolyMax.Sheet.Orthant.Detector

/-! # Strict signs on finite samples

A small downward shift realizes the closed negative half-line convention
by a polynomial nonvanishing on the sample. Products then realize products
of signs without any ambiguity at zero.
-/

namespace Max.Hypotheses.PolyMax.Sheet.Orthant

open Relative Filter Topology
open Bidegree (Degree constant)

set_option autoImplicit false
noncomputable section

variable {n : ℕ} {j : Fin n} {J : Type*} {z : J → Point j}
    {d e : Degree} {f g : J → ℝ}

def Realizes (z : J → Point j) (d : Degree) (f : J → ℝ) : Prop :=
  ∃ P ∈ block j d, (∀ k, P (z k) ≠ 0) ∧ ∀ k, strict (P (z k)) = f k

theorem Realizes.one : Realizes z (0,0) 1 :=
  ⟨_,constant 1 _,fun _ => one_ne_zero,fun _ => if_pos zero_lt_one⟩

theorem realize [Fintype J] (z : J → Point j) {P : Point j → ℝ} (dP : P ∈ block j d) :
    Realizes z d (fun k => strict (P (z k))) := by
  have shift : ∀ᶠ a : ℝ in 𝓝[>] 0, ∀ k, P (z k) - a ≠ 0 ∧
      strict (P (z k) - a) = strict (P (z k)) := by
    refine eventually_all.mpr fun k => ?_
    by_cases h : 0 < P (z k)
    · filter_upwards [mem_nhdsWithin_of_mem_nhds (gt_mem_nhds h)] with a ha
      have pos : 0 < P (z k) - a := sub_pos.mpr ha
      exact ⟨pos.ne', by simp [strict,h,pos]⟩
    filter_upwards [self_mem_nhdsWithin] with a ha
    have neg : P (z k) - a < 0 := sub_neg.mpr ((le_of_not_gt h).trans_lt ha)
    exact ⟨neg.ne,by simp [strict,h,neg.not_gt]⟩
  obtain ⟨a,ha⟩ := shift.exists
  exact ⟨_,(block j d).sub_mem dP (constant a _),fun k => (ha k).1,fun k => (ha k).2⟩

theorem strict_mul {a b : ℝ} (ha : a ≠ 0) (hb : b ≠ 0) :
    strict (a*b) = strict a * strict b := by
  rcases ha.lt_or_gt with h|h <;> rcases hb.lt_or_gt with k|k
  · simp [strict,h.not_gt,k.not_gt,mul_pos_of_neg_of_neg h k]
  · simp [strict,h.not_gt,k,(mul_neg_of_neg_of_pos h k).not_gt]
  · simp [strict,h,k.not_gt,(mul_neg_of_pos_of_neg h k).not_gt]
  simp [strict,h,k,mul_pos h k]

theorem Realizes.mul (hf : Realizes z d f) (hg : Realizes z e g) :
    Realizes z (d+e) (f*g) := by
  obtain ⟨P,dP,np,hp⟩ := hf
  obtain ⟨Q,dQ,nq,hq⟩ := hg
  refine ⟨fun u => P u * Q u,Bidegree.mul dP dQ,fun k => mul_ne_zero (np k) (nq k),?_⟩
  intro k
  rw [strict_mul (np k) (nq k),hp,hq,Pi.mul_apply]

variable [Fintype J] {w : J → ℝ} {C : ℝ} {D : Degree}

/-- Uniform discrepancy of polynomial signs, assuming no ties. -/
def Discrepancy (z : J → Point j) (w : J → ℝ) (D : Degree) (C : ℝ) : Prop :=
  ∀ P ∈ block j D, (∀ k, P (z k) ≠ 0) → |∑ k, w k * strict (P (z k))| ≤ C

theorem Discrepancy.test (h : Discrepancy z w D C) (hf : Realizes z d f) (le : d ≤ D) :
    |∑ k, w k * f k| ≤ C := by
  obtain ⟨P,dP,np,hp⟩ := hf
  simp_rw [← hp]
  exact h P (Bidegree.mono le dP) np

theorem Discrepancy.mask (h : Discrepancy z w D C) (hf : Realizes z d f)
    (hg : Realizes z e g) (le : d+e ≤ D) :
    |∑ k, w k * ((1 + f k) * g k)| ≤ 2*C := by
  have le' : e ≤ d+e := le_add_self
  simp only [add_mul,one_mul,mul_add,Finset.sum_add_distrib]
  rw [two_mul]
  exact (abs_add_le _ _).trans
    (add_le_add (h.test hg (le'.trans le)) (h.test (hf.mul hg) le))

end
end Max.Hypotheses.PolyMax.Sheet.Orthant

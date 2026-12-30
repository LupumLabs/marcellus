import Max.Hypotheses.PolyMax.Scratch.Diagonal.RayShift

/-! # A uniform shifted pivot outside a fixed ball about the array

At large nearest-site distance merge all labels into a nearest
representative. The absolute net survives. The error depends only
on the first absolute spatial moment divided by that distance.
The lower bound is a fraction of gap times the full unsigned slope.
-/
namespace Max.Hypotheses.PolyMax.Scratch.Diagonal.JointWeakFar

open Electrostatics RayRationalFrame RayShiftPivot RayShiftChoice RayShiftNodes
open RayShiftTransport Resolution.SplitScale Finset
open Conditioned (slope)
open scoped Classical

set_option autoImplicit false
noncomputable section

variable {n : ℕ} [NeZero n] {p : Fin n → Space} {q : Fin n → ℝ}
  {a : Key n} {x : Space} {R : ℝ}

def load (p : Fin n → Space) (q : Fin n → ℝ) (i : Fin n) :=
  ∑ j, |q j| * dist (p i) (p j)

def FitsRadius (p : Fin n → Space) (q : Fin n → ℝ) (R : ℝ) :=
  ∀ i, 2560000 * 907875 * load p q i ≤ |∑ j, q j| * R

def weight (q : Fin n → ℝ) := |∑ j, q j| / (2560000 * (1 + ∑ j, |q j|))

omit [NeZero n] in
theorem pos (net : (∑ i, q i) ≠ 0) : 0 < weight q := by
  unfold weight
  positivity

theorem radius (p : Fin n → Space) (net : (∑ i, q i) ≠ 0) :
    ∃ R : ℝ, 0 < R ∧ FitsRadius p q R := by
  let t (i) := 2560000 * 907875 * load p q i / |∑ j, q j|
  obtain ⟨i,_,hi⟩ := exists_max_image univ t univ_nonempty
  refine ⟨1 + |t i|,by positivity,fun j => ?_⟩
  rw [mul_comm |∑ j, q j|,← div_le_iff₀ (abs_pos.mpr net)]
  exact (hi j (mem_univ _)).trans ((le_abs_self _).trans (le_add_of_nonneg_left zero_le_one))

omit [NeZero n] in
theorem toll (h : Ready p q a x) :
    RayShiftCluster.toll p q x a.1.1 univ = load p q a.1.1 / dist x (p a.1.1)^4 := by
  rw [RayShiftCluster.toll,load,Finset.sum_div]
  exact sum_congr rfl fun i _ => by rw [min_eq_left (h.cone.near i)]

theorem scale (h : Ready p q a x) :
    gap p x * slope p q x ≤ (1 + ∑ j, |q j|) / dist x (p a.1.1)^2 := by
  have hp := rpos h.cone a.1.1
  have s : slope p q x ≤ (∑ j, |q j|) / dist x (p a.1.1)^3 := by
    rw [Conditioned.slope,Finset.sum_div]
    exact sum_le_sum fun j _ => div_le_div_of_nonneg_left (abs_nonneg _) (by positivity)
      (pow_le_pow_left₀ hp.le (h.cone.near j) 3)
  rw [nearest_eq h.cone]
  apply (mul_le_mul_of_nonneg_left s hp.le).trans
  field_simp
  linarith

theorem far (h : Ready p q a x) (choice : Chosen p a.1 x (shift a))
    (room : FitsRadius p q R) (out : R ≤ gap p x) :
    weight q * (gap p x * slope p q x) ≤ pivot p q a x := by
  have hp := rpos h.cone a.1.1
  have cover := (room a.1.1).trans (mul_le_mul_of_nonneg_left out (abs_nonneg _))
  have t := RayShift.cluster (S := univ) h choice (mem_univ a.1.1)
  rw [sdiff_self,show (⊥ : Finset (Fin n)) = ∅ from rfl,RayShiftMask.guard,
    prod_empty,mul_one,toll h,nearest_eq h.cone] at t
  rw [nearest_eq h.cone] at cover
  have key : |∑ j, q j| / (2560000 * dist x (p a.1.1)^2) ≤ pivot p q a x := by
    field_simp at t ⊢
    apply le_of_mul_le_mul_right _ hp
    linarith only [t,cover]
  refine le_trans (mul_le_mul_of_nonneg_left (scale h)
    (show 0 ≤ weight q by unfold weight; positivity)) ?_
  apply le_trans _ key
  unfold weight
  field_simp
  exact le_rfl

end
end Max.Hypotheses.PolyMax.Scratch.Diagonal.JointWeakFar

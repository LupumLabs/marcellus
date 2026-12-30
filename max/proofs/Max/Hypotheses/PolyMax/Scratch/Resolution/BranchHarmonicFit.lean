import Max.Hypotheses.PolyMax.Scratch.Resolution.BranchHarmonicPlane

/-! # Transverse moment estimates without a weak-axis hypothesis

Each term containing the thin coordinate costs at most five times
its relative width times the cubic amplitude, before the factor two
for mixed terms. At depth K+30 the physical remainder pays less than
one more such unit. Inversion of the two planar equations therefore
gives the four-generator moment bound.
-/

namespace Max.Hypotheses.PolyMax.Scratch.Resolution.BranchHarmonicFit

open Electrostatics SplitScale BranchBinarySlice BranchFlatMoment BranchFlatCost
open BranchFlatDualPhysical BranchFlatDualMatrix BranchHarmonicPeak BranchHarmonicPlane
open BranchBinaryRank BranchSpectrum

set_option autoImplicit false
noncomputable section

variable {n K : ℕ} [NeZero n] {p : Fin n → Space} {q : Fin n → ℝ}
variable {x : Space} {A B r : ℝ} {ι : Type} [Fintype ι] {v w : ι → Space}

theorem leakage_cost (off : ∀ i, x ≠ p i) (h : Plane p q x A B r)
    (link : Linked v w r) (a : Axis) :
    Cost w (fun i => leakage (tensor p q x) a (v i)) (25*factor*A) := by
  have c := compression h link
  have axis : Cost w (fun i => v i 0) factor := by
    have eq : |factor| *1 = factor := by norm_num [factor]
    exact (((coord w 0).scale factor).mono eq.le).congr fun i => (link i 0).symm
  have side (k) := axis.mul (c.cost (coord v k))
  have first := (side 0).scale (tensor p q x a 0 0)
  have second := (side 1).scale (2*tensor p q x a 0 1)
  have third := (side 2).scale (2*tensor p q x a 0 2)
  apply ((first.add second).add third).mono
  rw [abs_mul,abs_mul,abs_of_pos (by norm_num : (0:ℝ) < 2)]
  unfold factor
  have hi := bound off h.frame.toTop a 0
  linarith only [hi 0,hi 1,hi 2]

private theorem divide {f : ι → ℝ} {d : ℝ} (ap : 0 < A)
    (bound : Cost w (fun i => d*f i) (26*factor*A)) (lo : A/32 ≤ |d|) :
    Cost w f (1/4) := by
  have pos : 0 < |d| := by linarith
  refine ((bound.scale d⁻¹).mono ?_).congr fun i => inv_mul_cancel_left₀ (abs_pos.mp pos) _
  rw [abs_inv,inv_mul_le_iff₀ pos]
  unfold factor
  linarith

theorem normalized_fit (off : ∀ i, x ≠ p i) (h : Plane p q x A B r)
    (link : Linked v w r) (bound : ∀ a, Cost v
      (fun i => BranchFlatNormal.leading p q x (v i) a) (factor*A)) : Fit w := by
  have c := compression h link
  have hi (a : Axis) := ((c.cost (bound a)).sub (leakage_cost off h link a)).mono
    (show factor*A+25*factor*A ≤ 26*factor*A by linarith only)
  have low := h.lower
  have ap := h.positive
  have bp : 0 < B := by linarith
  constructor
  · refine divide (d := -(B*r/8)) ap ((hi 2).congr (fun i => (identity off h link i).2)) ?_
    rw [abs_neg]
    have m := mul_le_mul_of_nonneg_left h.left bp.le
    linarith only [m,low,le_abs_self (B*r/8)]
  refine divide (d := B/16) ap ((hi 1).congr (fun i => (identity off h link i).1)) ?_
  linarith only [low,le_abs_self (B/16)]

theorem fit (live : ∃ i, q i ≠ 0) (root : Equilibrium p q x)
    (h : Plane p q x A B r) (high : Large p q x K)
    (flat : Flat p q x (BranchFlatNormal.level (K+30)))
    (link : Linked v w r) (box : UnitBox w)
    (roots : ∀ i, field p q (x + reach p x (K+30) • v i) = 0) : Fit w := by
  apply normalized_fit root.1 h link
  intro a
  apply (BranchFlatNormal.zeros ((compression h link).box box) live root flat roots a).mono
  have low := amplitude live root.1 h.frame.toTop high
  rw [pow_add _ K 10] at low
  rw [pow_add _ (K+30) 18,pow_add _ K 30,div_le_iff₀ (by positivity)]
  unfold factor
  linarith only [low]

end
end Max.Hypotheses.PolyMax.Scratch.Resolution.BranchHarmonicFit

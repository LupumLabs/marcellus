import Max.Hypotheses.PolyMax.Scratch.Diagonal.RaySeriesScale

/-! # A signed rational menu for the physical Coulomb field

Use 36n² models and 4n tests per model. At any off-site position
with nonzero field, choose a nearest-site cone and one of the 3n
signed moments of positive order on that cone. The local error and
its directional derivatives are controlled relative to the actual
maximum absolute moment. Very small or repeated bases need no
separation assumption. The normalizer is at most ten times the
unsigned gap-times-slope bound.
-/

namespace Max.Hypotheses.PolyMax.Scratch.Diagonal.RaySeries

open Electrostatics RaySeriesFrame RaySeriesModel RaySeriesRecords JointProbe
open Conditioned Resolution.SplitScale
set_option autoImplicit false
noncomputable section

variable {n : ℕ} {p : Fin n → Space} {q : Fin n → ℝ} {a : Key n} {x : Space}

theorem max_eq (h : Ready p q a x) : pivot p q a x = |moment p q a.1 a.2.1 x| := by
  calc
    _ = |pivot p q a x| := (abs_of_pos h.pos).symm
    _ = _ := by
      rw [pivot,abs_mul,show |RayDial.sign a.2.2| = 1 by
        unfold RayDial.sign; split <;> norm_num,one_mul]

theorem upper [NeZero n] (h : Ready p q a x) :
    pivot p q a x ≤ 10 * (gap p x * slope p q x) := by
  rw [max_eq h]
  exact (RaySeriesScale.bound q h.cone a.2.1).trans
    (mul_le_mul_of_nonneg_left (RayRationalField.upper q h.cone) (by norm_num))

theorem actual [NeZero n] (p : Fin n → Space) (q : Fin n → ℝ) (d : ℕ) :
    ∃ M : Key n → JointApprox.Model (Slot n),
      (∀ a, JointApprox.Low (M a) (2^16*n*(n+d+1))) ∧
      ∀ x, (∀ i, x ≠ p i) → field p q x ≠ 0 →
        ∃ a E, Ready p q a x ∧ JointApprox.Fits (M a) (1/2^d) p q x E ∧
          ratio (M a).G x = pivot p q a x := by
  choose M ok using build p q d
  refine ⟨M,fun a => (ok a).low,?_⟩
  intro y off nz
  obtain ⟨a,h⟩ := RaySeriesFrame.choose off nz
  exact ⟨a,_,h,RaySeriesVerify.fits h (ok a),((ok a).scale y h.cone.pos).2⟩

end
end Max.Hypotheses.PolyMax.Scratch.Diagonal.RaySeries

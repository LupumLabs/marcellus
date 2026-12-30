import Max.Hypotheses.PolyMax.Diagonal.RayVolume
import Max.Hypotheses.PolyMax.Diagonal.JointProbeMass

/-! # Controlling a Jacobian by a finite list of scalar observations

A bound on each directional derivative by the sum of absolute test
derivatives suffices. Applying it on a vector that kills the other row
gives an estimate by the sum of the absolute minors with no loss in the
number of rows. No coefficients need to be chosen measurably.
-/
namespace Max.Hypotheses.PolyMax.Diagonal.JointWedge

open RaySurface RayVolume Finset

set_option autoImplicit false
noncomputable section

variable {ι : Type} [Fintype ι] {B : ℝ}

abbrev Row := Plane →L[ℝ] ℝ

def alt (L M : Row) := L fst * M snd - L snd * M fst

def dual (M : Row) := (M snd) • fst - (M fst) • snd

theorem eval (L M : Row) : L (dual M) = alt L M := by
  simp only [dual,map_sub,map_smul,smul_eq_mul,alt]
  ring

theorem swap (L M : Row) : |alt L M| = |alt M L| := by
  rw [show alt L M = -(alt M L) by unfold alt; ring,abs_neg]

def Test (B : ℝ) (T : ι → Row) (L : Row) :=
  ∀ v, |L v| ≤ B * ∑ i, |T i v|

theorem one {L : Row} {T : ι → Row} (h : Test B T L) (M : Row) :
    |alt L M| ≤ B * ∑ i, |alt (T i) M| := by
  simpa only [eval] using h (dual M)

theorem two {L M : Row} {T : ι → Row} (b : 0 ≤ B) (h : Test B T L) (k : Test B T M) :
    |alt L M| ≤ B^2 * ∑ i : ι × ι, |((T i.1).prod (T i.2)).det| := by
  rw [Fintype.sum_prod_type,sq,mul_assoc,Finset.mul_sum]
  apply (one h M).trans
  apply mul_le_mul_of_nonneg_left _ b
  refine sum_le_sum fun i _ => ?_
  rw [swap]
  exact (one k (T i)).trans_eq (congrArg (B * ·) (sum_congr rfl fun j _ => by
    rw [swap,jac]; rfl))

theorem compare (L : Plane →L[ℝ] Plane) (T : ι → Row) (b : 0 ≤ B)
    (h : ∀ v, ‖L v‖ ≤ B * ∑ i, |T i v|) :
    |L.det| ≤ B^2 * ∑ i : ι × ι, |((T i.1).prod (T i.2)).det| := by
  let U := (ContinuousLinearMap.fst ℝ ℝ ℝ).comp L
  let V := (ContinuousLinearMap.snd ℝ ℝ ℝ).comp L
  have k : Test B T U := fun v => by
    rw [← Real.norm_eq_abs]
    exact (norm_fst_le (L v)).trans (h v)
  have g : Test B T V := fun v => by
    rw [← Real.norm_eq_abs]
    exact (norm_snd_le (L v)).trans (h v)
  rw [jac]
  exact two b k g

end
end Max.Hypotheses.PolyMax.Diagonal.JointWedge

import Max.Hypotheses.PolyMax.Scratch.Resolution.HeightAdaptiveRefusal
import Max.Hypotheses.PolyMax.Scratch.Resolution.BranchJetRingChart

/-! # A cubic contribution invisible on the transverse zero set

For the four-site ring, the real part of one order-three null moment
of an arbitrary output row b equals −6t³ b₂. This holds even at zero
signed mass. Every ambient normalization of that row therefore costs
at least t³ |b₂|, independently of the signed mass parameter ε.
-/

namespace Max.Hypotheses.PolyMax.Scratch.Resolution.HeightAdaptiveRingMoment

open BranchFlatModel (basis unit)
open BranchJetRing HeightAdaptiveProjected HeightAdaptiveConic
open scoped RealInnerProductSpace

set_option autoImplicit false
noncomputable section

variable {t ε r M : ℝ} {b : Space}

def test : NullDirection where
  u := e
  v := basis 0
  orthogonal := by simp [e,basis,EuclideanSpace.inner_single_left]
  equal_norm := unit_e.trans (unit 0).symm

theorem slot (b : Space) (ε t : ℝ) :
    (test.componentMoment p (q ε) 0 b t 3).re = -6*t^3*b 2 := by
  obtain ⟨F,hu,hv⟩ := Angular.Frame.through_pair test unit_e
  have same (y : Space) : test.coord y = base F y := by
    rw [base,hu,hv,NullDirection.coord_apply]
  rw [HeightAdaptiveComponent.formula off test F same]
  have dir (i) : HeightAdaptivePower.direction p 0 i = -p i := by
    simp [HeightAdaptivePower.direction,NormedSpace.normalize,unit_p]
  have val (i) : HeightAdaptivePower.weight p (q ε) 0 (-t) 3 i = q ε i * (-t)^3 := by
    simp [HeightAdaptivePower.weight,one]
  simp only [dir,val,Fin.sum_univ_four,HeightAdaptiveCofactors.component,base,hu,hv]
  simp [test,p,q,e,basis,EuclideanSpace.inner_single_left,EuclideanSpace.inner_single_right,
    Complex.mul_re,Complex.mul_im,pow_succ]
  ring

theorem scale (h : Bound p (q ε) 0 b r M) : (192*r)^3*|b 2| ≤ M := by
  have hp := h.pos
  have le := (Complex.abs_re_le_norm _).trans
    (HeightAdaptiveOutput.estimate (z := test) off unit_e (h.initial 3 (by decide)))
  rw [slot,abs_mul,abs_mul,abs_of_nonneg (by positivity : 0 ≤ (192*r)^3)] at le
  have root : Real.sqrt (4*(3:ℕ)+1) ≤ 6 := by
    rw [Real.sqrt_le_iff]
    norm_num
  norm_num at le root
  linarith only [le,mul_le_mul_of_nonneg_right root h.nonneg,h.nonneg]

end
end Max.Hypotheses.PolyMax.Scratch.Resolution.HeightAdaptiveRingMoment

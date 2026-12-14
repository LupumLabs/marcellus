import Mhd.Bridges.HallLayer.Pencil
import Mhd.Hall.Layer.LinkOrientation

/-! The reflected cubic pair through the extracted constructor. -/

namespace Mhd.LayerCertificate.Pencil

open Aeneas Aeneas.Std Result
open Mhd.Generated.HallPencil Mhd.HallLayer.LinkOrientation

def cubicWords (z : I32) : LinkMoments := ⟨10080#u32, 0#i32, 840#u32, 841#u32, z⟩

def Represents (m : LinkMoments) (a : ℝ) : Prop :=
  let d := (m.scale.val : ℝ)
  moments a = (1, m.first.val / d, m.second.val / d) ∧
    compliance a = m.compliance.val / d ∧ oriented a = m.coupling.val / d

private theorem accepted (z : I32) :
    ∃ p, complete (cubicWords z) = ok (.Ok p) ∧ p.moments = cubicWords z ∧
      p.numerator.val = 60 * projection (cubicWords z) + 841 * det (cubicWords z) ∧
      p.denominator.val = 60 * (841 * det (cubicWords z)) := by
  have h := complete_spec (cubicWords z)
  rw [if_neg (by change ¬(10080 : ℕ) = 0; decide),
    if_neg (by change ¬(10080 * 840 - 0 * 0 : ℤ) ≤ 0; decide),
    if_neg (by change ¬(841 : ℕ) = 0; decide)] at h
  exact h

/-- Equal completion ratios do not identify the signed response. -/
theorem cubic_pair :
    ∃ p q, complete (cubicWords (-12)#i32) = ok (.Ok p) ∧
      complete (cubicWords 12#i32) = ok (.Ok q) ∧
      Represents p.moments (1 / 4) ∧ Represents q.moments (-1 / 4) ∧
      bubbleMass p = bubbleMass q ∧ p.moments.coupling.val ≠ q.moments.coupling.val := by
  obtain ⟨p, hp, ep, np, dp⟩ := accepted (-12)#i32
  obtain ⟨q, hq, eq, nq, dq⟩ := accepted 12#i32
  refine ⟨p, q, hp, hq, ?_⟩
  rw [ep, eq, bubbleMass, bubbleMass, np, nq, dp, dq,
    show projection (cubicWords (-12)#i32) = projection (cubicWords 12#i32) by decide]
  have read (z : I32) (a : ℝ) (h : -a / 210 = z.val / (10080 : ℝ))
      (ha : a ^ 2 = 1 / 16) : Represents (cubicWords z) a := by
    unfold Represents
    rw [moments_eq, compliance_eq, oriented_eq, ha, h]
    norm_num [cubicWords, show (10080#u32).val = 10080 by rfl, show (840#u32).val = 840 by rfl,
      show (841#u32).val = 841 by rfl, show (0#i32).val = 0 by rfl]
  exact ⟨read _ _ (by rw [show ((-12)#i32).val = -12 by rfl]; norm_num) (by norm_num),
    read _ _ (by rw [show (12#i32).val = 12 by rfl]; norm_num) (by norm_num), rfl, by decide⟩

end Mhd.LayerCertificate.Pencil

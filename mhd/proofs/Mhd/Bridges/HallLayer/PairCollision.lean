import Mhd.Bridges.HallLayer.PairPencil
import Mhd.Hall.Layer.QuinticOrientation

/-! Exact reflected quintic measurements through the two-mode constructor. -/

namespace Mhd.LayerCertificate.Pair

open Aeneas Aeneas.Std Result
open Mhd.Generated.HallPencil Mhd.HallLayer.QuinticOrientation

def quinticWords (q : I32) : PairMoments :=
  ⟨⟨164324160#u32, 0#i32, 13693680#u32, 13709640#u32, 0#i32⟩,
    229482#u32, 1372560#u32, q⟩

def Represents (m : PairMoments) (a : ℝ) : Prop :=
  let d := (m.link.scale.val : ℝ)
  moments a = (1, m.link.first.val / d, m.link.second.val / d) ∧
    compliance a = (m.link.compliance.val / d, m.link.coupling.val / d,
      m.link.coupling.val / d, m.linear_compliance.val / d) ∧
    z00 a = m.bubble_mass.val / d ∧ z01 a = m.bubble_coupling.val / d

private theorem accepts (m : PairMoments) (hd : m.link.scale.val ≠ 0)
    (hg : 0 < Pencil.det m.link) (hw : 0 < response m) (hp : 0 < pivot m) :
    ∃ p, complete_pair m = ok (.Ok p) ∧ Factors m p := by
  simpa only [if_neg hd, if_neg (not_le.mpr hg), if_neg (not_le.mpr hw),
    if_neg (not_le.mpr hp)] using complete_pair_spec m

private theorem accepted (q : I32) :
    ∃ p, complete_pair (quinticWords q) = ok (.Ok p) ∧ Factors (quinticWords q) p :=
  accepts _ (by change (164324160 : ℕ) ≠ 0; decide)
    (by change 0 < Pencil.det (quinticWords 0#i32).link; decide)
    (by change 0 < response (quinticWords 0#i32); decide)
    (by change 0 < pivot (quinticWords 0#i32); decide)

private theorem measured (q : I32) (a : ℝ) (ha : a ^ 2 = 1 / 4)
    (hq : a * (a ^ 2 + 988) / 20540520 = q.val / (164324160 : ℝ)) :
    Represents (quinticWords q) a := by
  unfold Represents
  rw [moments_eq, compliance_eq, z00_eq, z01_eq, hq, ha]
  norm_num [quinticWords, show (164324160#u32).val = 164324160 by rfl,
    show (13693680#u32).val = 13693680 by rfl, show (13709640#u32).val = 13709640 by rfl,
    show (229482#u32).val = 229482 by rfl, show (1372560#u32).val = 1372560 by rfl,
    show (0#i32).val = 0 by rfl]

/-- The completed diagonal agrees, yet the retained signed third-order entries differ. -/
theorem quintic_pair :
    ∃ p r, complete_pair (quinticWords 3953#i32) = ok (.Ok p) ∧
      complete_pair (quinticWords (-3953)#i32) = ok (.Ok r) ∧
      Represents p.moments (1 / 2) ∧ Represents r.moments (-1 / 2) ∧
      lastMass p.second_mass = lastMass r.second_mass ∧
      p.moments.bubble_coupling.val ≠ r.moments.bubble_coupling.val := by
  obtain ⟨p, ep, hp⟩ := accepted 3953#i32
  obtain ⟨r, er, hr⟩ := accepted (-3953)#i32
  refine ⟨p, r, ep, er, ?_⟩
  rw [hp.retained, hr.retained]
  refine ⟨measured _ _ (by norm_num) ?_, measured _ _ (by norm_num) ?_, ?_, by decide⟩
  · rw [show (3953#i32).val = 3953 by rfl]; norm_num
  · rw [show ((-3953)#i32).val = -3953 by rfl]; norm_num
  · rw [lastMass, lastMass, hp.diagonal, hr.diagonal, hp.offDiagonal, hr.offDiagonal,
      hp.firstPivot, hr.firstPivot, hp.gram, hr.gram, hp.divisor, hr.divisor,
      hp.stiffness, hr.stiffness,
      show mixed (quinticWords (-3953)#i32) = -mixed (quinticWords 3953#i32) by decide,
      Int.cast_neg, neg_sq]
    rfl

end Mhd.LayerCertificate.Pair

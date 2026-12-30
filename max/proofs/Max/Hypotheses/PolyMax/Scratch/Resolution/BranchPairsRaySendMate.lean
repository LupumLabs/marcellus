import Max.Hypotheses.PolyMax.Scratch.Resolution.BranchPairsRaySendCage
import Max.Hypotheses.PolyMax.Diagonal.JointMixedCageTrack

/-! # Why the radial mate is absent from the connected strip test

On the exact symmetric array, transferring a nonzero fraction to
the opposite site of the same radius preserves the entire axial
projection on the normal line. Nevertheless the full field has
no zero there after this transfer. The scalar test misses the motion.
This concerns the symmetric model. It neither rules out off-axis
connections nor decides the count after perturbing the sites.
-/
namespace Max.Hypotheses.PolyMax.Scratch.Resolution.BranchPairsRaySendMate

open Electrostatics BranchArcSystem BranchPairsMoments BranchPairsDirections BranchPairsData
open BranchPairsRaySendPath BranchPairsRaySendShift BranchPairsRaySendMoment
open Diagonal Conditioned.WeakSite
open scoped RealInnerProductSpace

set_option autoImplicit false
noncomputable section

variable {m : ℕ} {u : Idx m → Space} {t h s : ℝ} {i j : Fin (N m)}

theorem radii (good : Good u) (tp : 0 ≤ t) (k : Fin (N m)) (z : ℝ) :
    dist (z • Z) (p u t k) = radius t (slot k) * Real.sqrt (1+z^2) *
      Real.sqrt (1+node (slot k)*BranchPairsScale.arg t z) := by
  obtain ⟨a,b,rfl⟩ := labels k
  rw [show slot (label a b) = a by simp [slot,label]]
  rcases (show b = 0 ∨ b = 1 by omega) with rfl | rfl
  · rw [fst]
    exact BranchPairsAxis.distance tp a z (good.unit a) (good.plane a)
  rw [snd,← smul_neg]
  exact BranchPairsAxis.distance tp a z (by rw [norm_neg,good.unit])
    (by rw [inner_neg_right,good.plane,neg_zero])

theorem zero (good : Good u) (tp : 0 ≤ t) (same : slot i = slot j) (h z : ℝ) :
    jump u t i j (h,z • Z) = 0 := by
  simp only [jump,radii good tp,same,sub_self,mul_zero]

theorem test (good : Good u) (tp : 0 < t) (i j : Fin (N m)) :
    jump u t i j 0 = 0 ↔ slot i = slot j := by
  refine ⟨fun e => by_contra fun ne => active good tp ne e,fun same => ?_⟩
  change jump u t i j (0,0) = 0
  simpa only [zero_smul] using zero good tp.le same 0 0

theorem unchanged (good : Good u) (tp : 0 ≤ t) (same : slot i = slot j) (h s z : ℝ) :
    ⟪Z,field (p u t) (mix (q t h) i j s) (z • Z)⟫ =
      ⟪Z,field (p u t) (q t h) (z • Z)⟫ := by
  rw [projection good,projection good,change,zero good tp same,mul_zero,add_zero]
  rfl

theorem apart (good : Good u) (tp : 0 ≤ t) (same : slot i = slot j) (ne : i ≠ j) :
    p u t i ≠ p u t j := by
  have scale (k : Fin (N m)) : p u t k = radius t (slot k) • p u 0 k := by
    obtain ⟨a,b,rfl⟩ := labels k
    fin_cases b <;> simp [slot,label,p,BranchPairsData.initial]
  rw [scale,scale j,same]
  exact (smul_right_injective Space (positive tp _).ne').ne ((distinct good).ne ne)

theorem no_axis (good : Good u) (tp : 0 ≤ t) (same : slot i = slot j) (ne : i ≠ j)
    (live : q t h i ≠ 0) (move : s ≠ 0) (z : ℝ) :
    field (p u t) (mix (q t h) i j s) (z • Z) ≠ 0 := by
  intro eq
  have scalar := unchanged good tp same h s z
  rw [eq,inner_zero_right,BranchPairsAxis.actual good tp,real_inner_smul_right,
    real_inner_self_eq_norm_sq,BranchSixData.norm_Z,one_pow,mul_one] at scalar
  have was : field (p u t) (q t h) (z • Z) = 0 := by
    rw [BranchPairsAxis.actual good tp,← scalar,zero_smul]
  change JointMixedCageTrack.fieldAt (p u t) (q t h) (merge (q t h) i j) (s,z • Z) = 0 at eq
  rw [JointMixedCageTrack.affine] at eq
  simp only [was,zero_add,sub_zero] at eq
  have last := (smul_eq_zero.mp eq).resolve_left move
  have diff := BranchPairsRaySendCage.change (p u t) (q t h) i j (z • Z)
  rw [last,was,sub_self] at diff
  have inv := congrArg (inverse (q t h i)) (sub_eq_zero.mp diff.symm)
  have off := BranchPairsAxis.off good tp z
  rw [inverse_source live (sub_ne_zero.mpr (off j)),
    inverse_source live (sub_ne_zero.mpr (off i))] at inv
  exact apart good tp same ne (sub_right_injective inv.symm)

end
end Max.Hypotheses.PolyMax.Scratch.Resolution.BranchPairsRaySendMate

import Max.Hypotheses.PolyMax.SignSpread.FoldTangent
import Max.Hypotheses.PolyMax.SignSpread.TraceChart

/-! # Genuine turning on a moving array

The fixed-time part of the bordered derivative is independent of the
motion. If an ordinary fold had zero time acceleration in a normalized
space-time chart, projecting the spatial acceleration onto the tangent
of the unit sphere would give a nonzero kernel of the bordered derivative.
-/
namespace Max.Hypotheses.PolyMax.Scratch.Diagonal.JointWeakDeleteCurve

open Electrostatics Challenge Folds SignSpread Prepared FoldTangent FoldParameter
open FoldAcceleration Topology Filter Set
open scoped RealInnerProductSpace

set_option autoImplicit false
noncomputable section

variable {n : ℕ} {a : ℝ → Path.P n} {u : ℝ} {x v : Space}
  {A : X →L[ℝ] ℝ} {γ : ℝ → X}

def slice (p : Path.P n) (z : Space × Space) := test p z.1 z.2

theorem hold (sm : ContDiff ℝ 1 a) (crit : Critical (a u) x v) (b c : Space) :
    fderiv ℝ (system a) (u,x,v) (0,b,c) =
      fderiv ℝ (slice (a u)) (x,v) (b,c) := by
  have d := ((smooth_system (s := (u,x,v)) sm crit.root.1).differentiableAt
    one_ne_zero).hasFDerivAt.comp (x,v) (hasFDerivAt_prodMk_right u (x,v))
  exact DFunLike.congr_fun d.fderiv.symm (b,c)

theorem fixed (sm : ContDiff ℝ 1 a) (crit : Critical (a u) x v) (i : Fin n) (b c : Space) :
    fderiv ℝ (system a) (u,x,v) (0,b,c) =
      (2*⟪v,c⟫,jacobian (a u).1 (a u).2 x b,
        second (a u).1 (a u).2 x b v + jacobian (a u).1 (a u).2 x c) := by
  have eq : line (a u).1 (a u).2 i 0 = a u := by simp [line,Generic.axis]
  have h : Critical (line (a u).1 (a u).2 i 0) x v := by rwa [eq]
  have known := FoldTangent.fixed h b c
  rw [D,hold (FoldTangent.smooth ..) h,eq] at known
  exact (hold sm crit b c).trans known

theorem smooth (sm : ContDiff ℝ 2 a) (off : ∀ i, x ≠ (a u).1 i) :
    ContDiffAt ℝ 2 (force a) (u,x) := by
  have path : ContDiffAt ℝ 2 (fun z : X => a z.1) (u,x) := sm.contDiffAt.comp _ contDiffAt_fst
  unfold force field
  apply ContDiffAt.sum
  intro i _
  have p := (contDiff_apply ℝ Space i).contDiffAt.comp (u,x) path.fst
  have q := (contDiff_apply ℝ ℝ i).contDiffAt.comp (u,x) path.snd
  exact (q.div ((contDiffAt_snd.dist ℝ p (off i)).pow 3)
    (pow_ne_zero _ (dist_ne_zero.mpr (off i)))).smul (contDiffAt_snd.sub p)

theorem turn (sm : ContDiff ℝ 2 a) (crit : Critical (a u) x v)
    (i : Fin n) (fold : Fold a u x v) (c : Chart (force a) (u,x) v A γ) :
    (acc γ (A (u,x))).1 ≠ 0 := by
  intro flat
  have s := smooth sm crit.root.1
  have s1 : ContDiff ℝ 1 a := sm.of_le (by norm_num)
  let b := (acc γ (A (u,x))).2
  let w := b - ⟪v,b⟫ • v
  have perp : ⟪v,w⟫ = 0 := by
    rw [show w = b - ⟪v,b⟫ • v from rfl,inner_sub_right,real_inner_smul_right,
      real_inner_self_eq_norm_sq,crit.unit,mul_one,sub_self]
  have h := chain c s
  rw [spatial s,show acc γ (A (u,x)) = (0,b) from Prod.ext flat rfl,
    force_fixed s1 crit.root.1] at h
  have di : fderiv ℝ (system a) (u,x,v) (0,v,w) = 0 := by
    rw [fixed s1 crit i,perp,mul_zero,crit.ker,show w = b - ⟪v,b⟫ • v from rfl,
      map_sub,map_smul,crit.ker,smul_zero,sub_zero]
    exact Prod.ext rfl (Prod.ext rfl h)
  have eq : ((0:ℝ),v,w) = 0 := fold.1 (di.trans (map_zero _).symm)
  exact crit.ne (congrArg (fun z : State => z.2.1) eq)

end
end Max.Hypotheses.PolyMax.Scratch.Diagonal.JointWeakDeleteCurve

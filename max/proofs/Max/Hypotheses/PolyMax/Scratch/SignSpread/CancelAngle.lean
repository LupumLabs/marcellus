import Max.Hypotheses.PolyMax.Scratch.SignSpread.CancelModes

/-! # The angle test can simultaneously pass at all selected folds

The reference table is fixed when choosing the common lower angle
threshold. Its finitely many true kernel projections are all nonzero.
This is an eventual statement in the bit depth for this table, with
no uniform rate. Both signs of every physical unit kernel are covered.
-/
namespace Max.Hypotheses.PolyMax.Scratch.SignSpread.CancelAngle

open Electrostatics Challenge Folds StableTip StableSystem CancelSplit Set Filter Topology

set_option autoImplicit false
noncomputable section

open Challenge.Path (P)
open FoldResponse EventBarrier
open scoped RealInnerProductSpace

variable {n K : ℕ} {A : P n} {y : Tip} {i j : Fin n} {x : Space}

def angle (i : Fin n) (A : P n) (y : Tip) :=
  |⟪y.2.2,direction A.1 i y.2.1⟫|

theorem sight (off : x ≠ A.1 i) :
    ContinuousAt (fun a : P n × Space => direction a.1.1 i a.2) (A,x) := by
  have p : Continuous (fun a : P n × Space => a.1.1 i) := by fun_prop
  have d : ContinuousAt (fun a : P n × Space => dist a.2 (a.1.1 i)) (A,x) :=
    continuousAt_snd.dist p.continuousAt
  exact (d.pow 2).smul (((d.pow 3).inv₀ (pow_ne_zero _ (dist_ne_zero.mpr off))).smul
    (continuousAt_snd.sub p.continuousAt))

theorem cont (off : y.2.1 ≠ A.1 i) :
    ContinuousAt (Function.uncurry (angle i)) (A,y) := by
  have d := (sight (A := A) off).comp
    (f := fun a : P n × Tip => (a.1,a.2.2.1))
    (x := (A,y)) (continuousAt_fst.prodMk continuousAt_snd.snd.fst)
  have c : ContinuousAt (fun a : P n × Tip => a.2.2.2) (A,y) := by fun_prop
  exact (c.inner (𝕜 := ℝ) d).abs

theorem large (good : StableTip.Good i A y) :
    ∀ᶠ K : ℕ in atTop, tol K < angle i A y := by
  have off := good.2.2.1.root.1 i
  rw [Prepared.path] at off
  have d := dist_ne_zero.mpr off
  have r := FoldHeight.transverse good.2.2.1 good.2.2.2
  have pos : 0 < angle i A y := by
    rw [angle,direction,real_inner_smul_right]
    exact abs_pos.mpr (mul_ne_zero (pow_ne_zero 2 d) r)
  have l : Tendsto tol atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp (tendsto_pow_atTop_atTop_of_one_lt (by norm_num : (1:ℝ) < 2))
  exact l.eventually_lt_const pos

theorem same (A : P n) (i j : Fin n) (y : Tip) (s : ℝ) :
    angle i.succ (add A j s) y = angle i A y := by
  simp [angle,direction,Polar.ray,add,Record.duplicate]

theorem passes [NeZero n] (good : StableTip.Good i A y)
    (large : tol K < angle i A y) :
    ¬ FoldModes.Failed A.1 A.2 i K y.2.1 0 := by
  rintro ⟨w,hw,small⟩
  have root := good.2.2.1.root
  rw [Prepared.path] at root
  rw [FoldSection.height,(Polar.level.mp root).2] at hw
  change |⟪w,direction A.1 i y.2.1⟫| < tol K at small
  rcases StableSystem.axis (A := A) good.2.2.1 good.2.2.2 hw with e|e
  · rw [e] at small
    exact large.not_ge small.le
  rw [e,inner_neg_left,abs_neg] at small
  exact large.not_ge small.le

end
end Max.Hypotheses.PolyMax.Scratch.SignSpread.CancelAngle

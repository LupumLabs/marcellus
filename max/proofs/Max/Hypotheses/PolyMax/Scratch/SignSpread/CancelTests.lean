import Max.Hypotheses.PolyMax.Scratch.SignSpread.CancelJet

/-! # Two independent failures caused by one unused spectator

The numerator is measured using the full physical array at the
actual arrival time. The denominator is bounded below by one source
that is not being reversed. Scaling this source against an identical
opposite one leaves the numerator exactly fixed before separation.
-/
namespace Max.Hypotheses.PolyMax.Scratch.SignSpread.CancelTests

open Electrostatics Challenge Record StableTip CancelJet CancelSplit Filter Topology Transport

set_option autoImplicit false
noncomputable section

open Challenge.Path (P)
open EventBarrier

variable {n K : ℕ} {A : P n} {y : Tip} {i j : Fin n} {s : ℝ}

def total (i : Fin n) (A : P n) (y : Tip) :=
  dist y.2.1 (A.1 i)^2 * ‖slope i A y‖ + dist y.2.1 (A.1 i)^3 * |bend i A y|

def weight (a b x : Space) := (dist x b ^ 5)⁻¹ *
  EventModel.massTerm x a b

def Small (K : ℕ) (i j : Fin n) (A : P n) (y : Tip) : Prop :=
  total i A y < tol K * (|A.2 j| * weight (A.1 i) (A.1 j) y.2.1)

theorem stable (off : ∀ l, y.2.1 ≠ A.1 l) (h : Small K i j A y) :
    ∀ᶠ a : P n × Tip in 𝓝 (A,y), Small K i j a.1 a.2 := by
  have sd := slopes (A := A) (y := y) off i
  have bd := bends (A := A) (y := y) off i
  have d (l : Fin n) : Continuous (fun a : P n × Tip => dist a.2.2.1 (a.1.1 l)) :=
    by fun_prop
  have c : ContinuousAt (fun a : P n × Tip => total i a.1 a.2) (A,y) :=
    (((d i).continuousAt.pow 2).mul sd.norm).add (((d i).continuousAt.pow 3).mul bd.abs)
  have w : ContinuousAt (fun a : P n × Tip =>
      weight (a.1.1 i) (a.1.1 j) a.2.2.1) (A,y) := by
    have inv := ((d j).continuousAt (x := (A,y))).pow 5 |>.inv₀
      (pow_ne_zero _ (dist_ne_zero.mpr (off j)))
    unfold weight EventModel.massTerm EventModel.r2
    exact inv.mul (((d j).continuousAt.pow 2).mul
      (((d i).continuousAt.pow 2).add ((d j).continuousAt.pow 2)))
  have q : Continuous (fun a : P n × Tip => |a.1.2 j|) := by fun_prop
  exact c.eventually_lt (continuousAt_const.mul (q.continuousAt.mul w)) h

theorem field_eq (h : Allowed i j s) (A : P n) (t : unitInterval) :
    field (add A j s).1 (move (add A j s).2 i.succ t) = field A.1 (move A.2 i t) := by
  simp only [add,CancelSplit.path h,same]

theorem fixed (h : Allowed i j s) (A : P n) (y : Tip) :
    total i.succ (add A j s) y = total i A y := by
  have e : (add A j s).1 i.succ = A.1 i := by simp [add,duplicate]
  simp only [total,e,CancelJet.slope,CancelJet.bend,FoldDetRate.cubic,field_eq h]

theorem large (off : ∀ l, y.2.1 ≠ A.1 l) (spare : i ≠ j) (K : ℕ) :
    ∀ᶠ s in atTop, Small K i.succ 0 (add A j s) y := by
  let m := weight (A.1 i) (A.1 j) y.2.1
  have d := dist_pos.mpr (off i)
  have e := dist_pos.mpr (off j)
  have mp : 0 < m := by
    unfold m weight EventModel.massTerm EventModel.r2
    positivity
  have pos : 0 < tol K * m := by unfold tol; positivity
  filter_upwards [eventually_gt_atTop (total i A y / (tol K * m)),
    eventually_gt_atTop (0:ℝ)] with s big hp
  rw [Small,fixed (.inl spare)]
  have le := (div_lt_iff₀ pos).mp big
  simpa only [add,duplicate,split_zero,Fin.cons_zero,Fin.cons_succ,abs_of_pos hp,m,
    mul_left_comm] using le

end
end Max.Hypotheses.PolyMax.Scratch.SignSpread.CancelTests

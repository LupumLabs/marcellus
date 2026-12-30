import Max.Hypotheses.PolyMax.Scratch.Diagonal.RayShiftWeakEdge

/-! # Every pivot at every fitted cone

The signed price controls the complete lists before maximizing.
The shifted list includes the entire continuous interval of shifts
and all anchor coordinates. Silence of a list is permitted here.
-/

namespace Max.Hypotheses.PolyMax.Scratch.Diagonal.RayShiftWeakRows

open Electrostatics RayRationalFrame RayMomentField RaySignedPlan
open Resolution.SplitScale
open Conditioned (slope)
set_option autoImplicit false
noncomputable section

variable {n l : ℕ} {p : Fin n → Space} {q Q : Fin n → ℝ}
  {x : Space} {ε B : ℝ} {T : Plan n l}

structure Tiny (p : Fin n → Space) (q : Fin n → ℝ) (x : Space) (B : ℝ) : Prop where
  plain : ∀ f, Fits p f x → ∀ r, |RaySeriesFrame.moment p q f r x| < B
  shifted : ∀ f, Fits p f x → ∀ β, RayShiftFrame.Small β →
    ∀ r, |RayShiftPivot.entry p q f β r x| < B

theorem unshifted (h : Tiny p q x B) (a : RaySeriesFrame.Key n) (fit : Fits p a.1 x) :
    |RaySeriesFrame.pivot p q a x| < B := by
  rw [RaySeriesFrame.pivot,abs_mul,show |RayDial.sign a.2.2| = 1 by
    unfold RayDial.sign; split <;> norm_num,one_mul]
  exact h.plain a.1 fit _

theorem shifted (h : Tiny p q x B) (a : RayShiftPivot.Key n) (fit : Fits p a.1 x) :
    |RayShiftPivot.pivot p q a x| < B := by
  rw [RayShiftPivot.pivot,abs_mul,show |RayDial.sign a.2.2.2| = 1 by
    unfold RayDial.sign; split <;> norm_num,one_mul]
  exact h.shifted a.1 fit _ (RayShiftGrid.small a.2.1) _

theorem all [NeZero n] (root : Equilibrium p Q x) (eq : add q T = Q)
    (cheap : 907875 * (slope p q x + edges p T x 3) < ε * slope p Q x) :
    Tiny p Q x (ε * (gap p x * slope p Q x)) := by
  obtain ⟨f,fit⟩ := RayRationalFrame.select root.1
  have gp : 0 < gap p x := (RayShiftTransport.nearest_eq fit).symm ▸ fit.pos.trans_le fit.lower
  have sp : 0 ≤ slope p q x := Finset.sum_nonneg fun _ _ => by positivity
  have ep := RayMomentField.nonneg p T x 3
  have cut (a b : ℝ) (ha : a ≤ 907875) (hb : b ≤ 907875) :
      gap p x * (a * slope p q x + b * edges p T x 3) < ε * (gap p x * slope p Q x) := by
    rw [mul_left_comm ε]
    refine (mul_lt_mul_iff_right₀ gp).mpr (lt_of_le_of_lt ?_ cheap)
    rw [mul_add]
    exact add_le_add (mul_le_mul_of_nonneg_right ha sp) (mul_le_mul_of_nonneg_right hb ep)
  constructor
  · intro f h r
    have a := (RaySeriesScale.bound q h r).trans
      (mul_le_mul_of_nonneg_left (RayRationalField.upper q h) (by norm_num))
    have b := RaySeriesTransport.signed h q T r
    rw [eq] at b
    have le := abs_sub_le (RaySeriesFrame.moment p Q f r x)
      (RaySeriesFrame.moment p q f r x) 0
    rw [sub_zero,sub_zero] at le
    exact (le.trans ((add_le_add b a).trans_eq (by ring :
      _ = gap p x * (10 * slope p q x + 490 * edges p T x 3)))).trans_lt
        (cut _ _ (by norm_num) (by norm_num))
  intro f h β sm r
  rcases r with k|r
  · have a := RayShiftSigned.charge h eq k
    rw [root.2,PiLp.zero_apply,abs_zero,zero_add] at a
    exact a.trans_lt (cut _ _ (by norm_num) (by norm_num))
  have a := RayShiftTransport.ceiling h sm q T r
  rw [eq] at a
  exact a.trans_lt (cut _ _ (by norm_num) le_rfl)

end
end Max.Hypotheses.PolyMax.Scratch.Diagonal.RayShiftWeakRows

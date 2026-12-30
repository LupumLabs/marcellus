import Max.Hypotheses.PolyMax.Scratch.Diagonal.RayShiftRecords

/-! # Normalized value and derivative controls for the shifted approximation

The correction is expanded only after subtracting the moving
anchor term. The first 2n normalized moments bound every higher
coefficient simultaneously with its rate. An exact identity on a
neighborhood of the observation then recovers the full field.
-/

namespace Max.Hypotheses.PolyMax.Scratch.Diagonal.RayShiftVerify

open Electrostatics RayRationalFrame RayShiftPivot RayShiftMoment RayShiftNodes
open RayShiftModel RaySeriesCost RayShiftRecords RaySeriesPower RayRationalJet
open JointProbe Filter Topology Finset
open RaySeriesRecords (smooth)
set_option autoImplicit false
noncomputable section

variable {n d : ℕ} {p : Fin n → Space} {q : Fin n → ℝ} {a : Key n}
  {x : Space} {A : JointApprox.Model (Slot n)}

def share (p : Fin n → Space) (q : Fin n → ℝ) (a : Key n) (i : Fin 3)
    (l : Token n) (x : Space) :=
  coeff p q a.1 (shift a) i l x / pivot p q a x

def error (p : Fin n → Space) (q : Fin n → ℝ) (a : Key n) (d : ℕ) (i : Fin 3) :=
  RaySeriesMixture.rest univ (node p a.1 (shift a)) (share p q a i) (depth (2*n) d)

theorem normalized (i : Fin 3) (k : Fin (2*n)) :
    term univ (node p a.1 (shift a)) (share p q a i) (k.val+1) =
      probe p q a (.inr (i,k)) := by
  funext y
  simp only [term,share,probe,moment,sum_div]
  exact sum_congr rfl fun l _ => by ring

variable [NeZero n]

theorem bound (h : Ready p q a x) (ok : Records p q a d A) (i : Fin 3) (v : Space) :
    Bound x v (bill A x v) (error p q a d i) (1/2^d) := by
  have sm : RayShiftFrame.Small (shift a) := RayShiftGrid.small _
  have ct : (univ : Finset (Token n)).card = 2*n := by
    rw [card_univ,RayShiftModel.card]
  have nodes (l) (_ : l ∈ univ) :
      RaySeriesGrowth.Node x v (bill A x v) (node p a.1 (shift a) l) :=
    ⟨controls h ok v (.inl l),RayShiftDecay.absolute h.cone sm l⟩
  have data (l) (_ : l ∈ univ) : DifferentiableAt ℝ (share p q a i l) x := by
    obtain ⟨B,_,source⟩ := RayShiftCost.amplitude (p := p) (q := q) (f := a.1) sm i l
    unfold share
    simp only [div_eq_mul_inv]
    exact (smooth (Q := B) source (half_open h)).mul
      ((smooth ok.scale (half_open h)).inv h.pos.ne')
  have start (k : ℕ) (lt : k < (univ : Finset (Token n)).card) :
      Bound x v (bill A x v)
        (term univ (node p a.1 (shift a)) (share p q a i) (k+1)) 1 := by
    let j : Fin (2*n) := ⟨k,lt.trans_eq ct⟩
    rw [normalized (a := a) i j]
    exact controls h ok v (.inr (i,j))
  have result := RaySeriesEstimate.estimate (by unfold bill; positivity) nodes
    (fun l _ => (by norm_num : (0:ℝ) ≤ 1/64).trans (interval h.cone sm l).1) data start d
  rw [ct] at result
  exact result

theorem identity (h : Ready p q a x) (ok : Records p q a d A) (i : Fin 3) :
    ∀ᶠ y in 𝓝 x, field p q y i = ratio (A.P i) y + ratio A.G y * error p q a d i y := by
  have off (j) : x ≠ p j := dist_pos.mp (rpos h.cone j)
  have sm : RayShiftFrame.Small (shift a) := RayShiftGrid.small _
  filter_upwards [patch_open h ok,eventually_all.mpr fun j => continuousAt_id.eventually_ne
    (off j)] with y live away
  rw [RayShiftAnchor.expand q live.1 sm away,(ok.source i y live.1).2,
    (ok.scale y live.1).2,lead,error,RaySeriesMixture.rest,add_assoc,mul_sum,
    ← sum_add_distrib]
  congr 1
  refine sum_congr rfl fun l _ => ?_
  rw [share,Function.comp_apply,RayRationalSeries.residual,← mul_assoc,
    mul_div_cancel₀ _ live.2.ne']
  ring

theorem fits (h : Ready p q a x) (ok : Records p q a d A) :
    JointApprox.Fits A (1/2^d) p q x (error p q a d) := by
  refine ⟨fun i => (ok.source i x h.cone.pos).1,(ok.scale x h.cone.pos).1,?_,
    h.pos.trans_eq (ok.scale x h.cone.pos).2.symm,identity h ok,
    fun i => (bound h ok i 0).diff,fun i => (bound h ok i 0).size,
    fun i v => (bound h ok i v).rate⟩
  exact fun j => (readings h ok j).imp_right fun le => le.trans (by norm_num)

end
end Max.Hypotheses.PolyMax.Scratch.Diagonal.RayShiftVerify

import Max.Hypotheses.PolyMax.Scratch.Diagonal.JointWeakDeleteVoltage

/-! # An actual singular equilibrium between paired orientations

For each matched pair the connected moving set contains either a
singular equilibrium at strictly positive time or a disappearing pole
on which the terminal rest field vanishes. If the terminal equilibrium
and pole tests are both clear then the event occurs at an interior
level with all strengths active, unchanged net and fixed positions.

Different pairs need not yet have distinct witnesses. No simple-fold
or regular-path accessibility conclusion is assumed here.
-/
namespace Max.Hypotheses.PolyMax.Scratch.Diagonal.JointWeakDeleteObstacle

open Electrostatics Set
open JointWeakDeleteSpine JointWeakDeleteClock JointWeakDeleteResidue JointWeakDeleteVoltage
open JointWeakDeleteTips JointWeakDeleteMerge JointWeakDeletePairs JointWeakDeleteHull
open JointWeakDeleteContact JointWeakDeleteIndex

set_option autoImplicit false
noncomputable section

variable {n k : ℕ} {p : Fin n → Space} {q Q : Fin n → ℝ} {i j : Fin n} {x y : Space}

def Clear (p : Fin n → Space) (Q : Fin n → ℝ) :=
  Regular p Q ∧ ∀ l, Q l = 0 → field p Q (p l) ≠ 0

def Bad (p : Fin n → Space) (q Q : Fin n → ℝ) (w : ℝ × Space) :=
  (Equilibrium p (load q Q w.1) w.2 ∧ jac p (load q Q w.1) w.2 = 0) ∨
    (w.1 = 1 ∧ ∃ l, w.2 = p l ∧ Q l = 0 ∧ field p Q w.2 = 0)

theorem not_regular (r : Regular p q) (h : Equilibrium p q y) : jac p q y ≠ 0 :=
  (LinearEquiv.ofBijective (fderiv ℝ (field p q) y).toLinearMap (r y h).2).isUnit_det'.ne_zero

theorem critical (hp : Function.Injective p) (active : ∀ l, q l ≠ 0)
    (r : Regular p q) (dir : Directed q i j)
    (hy : y ∈ hull p q (merge q i j) x) (vanish : voltage p q (merge q i j) y = 0) :
    0 < clock p q (merge q i j) y ∧ Bad p q (merge q i j) (lift p q (merge q i j) y) := by
  by_cases off : ∀ l, y ≠ p l
  · have bad : jac p (load q (merge q i j) (clock p q (merge q i j) y)) y = 0 := by
      rw [voltage,if_pos off] at vanish
      exact (mul_eq_zero.mp vanish).resolve_left (pos off).ne'
    have eq : Equilibrium p (load q (merge q i j) (clock p q (merge q i j) y)) y :=
      ⟨off,(field_load ..).trans (along hy off)⟩
    refine ⟨lt_of_le_of_ne (unit ..).1 ?_,Or.inl ⟨eq,bad⟩⟩
    intro start
    rw [← start] at eq bad
    simp only [load,zero_smul,add_zero] at eq bad
    exact not_regular r eq bad
  push Not at off
  obtain ⟨l,rfl⟩ := off
  exact ⟨by rw [end_time]; norm_num,
    Or.inr ⟨end_time ..,l,rfl,lost hp active dir hy,(pole_zero hp (active l)).mp vanish⟩⟩

theorem between (hp : Function.Injective p) (active : ∀ l, q l ≠ 0)
    (mass : (∑ k, q k) ≠ 0) (r : Regular p q) (dir : Directed q i j)
    (C : Contact p q i j k) (a : Fin k) :
    ∃ w ∈ spine p q (merge q i j) (C.f a), 0 < w.1 ∧ Bad p q (merge q i j) w := by
  obtain ⟨hx,hy⟩ := C.roots a
  have lo := mul_neg_of_pos_of_neg (pos hy.1) (C.signs a).2
  have hi := mul_pos (pos hx.1) (C.signs a).1
  rw [← first hy (merge q i j)] at lo
  rw [← first hx (merge q i j)] at hi
  obtain ⟨z,hz,h⟩ := (JointWeakDeleteHull.connected mass (net q i j) (C.f a)).intermediate_value
    (C.join a) (at_start hp dir.ne (active i) hx)
    (JointWeakDeleteVoltage.continuous hp active dir _)
    (Set.mem_Icc.mpr ⟨lo.le,hi.le⟩)
  exact ⟨lift p q (merge q i j) z,⟨z,hz,rfl⟩,critical hp active r dir hz h⟩

theorem interior (hp : Function.Injective p) (active : ∀ l, q l ≠ 0)
    (mass : (∑ k, q k) ≠ 0) (r : Regular p q) (dir : Directed q i j)
    (clean : Clear p (merge q i j)) (C : Contact p q i j k) (a : Fin k) :
    ∃ w ∈ spine p q (merge q i j) (C.f a), w.1 ∈ Ioo (0:ℝ) 1 ∧
      Equilibrium p (load q (merge q i j) w.1) w.2 ∧
      jac p (load q (merge q i j) w.1) w.2 = 0 ∧
      (∀ l, load q (merge q i j) w.1 l ≠ 0) ∧
      (∑ l, load q (merge q i j) w.1 l) = ∑ l, q l := by
  obtain ⟨w,hw,positive,bad⟩ := between hp active mass r dir C a
  obtain ⟨range,_⟩ := JointWeakDeleteSpine.subset hp active dir _ hw
  rcases bad with ⟨root,sing⟩ | ⟨_,l,site,lost,zero⟩
  · have before : w.1 < 1 := by
      refine lt_of_le_of_ne range.2 fun done => ?_
      simp only [load,done,one_smul,add_sub_cancel] at root sing
      exact not_regular clean.1 root sing
    exact ⟨w,hw,⟨positive,before⟩,root,sing,nonzero active dir ⟨range.1,before⟩,no_loss ..⟩
  exact (clean.2 l lost (site ▸ zero)).elim

end
end Max.Hypotheses.PolyMax.Scratch.Diagonal.JointWeakDeleteObstacle

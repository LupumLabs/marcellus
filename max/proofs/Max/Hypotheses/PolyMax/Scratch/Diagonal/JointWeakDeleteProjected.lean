import Max.Hypotheses.PolyMax.Scratch.Diagonal.JointWeakDeleteLinear

/-! # Inverting only the actual displacement

The centre test solves one linear equation. Its solution can be
short even for a poorly conditioned root, when the actual transferred
force misses the weak direction. The derivative allowance is linear
in the weakest gain. The conclusion concerns the same named root
at every real transfer fraction, including the endpoint.
-/
namespace Max.Hypotheses.PolyMax.Scratch.Diagonal.JointWeakDeleteProjected

open Electrostatics Conditioned Resolution.SplitScale JointWeakDeleteRoute
open JointWeakDeleteMerge JointWeakDeleteFlight JointWeakDeleteSignal
open JointWeakDeleteLinear

set_option autoImplicit false
noncomputable section

variable {n L : ℕ} [NeZero n] {p : Fin n → Space} {q Q : Fin n → ℝ}
  {x y : Space} {i j : Fin n}

def Short (p : Fin n → Space) (q Q : Fin n → ℝ) (x : Space) (L : ℕ) :=
  ∃ u, fderiv ℝ (field p q) x u = field p Q x - field p q x ∧
    2 * ‖u‖ ≤ reach p x L

theorem scale (small : Short p q Q x L) (t : unitInterval) :
    Short p q (w q Q t) x L := by
  obtain ⟨u,eq,le⟩ := small
  exact ⟨t.val • u,by rw [map_smul,eq,JointWeakDeleteTransfer.change],
    (mul_le_mul_of_nonneg_left (JointWeakDeleteTransfer.scale t u) (by norm_num)).trans le⟩

theorem boundary (active : ∃ i, q i ≠ 0) (root : Equilibrium p q x)
    (gain : Gain p q x L) (small : Short p q Q x L) (h : Controlled p q Q x L)
    (edge : dist x y = reach p x L) : field p Q y ≠ 0 := by
  obtain ⟨u,eq,le⟩ := small
  intro zero
  have short : dist x y ≤ 2 * reach p x L := by linarith [reach_pos root.1 L]
  have e := Resolution.SplitScale.error active root.1 (centre root.1 L) short
  have lip := JointWeakDeleteLinear.lipschitz root.1 h edge.le
  let D := fderiv ℝ (field p q) x
  have iden : D (y-x+u) =
      -(field p q y - field p q x - D (y-x)) -
        ((field p Q y - field p q y) - (field p Q x - field p q x)) := by
    unfold D
    rw [map_add,eq,zero,root.2]
    abel
  have norm := norm_sub_le (-(field p q y - field p q x - D (y-x)))
    ((field p Q y - field p q y) - (field p Q x - field p q x))
  rw [← iden,norm_neg] at norm
  have upper := (gain (y-x+u)).trans (mul_le_mul_of_nonneg_left norm (by positivity))
  have lo := norm_sub_le (y-x+u) u
  rw [add_sub_cancel_right,← dist_eq_norm y x,dist_comm y x] at lo
  have sp := slope_pos active root.1
  have lower := mul_le_mul_of_nonneg_left
    (show dist x y / 2 ≤ ‖y-x+u‖ by linarith only [lo,le,edge]) sp.le
  have pos := mul_pos sp (edge.symm ▸ reach_pos root.1 L : 0 < dist x y)
  unfold D at upper
  linarith only [upper,lower,e,lip,pos]

theorem guarded (active : ∃ i, q i ≠ 0) (root : Equilibrium p q x)
    (gain : Gain p q x L) (small : Short p q Q x L) (h : Controlled p q Q x L) :
    Guarded p q Q x (reach p x L) := by
  have pos := reach_pos root.1 L
  refine ⟨pos,fun _ near => off_near root.1 (by linarith),?_⟩
  intro t y near zero
  have ht := JointWeakDeleteLinear.scale root.1 h t
  exact ⟨near.lt_of_ne fun e => boundary active root gain (scale small t) ht e zero,
    invertible active root.1 gain near ht⟩

theorem projected (active : ∃ i, q i ≠ 0) (root : Equilibrium p q x)
    (gain : Gain p q x L) (small : Short p q (merge q i j) x L)
    (price : 2^(L+12) * signal p q i j x ≤ gap p x * slope p q x) :
    Guarded p q (merge q i j) x (reach p x L) :=
  guarded active root gain small (JointWeakDeleteLinear.cost root.1 price)

end
end Max.Hypotheses.PolyMax.Scratch.Diagonal.JointWeakDeleteProjected

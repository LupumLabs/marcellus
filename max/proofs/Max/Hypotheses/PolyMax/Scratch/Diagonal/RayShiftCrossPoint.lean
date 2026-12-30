import Max.Hypotheses.PolyMax.Scratch.Diagonal.RayShiftCrossTarget
import Max.Hypotheses.PolyMax.Scratch.Diagonal.JointWeakDeleteClaim

/-! # The first crossing is regular and belongs to the starting zero

At its first weak point the actual regular lift meets a live wall for
every failing cone. That wall may also be a cone boundary. The spatial
point is strictly closer to the original equilibrium than to any other
equilibrium, even when rays from different starts use different bearings.
The two field-height bounds use exactly the scale at the start.
-/
namespace Max.Hypotheses.PolyMax.Scratch.Diagonal.RayShiftCrossPoint

open Electrostatics Resolution.SplitScale RayTrace RayAngle RaySurface JointWeak JointWeakFloor
open RayShiftCrossScale RayShiftCrossTarget JointWeakDeleteClaim

set_option autoImplicit false
noncomputable section

variable {n L M d : ℕ} [NeZero n] {p : Fin n → Space} {q : Fin n → ℝ}
  {x y : Space} {τ : ℝ} {a : Plane}

structure Event (p : Fin n → Space) (q : Fin n → ℝ) (τ : ℝ) (L d : ℕ) (x : Space)
    (a : Plane) (y : Space) : Prop where
  first : ∃ v, 0 < v ∧ (v,y) ∈ route p q x (target p q x d a) ∧
    ∀ t < v, ∀ z, (t,z) ∈ route p q x (target p q x d a) → z ∉ weak p q τ d
  regular : Level.Regular p q (field p q y) y
  loss : y ∈ weak p q τ d
  equality : ∀ f, Dim p q τ d f y → ∃ i,
    JointWallArea.Live p q (JointWeakWall.wall p q τ d f i) ∧
    JointWall.value p q (JointWeakWall.wall p q τ d f i) y = 0
  location : dist x y < reach p x L
  point : Owns p q x y
  bearing : angle (field p q y) = a
  positive : 0 < field p q y 0
  lower : τ * size p q x ≤ 1500 * 2^d * field p q y 0
  upper : field p q y 0 ≤ heightAt p q x d

theorem crossing (floor : Floor p q τ) (root : Nondegenerate p q x) (g : Gain p q x L)
    (cap : ‖dir a‖ ≤ 2 * 2^M) (hd : 2*L+32+M ≤ d) : ∃ y, Event p q τ L d x a y := by
  obtain ⟨z,hit,bad,_⟩ := end_loss floor root g cap hd
  obtain ⟨v,y,vp,_,path,loss,min,eq⟩ :=
    JointWeakFirst.first (initial floor root.1 d) hit bad
  have act := active floor
  have near := RayShiftCrossLift.inside act root.1 g (small floor root.1.1 cap hd) path
  have endpt : 0 < target p q x d a 0 := by
    rw [head]
    exact positive act root.1.1 d
  have val : field p q y 0 = (v:ℝ) * heightAt p q x d := by
    rw [FlowLift.signed path,PiLp.smul_apply,smul_eq_mul,head]
  have live : 0 < field p q y 0 := val.symm ▸ mul_pos (show 0 < (v:ℝ) from vp)
    (positive act root.1.1 d)
  have reg := FlowCrossing.regular path
  refine ⟨y,⟨v,vp,path,min⟩,⟨reg.off,rfl,reg.bij⟩,loss,eq,near,
    inside act root.1 g near.le,?_,live,amount floor root.1.1 near.le loss,?_⟩
  · exact (FlowLift.on path endpt live).trans (direction floor root.1.1 _ _)
  exact val.trans_le (mul_le_of_le_one_left (positive act root.1.1 d).le v.property.2)

theorem visible (floor : Floor p q τ) (root : Nondegenerate p q x)
    (h : Event p q τ L d x a y) (sq : a ∈ RayBudget.square) :
    a ∈ JointWeakEntry.exposed p q τ d x := by
  obtain ⟨v,_,path,_⟩ := h.first
  exact ⟨sq,target p q x d a,by rw [head]; exact positive (active floor) root.1.1 d,
    direction floor root.1.1 d a,v,y,path,h.loss⟩

theorem spatial {b : Plane} {z : Space} (rx : Equilibrium p q x) (rz : Equilibrium p q z)
    (ex : Event p q τ L d x a y) (ez : Event p q τ L d z b y) : x = z ∧ a = b :=
  ⟨unique rx rz ex.point ez.point,ex.bearing.symm.trans ez.bearing⟩

end
end Max.Hypotheses.PolyMax.Scratch.Diagonal.RayShiftCrossPoint

import Max.Hypotheses.PolyMax.Scratch.Diagonal.JointMixedRoot
import Max.Hypotheses.PolyMax.Scratch.Diagonal.JointTailAxis

/-! # Moment bounds on every original root of positive angular weight

One remaining arrival puts its own named start in a crowded
component. The two derivative bounds apply simultaneously at that
start for every transverse eigenaxis. No lower bound on angular
weight and no hypothesis on the transfer receiver are needed.
-/
namespace Max.Hypotheses.PolyMax.Scratch.Diagonal.RayPruneProjectionWeight

open Electrostatics Level JointTailCensus JointWeakFloor JointPolynomialCrowd
open Resolution.SplitScale Resolution.BranchCone Resolution.BranchEigen
open Resolution.BranchMoment Conditioned JointMixedRoot RayPartition
open scoped ENNReal

set_option autoImplicit false
noncomputable section

variable {n m L W : ℕ} [NeZero n] {p : Fin n → Space} {q : Fin n → ℝ}
  {z : Fin m → Space} {x e : Space} {τ : ℝ}

theorem occupied (s : Sample p q 0 z) (hx : x ∈ rows s)
    (pos : 0 < JointMixedRoot.weight s τ x) :
    ∃ i y, x = z i ∧ y ∈ remaining s τ ∧ JointTailNamed.arrives s i y := by
  obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp hx
  rcases (trace p q (remaining s τ) (z i)).eq_empty_or_nonempty with none | ⟨y,mem,arr⟩
  · simp [JointMixedRoot.weight,none,RayApart.charge,number] at pos
  exact ⟨i,y,rfl,mem,arr⟩

theorem crowded (hn : 128 ≤ n) (hp : Function.Injective p) (hq : ∀ i, q i ≠ 0)
    (floor : Floor p q τ) (s : Sample p q 0 z) (hx : x ∈ rows s)
    (pos : 0 < JointMixedRoot.weight s τ x)
    (fine : 2*L + 4*W + 94 ≤ 2^JointPolynomialCrowd.level n) :
    ¬Gain p q x (L+2*W+34) ∧
      ∀ e, Axis p q x e → Transverse p q x e L →
        Weak p q x e (L+2*W+31) ∧
        (2:ℝ)^W * (gap p x * |moment p q x e e|) < slope p q x := by
  obtain ⟨i,y,rfl,mem,arr⟩ := occupied s hx pos
  obtain ⟨many,inc⟩ := large hn hp hq floor s mem
  have more := (show 2 ≤ n from by omega).trans
    (Nat.le_self_pow (show 51 ≠ 0 by decide) n)
  exact JointTailAxis.every ⟨0,hq 0⟩ s fine (more.trans_lt many)
    (inc i arr ⟨_,subset_closure (JointTailLong.start s i y),rfl⟩)

end
end Max.Hypotheses.PolyMax.Scratch.Diagonal.RayPruneProjectionWeight

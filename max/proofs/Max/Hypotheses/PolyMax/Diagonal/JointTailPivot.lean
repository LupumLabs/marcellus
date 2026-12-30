import Max.Hypotheses.PolyMax.Diagonal.JointTailTrace
import Max.Hypotheses.PolyMax.Diagonal.JointTailGrid

/-! # Activate a section at a regular observation on an unpaid lift

Use the inverse obstruction at the observation itself. The Coulomb
Jacobian is symmetric and traceless, so outside full collapse a
transverse eigenframe exists. On a sufficiently tilted bearing its
two-sided section must be available at this very observation.
-/
namespace Max.Hypotheses.PolyMax.Diagonal.JointTailPivot

open Electrostatics Level RaySurface RayAngle RayTrace RayIntegral RayAtlas
open Resolution Resolution.SplitScale Resolution.BranchEigen Resolution.BranchCone
open Resolution.BranchCuspImplicit JointTailNamed JointTailPlane JointTailChord
open JointTailSlice JointTailTrace JointTailGrid JointWeakFloor RayShiftMixedRate
open Set Filter Topology
open scoped RealInnerProductSpace

set_option autoImplicit false
noncomputable section

variable {n m d b L K M : ℕ} [NeZero n] {p : Fin n → Space} {q : Fin n → ℝ}
  {z : Fin m → Space} {a : Plane} {j : Fin m} {x y e v : Space}
  {u : unitInterval} {C τ : ℝ}

omit [NeZero n] in
theorem failure (reg : Function.Bijective (fderiv ℝ (field p q) x))
    (sq : a ∈ RayBudget.square) (bad : a ∉ RayShiftMixed.directions p q x (M+(M+1))) :
    ¬ Gain p q x M := by
  intro gain
  obtain ⟨w,eq⟩ := reg.2 (dir a)
  obtain ⟨add,cost⟩ := RayShiftMixedCost.zero p q x
  apply bad
  refine RayShiftMixed.dyadic (L := M) (m := M+1) sq add ?_ eq ?_
  · rw [cost]
    exact gain
  rw [cost,pow_succ]
  have h := gain w
  rw [eq] at h
  exact h.trans (mul_le_mul_of_nonneg_left (RayRows.narrow sq) (by positivity))

theorem weak (hp : Function.Injective p) (hq : ∀ i, q i ≠ 0)
    (h : Floor p q τ) (bounds : Bounds C) (fee : C ≤ 2^b)
    (hd : 2*M+b+38 ≤ d) (s : Sample p q 0 z) (mem : y ∈ core s τ d)
    (arr : arrives s j y) (obs : (u,x) ∈ route p q (z j) (field p q y))
    (axis : Axis p q x e) (trans : Transverse p q x e L) (le : L ≤ M) :
    Weak p q x e M := by
  have bad := difficult (k := M+3+(M+3+1)) hp hq h bounds fee (by omega) s mem
  have reg := FlowCrossing.regular obs
  by_contra strong
  exact failure reg.bij mem.1.2.1 (bad.2 j arr x ⟨(u,x),subset_closure obs,rfl⟩)
    (gain ⟨0,hq 0⟩ reg.off axis trans le strong)

theorem active (hp : Function.Injective p) (hq : ∀ i, q i ≠ 0)
    (h : Floor p q τ) (bounds : Bounds C) (fee : C ≤ 2^b)
    (hd : 2 * bits L K+b+38 ≤ d) (s : Sample p q 0 z) (mem : y ∈ core s τ d)
    (arr : arrives s j y) (obs : (u,x) ∈ route p q (z j) (field p q y))
    (axis : Axis p q x e) (trans : Transverse p q x e L)
    (tilt : Tilt e (bearing p q y) K) : Chart p q x e (bearing p q y) L K :=
  ⟨⟨0,hq 0⟩,(FlowCrossing.regular obs).off,trans,
    weak hp hq h bounds fee hd s mem arr obs axis trans (by unfold bits; omega),
    mem.1.2.1,tilt⟩

omit [NeZero n] in
/-- A strict far visit may first be given as a limit. -/
theorem far {f : Space → ℝ} (ct : Continuous f) {B : ℝ}
    (hv : v ∈ path p q x y) (lt : B < f v) :
    ∃ w ∈ route p q x y, B < f w.2 := by
  obtain ⟨w,hw,rfl⟩ := hv
  exact ((mem_closure_iff_frequently.mp hw).and_eventually
    ((ct.comp continuous_snd).continuousAt.eventually (lt_mem_nhds lt))).exists

end
end Max.Hypotheses.PolyMax.Diagonal.JointTailPivot

import Max.Hypotheses.PolyMax.Scratch.Diagonal.JointTailChart

/-! # One well-conditioned observation rules out a critical terminal

At any position of a connected set, allow the transport plan to be
chosen after the direction and the observation are known. A successful
inverse test at just one position forces the Jacobian to be invertible
at every position of the set. No simplicity of a terminal is assumed.
-/
namespace Max.Hypotheses.PolyMax.Scratch.Diagonal.JointTailMotion

open Electrostatics RaySurface RayAngle RayTrace JointWeakFloor JointWeakUse
open Resolution.SplitScale Resolution.BranchCuspImplicit RaySignedPlan
open RayShiftMixedCost RayShiftMixedRate RayShiftMixedBall RayShiftMixedTravel
open JointTailChart Set Filter MeasureTheory
open scoped ENNReal Classical

set_option autoImplicit false
noncomputable section

variable {n l b d k : ℕ} [NeZero n] {p : Fin n → Space} {q u : Fin n → ℝ}
  {T : Plan n l} {x y : Space} {X : Set Space} {a : Plane} {τ C : ℝ}

theorem regular (tr : Trace p q τ d a X) (h : Floor p q τ) (bounds : Bounds C)
    (fee : C ≤ 2^b) (hd : k+b+31 ≤ d) (hx : x ∈ X) (eq : add u T = q)
    (fit : Fits p q x (cost p u T x) k a) :
    ∀ y ∈ X, Function.Bijective (fderiv ℝ (field p q) y) := by
  obtain ⟨β,bp,le,low,w,inv,small⟩ := fit.test
  have off := tr.off x hx
  have pos := JointTailChart.positive tr h (by omega) eq hx
  have ctrl := around bounds off pos eq bp le low
  let R := radius p x C β
  have rp : 0 < R := ctrl.rp
  have inside : R ≤ gap p x / 4 := (RayShiftMixedBall.range bounds off bp le).2
  have upper := short bounds fee hd off pos bp small
  have start := heights tr h (by omega) eq hx hx
    (show dist x x ≤ gap p x / 4 by rw [dist_self]; exact rp.le.trans inside)
  have no (v) (hv : v ∈ X) (edge : dist x v = R) : False := by
    have other := heights tr h (by omega) eq hx hv (edge.le.trans inside)
    exact upper.not_ge (edge.symm.trans_le
      (chord ctrl edge.le inv tr hx hv start.le other.le))
  intro y hy
  apply RayShiftMixedControl.regular ctrl
  by_contra! far
  have cont : Continuous (fun v => dist x v) := continuous_const.dist continuous_id
  obtain ⟨v,hv,edge⟩ := tr.connected.intermediate_value hx hy cont.continuousOn
    (show R ∈ Icc (dist x x) (dist x y) from ⟨by rw [dist_self]; exact rp.le,far.le⟩)
  exact no v hv edge

theorem obstruction (tr : Trace p q τ d a X) (h : Floor p q τ) (bounds : Bounds C)
    (fee : C ≤ 2^b) (hd : k+b+31 ≤ d) (hy : y ∈ X) (sing : Discriminant.critical p q y) :
    ∀ x ∈ X, a ∉ RayShiftMixed.directions p q x k := by
  rintro x hx ⟨_,l,w,T,eq,fit⟩
  exact (det_ne_iff_bijective _).mpr (regular tr h bounds fee hd hx eq fit y hy) sing.2

theorem inverse (tr : Trace p q τ d a X) (h : Floor p q τ) (bounds : Bounds C)
    (fee : C ≤ 2^b) (hd : k+b+31 ≤ d) (hy : y ∈ X) (sing : Discriminant.critical p q y)
    (sq : a ∈ RayBudget.square) (hx : x ∈ X) (eq : add u T = q)
    {β : ℝ} (bp : 0 < β) (le : β ≤ 1) (low : ∀ v, β * cost p u T x * ‖v‖ ≤ ‖J p q x v‖)
    {w : Space} (inv : J p q x w = dir a) : 2^k * β < cost p u T x * ‖w‖ := by
  by_contra! small
  exact obstruction tr h bounds fee hd hy sing x hx
    ⟨sq,l,u,T,eq,⟨β,bp,le,low,w,inv,small⟩⟩

end
end Max.Hypotheses.PolyMax.Scratch.Diagonal.JointTailMotion

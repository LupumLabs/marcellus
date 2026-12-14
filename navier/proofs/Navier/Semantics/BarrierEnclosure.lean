import Navier.Semantics.PolynomialRestriction
import Navier.Semantics.DiffusionEnclosure
import Navier.Semantics.MovingReconstruction

/-! Polynomial endpoint bounds for a spatially varying diffusion coefficient.

The real coefficient operations do not establish Rust loop correspondence.
-/

namespace Navier.Semantics.BarrierEnclosure

open BernsteinEnclosure

noncomputable section

def residualGrid {n m : ℕ} (f g : Grid n m) (coefficient : ℝ) : Grid n m :=
  fun i j => f i j - coefficient * g i j

theorem residualGrid_value {n m : ℕ} (f g : Grid n m) (coefficient t y : ℝ) :
    powerValue (residualGrid f g coefficient) t y =
      powerValue f t y - coefficient * powerValue g t y := by
  simp only [powerValue, residualGrid, sub_mul, Finset.sum_sub_distrib,
    Finset.mul_sum, mul_assoc]

theorem residual_box {n m : ℕ} (f g : Grid n m)
    (t0 t1 y0 y1 lower upper coefficient low high t y : ℝ)
    (ht : t ∈ Set.Icc t0 t1) (hy : y ∈ Set.Icc y0 y1)
    (hc : coefficient ∈ Set.Icc lower upper)
    (hl : ∀ i j, tensorControls
      (restrictTensor (residualGrid f g lower) t0 (t1 - t0) y0 (y1 - y0)) i j ∈
      Set.Icc low high)
    (hu : ∀ i j, tensorControls
      (restrictTensor (residualGrid f g upper) t0 (t1 - t0) y0 (y1 - y0)) i j ∈
      Set.Icc low high) :
    powerValue f t y - coefficient * powerValue g t y ∈ Set.Icc low high := by
  have hlow := box_hull (residualGrid f g lower) t0 t1 y0 y1 low high t y ht hy hl
  have hhigh := box_hull (residualGrid f g upper) t0 t1 y0 y1 low high t y ht hy hu
  rw [residualGrid_value] at hlow hhigh
  exact residual_between_endpoints _ _ _ _ _ _ _ hc hlow hhigh

theorem radial_residual_box {n m : ℕ} (f g : Grid n m)
    (t0 t1 y0 y1 low high t y x lower upper : ℝ)
    (lo : DiffusionEnclosure.RootBracket lower) (hi : DiffusionEnclosure.RootBracket upper)
    (ht : t ∈ Set.Icc t0 t1) (hy : y ∈ Set.Icc y0 y1)
    (hx : 3 * x ∈ Set.Icc lower upper)
    (hl : ∀ i j, tensorControls
      (restrictTensor (residualGrid f g (lo.low ^ 4)) t0 (t1 - t0) y0 (y1 - y0)) i j ∈
      Set.Icc low high)
    (hu : ∀ i j, tensorControls
      (restrictTensor (residualGrid f g (hi.high ^ 4)) t0 (t1 - t0) y0 (y1 - y0)) i j ∈
      Set.Icc low high) :
    powerValue f t y - Real.rpow (3 * x) ((4 : ℝ) / 3) * powerValue g t y ∈
      Set.Icc low high := by
  exact residual_box f g t0 t1 y0 y1 _ _ _ low high t y ht hy
    (DiffusionEnclosure.between_brackets lo hi hx) hl hu

theorem graph_box_hull (c : MovingReconstruction.Coefficients)
    (t0 t1 y0 y1 low high t y : ℝ)
    (ht : t ∈ Set.Icc t0 t1) (hy : y ∈ Set.Icc y0 y1)
    (hb : ∀ i j, tensorControls (restrictTensor c t0 (t1 - t0) y0 (y1 - y0)) i j ∈
      Set.Icc low high) : MovingReconstruction.graph c t y ∈ Set.Icc low high := by
  exact box_hull c t0 t1 y0 y1 low high t y ht hy hb

end
end Navier.Semantics.BarrierEnclosure

/-- info: 'Navier.Semantics.BarrierEnclosure.residual_box' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.BarrierEnclosure.residual_box

/-- info: 'Navier.Semantics.BarrierEnclosure.radial_residual_box' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.BarrierEnclosure.radial_residual_box

/-- info: 'Navier.Semantics.BarrierEnclosure.graph_box_hull' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.BarrierEnclosure.graph_box_hull

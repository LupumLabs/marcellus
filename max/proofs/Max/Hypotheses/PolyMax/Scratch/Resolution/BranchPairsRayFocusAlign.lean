import Max.Hypotheses.PolyMax.Scratch.Resolution.BranchPairsRayFocusReflect

/-! # One fixed nearest label for the full angular square

Since the inverse kills the vertical axis, the directional sign
test is affine in the first bearing coordinate alone. Reflection
fixes its intercept and reverses its slope. Choosing a sign and a
reflection therefore suffices for the entire square at once.
-/

namespace Max.Hypotheses.PolyMax.Scratch.Resolution.BranchPairsRayFocusAlign

open Electrostatics BranchArcSystem BranchCircleInverse BranchPairsMoments BranchPairsData
open BranchPairsDirections BranchPairsChart BranchPairsRayFocusGap BranchPairsRayWeakMove
open BranchPairsRayFocusReflect Diagonal RaySurface RayAngle
open Filter Topology
open scoped RealInnerProductSpace

set_option autoImplicit false
noncomputable section

variable {m L K : ℕ} {u : Idx m → Space}

def Facing (C : Model u L) (k : Fin 2) :=
  ∀ d : Plane, 0 ≤ d.1 → 0 ≤ ⟪tip u k,C.B (dir d)⟫

theorem choose (C : Model u L) (D : Model (flip ∘ u) K) :
    (∃ k, Facing C k) ∨ (∃ k, Facing D k) := by
  let v := u (Fin.last m)
  let A := ⟪v,C.B X⟫
  let b := ⟪v,C.B Y⟫
  have flipX : D.B X = flip (C.B X) := by simpa only [first] using inverse C D X
  have flipY : D.B Y = -flip (C.B Y) := by
    have step := inverse C D Y
    rw [second,map_neg] at step
    rw [← step,neg_neg]
  have decomp (d : Plane) : dir d = X + d.1 • Y + d.2 • Z := by
    ext j
    fin_cases j <;> simp [dir,X,Y,Z,BranchCircleData.u,BranchCircleSystem.axis,
      BranchCircleData.e]
  have left (d : Plane) : ⟪v,C.B (dir d)⟫ = A + d.1 * b := by
    rw [decomp,map_add,map_add,map_smul,map_smul,C.inv.zero,smul_zero,add_zero,
      inner_add_right,real_inner_smul_right]
  have right (d : Plane) : ⟪flip v,D.B (dir d)⟫ = A + d.1 * (-b) := by
    rw [decomp,map_add,map_add,map_smul,map_smul,D.inv.zero,smul_zero,add_zero,flipX,flipY,
      inner_add_right,real_inner_smul_right,inner_neg_right,flip.inner_map_map,
      flip.inner_map_map]
  rcases le_total 0 A with pos|neg <;> rcases le_total 0 b with up|down
  · exact .inl ⟨0,fun d h => (left d).symm ▸ add_nonneg pos (mul_nonneg h up)⟩
  · exact .inr ⟨0,fun d h =>
      (right d).symm ▸ add_nonneg pos (mul_nonneg h (neg_nonneg.mpr down))⟩
  · refine .inr ⟨1,fun d h => ?_⟩
    change 0 ≤ ⟪-flip v,D.B (dir d)⟫
    rw [inner_neg_left,right]
    exact neg_nonneg.mpr (add_nonpos neg (mul_nonpos_of_nonneg_of_nonpos h (neg_nonpos.mpr up)))
  refine .inl ⟨1,fun d h => ?_⟩
  change 0 ≤ ⟪-v,C.B (dir d)⟫
  rw [inner_neg_left,left]
  exact neg_nonneg.mpr (add_nonpos neg (mul_nonpos_of_nonneg_of_nonpos h down))

theorem select (mp : 0 < m) {P : Joint (N m) → Prop}
    (work : ∀ᶠ z in 𝓝 (reference (fun _ : Idx m => 1)), P z) :
    ∃ (u : Idx m → Space) (L : ℕ) (C : Model u L) (k : Fin 2),
      Good u ∧ Facing C k ∧ ∀ᶠ z in 𝓝 (base u,0), P z := by
  obtain ⟨u,good,left,right⟩ := pair work
  obtain ⟨L,⟨C⟩⟩ := BranchPairsFrame.chart mp good
  obtain ⟨K,⟨D⟩⟩ := BranchPairsFrame.chart mp (valid good)
  rcases choose C D with ⟨k,face⟩|⟨k,face⟩
  · exact ⟨u,L,C,k,good,face,left⟩
  exact ⟨_,K,D,k,valid good,face,right⟩

end
end Max.Hypotheses.PolyMax.Scratch.Resolution.BranchPairsRayFocusAlign

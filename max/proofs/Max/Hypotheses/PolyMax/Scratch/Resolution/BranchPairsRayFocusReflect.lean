import Max.Hypotheses.PolyMax.Scratch.Resolution.BranchPairsRayFocusScale
import Max.Hypotheses.PolyMax.Resolution.HeightMomentFrame

/-! # The choice of side before forming the physical cluster

Reflection of the second coordinate fixes the collision axis and
conjugates the transverse inverse. One can prepare both orientations
at the same quiet limiting input, before choosing which member of
the final antipodal pair to perturb.
-/

namespace Max.Hypotheses.PolyMax.Scratch.Resolution.BranchPairsRayFocusReflect

open Electrostatics BranchArcSystem BranchCircleInverse BranchPairsMoments BranchPairsData
open BranchPairsDirections BranchPairsChart BranchPairsRayFocusGap BranchPairsRayWeakMove
open Filter Topology
open scoped RealInnerProductSpace

set_option autoImplicit false
noncomputable section

def flip : Space ≃ₗᵢ[ℝ] Space :=
  let T : Space →ₗᵢ[ℝ] Space :=
    { toFun := fun x => !₂[x 0,-x 1,x 2]
      map_add' := by
        intro x y
        ext k
        fin_cases k <;> simp [add_comm]
      map_smul' := by
        intro r x
        ext k
        fin_cases k <;> simp
      norm_map' := by
        intro x
        apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
        rw [EuclideanSpace.real_norm_sq_eq,EuclideanSpace.real_norm_sq_eq,
          Fin.sum_univ_three,Fin.sum_univ_three]
        change x 0^2 + (-x 1)^2 + x 2^2 = _
        rw [neg_sq] }
  T.toLinearIsometryEquiv rfl

theorem first : flip X = X := by
  ext i
  fin_cases i <;> simp [flip,X,BranchCircleData.u]

theorem second : flip Y = -Y := by
  ext i
  fin_cases i <;> simp [flip,Y,BranchCircleSystem.axis]

theorem third : flip Z = Z := by
  ext i
  fin_cases i <;> simp [flip,Z,BranchCircleData.e]

variable {m L K : ℕ} {u : Idx m → Space}

theorem array (u : Idx m → Space) :
    p (flip ∘ u) 0 = flip ∘ p u 0 := by
  funext i
  obtain ⟨j,k,rfl⟩ := labels i
  fin_cases k <;> simp [BranchPairsData.fst,BranchPairsData.snd]

theorem valid (h : Good u) : Good (flip ∘ u) := by
  refine ⟨fun i => (flip.norm_map _).trans (h.unit i),?_,h.left,
    flip.injective.comp h.inj,h.strong⟩
  intro i
  rw [Function.comp_apply,← third,flip.inner_map_map,h.plane]

theorem inverse (C : Model u L) (D : Model (flip ∘ u) K) (v : Space) :
    D.B (flip v) = flip (C.B v) := by
  have eq := PolyMax.Resolution.HeightMomentFrame.derivative flip C.root.1 (q 0 0) (C.B v)
  rw [map_zero,← array,C.inv.right] at eq
  have obs := congrArg D.B eq
  have ortho := flip.inner_map_map Z (C.B v)
  rw [third,C.inv.ortho] at ortho
  rw [D.inv.left,BranchCone.perp,BranchCone.perp,ortho,zero_smul,sub_zero,
    map_sub,map_smul,map_sub,map_smul,third,D.inv.zero,smul_zero,sub_zero] at obs
  exact obs.symm

theorem pair {P : Joint (N m) → Prop}
    (work : ∀ᶠ z in 𝓝 (reference (fun _ : Idx m => 1)), P z) :
    ∃ u : Idx m → Space, Good u ∧ (∀ᶠ z in 𝓝 (base u,0), P z) ∧
      (∀ᶠ z in 𝓝 (base (flip ∘ u),0), P z) := by
  let b := fun _ : Idx m => (1:ℝ)
  let F := fun z : Joint (N m) => ((flip ∘ z.1.1,z.1.2),z.2)
  have ct : Continuous F := by
    have c : Continuous (fun z : Joint (N m) => flip ∘ z.1.1) :=
      continuous_pi fun i => flip.continuous.comp
        ((continuous_apply i).comp (continuous_fst.comp continuous_fst))
    exact (c.prodMk (continuous_snd.comp continuous_fst)).prodMk continuous_snd
  have shift (w : Idx m → Space) : F (base w,0) = (base (flip ∘ w),0) := by
    simp only [F,base,data,array,Prod.fst_zero]
  have fix : F (reference b) = reference b := by
    rw [reference,shift]
    congr 2
    funext i
    rw [Function.comp_apply,show stereo (b i) = X by
      ext j; fin_cases j <;> norm_num [stereo,b,X,BranchCircleData.u],first]
  have near : ∀ᶠ z in 𝓝 (reference b), P (F z) :=
    ct.continuousAt.eventually (fix.symm ▸ work)
  obtain ⟨w,h,live⟩ := BranchPairsRayWeakMove.select (fun _ => zero_le_one) (work.and near)
  refine ⟨w,h,live.mono fun _ h => h.1,?_⟩
  have back : F ∘ F = id := by
    funext a
    suffices e : flip ∘ (flip ∘ a.1.1) = a.1.1 by simp [F,e]
    funext i
    ext j
    fin_cases j <;> simp [flip]
  rw [← shift]
  have fixed := congrFun back (base w,0)
  change F (F (base w,0)) = (base w,0) at fixed
  have use : ∀ᶠ z in 𝓝 (F (F (base w,0))), P z ∧ P (F z) := by rw [fixed]; exact live
  filter_upwards [ct.continuousAt.eventually use] with z hz
  simpa only [← Function.comp_apply (f := F) (g := F),back,id] using hz.2

end
end Max.Hypotheses.PolyMax.Scratch.Resolution.BranchPairsRayFocusReflect

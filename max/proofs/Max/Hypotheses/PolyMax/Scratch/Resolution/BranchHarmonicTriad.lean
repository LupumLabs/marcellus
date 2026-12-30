import Max.Hypotheses.PolyMax.Scratch.Resolution.BranchHarmonicNodal

/-! # A negative transverse coefficient from three tangent lines

At an extremal direction the restricted tangent cubic is binary
harmonic. Once it vanishes on coordinate 2 it vanishes also on
the two lines at sixty degrees. The three tangent coefficients
average to minus half the extremal value. No nonvanishing condition
on the tangent cubic is used.
-/

namespace Max.Hypotheses.PolyMax.Scratch.Resolution.BranchHarmonicTriad

open Electrostatics BranchBinarySlice BranchFlatDualPhysical BranchHarmonicCubic
open BranchHarmonicPeak BranchHarmonicNodal HeightMomentFrame

open scoped RealInnerProductSpace

set_option autoImplicit false
noncomputable section

variable {n : ℕ} [NeZero n] {p : Fin n → Space} {q : Fin n → ℝ} {x : Space} {A t : ℝ}

private def r := Real.sqrt (3/4)
private def ray (t : ℝ) := r • basis 0 + t • basis 2

private theorem rsq : r^2 = 3/4 := Real.sq_sqrt (by norm_num)

theorem value (off : ∀ i, x ≠ p i) (q : Fin n → ℝ) (i : Fin 3) :
    cubic p q x (basis i) = tensor p q x i i i := index off q i i i

private theorem relations (off : ∀ i, x ≠ p i) (top : Top p q x A)
    (zero : cubic p q x (basis 2) = 0) :
    tensor p q x 2 0 0 = 0 ∧ tensor p q x 0 2 2 = -tensor p q x 0 0 0 := by
  have a := (harmonic off q).trace 2
  have b := (harmonic off q).trace 0
  rw [Fin.sum_univ_three,BranchHarmonicPeak.tangent off top 2 (by decide),
    ← value off,zero] at a
  rw [Fin.sum_univ_three,BranchHarmonicPeak.tangent off top 0 (by decide)] at b
  constructor <;> linarith

private theorem node (off : ∀ i, x ≠ p i) (top : Top p q x A)
    (zero : cubic p q x (basis 2) = 0) (ht : t^2 = 1/4) : Node p q x (ray t) := by
  obtain ⟨a,b⟩ := relations off top zero
  constructor
  · apply (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp
    rw [ray,norm_add_sq_real,real_inner_smul_left,real_inner_smul_right,
      orthogonal (by decide : (0:Fin 3) ≠ 2),norm_smul,norm_smul,unit,unit,mul_one,mul_one,
      Real.norm_eq_abs,Real.norm_eq_abs,sq_abs,sq_abs,rsq,ht]
    ring
  · rw [ray,inner_add_right,real_inner_smul_right,real_inner_smul_right,
      orthogonal (by decide : (1:Fin 3) ≠ 0),orthogonal (by decide : (1:Fin 3) ≠ 2)]
    ring
  rw [ray,line off,BranchHarmonicCubic.scale,value off q 0,zero]
  simp only [map_smul,smul_apply,real_inner_smul_left,real_inner_smul_right]
  rw [index off,index off,a,b,ht,show r^3 = r*(3/4) by rw [← rsq]; ring]
  ring

def coefficient (p : Fin n → Space) (q : Fin n → ℝ) (x w : Space) :=
  ⟪basis 1,normalized p q x w w⟫

private theorem evaluate (off : ∀ i, x ≠ p i) (q : Fin n → ℝ) (t : ℝ) (ht : t^2 = 1/4) :
    coefficient p q x (ray t) = 3/4*tensor p q x 1 0 0 +
      2*r*t*tensor p q x 1 0 2 + 1/4*tensor p q x 1 2 2 := by
  simp only [coefficient,ray,map_add,map_smul,add_apply,smul_apply,inner_add_right,
    real_inner_smul_right]
  rw [index off,index off,index off,index off,(harmonic off q).right 1 2 0]
  have f := congrArg (fun z => z * tensor p q x 1 0 0) rsq
  have g := congrArg (fun z => z * tensor p q x 1 2 2) ht
  linarith only [f,g]

theorem choose (off : ∀ i, x ≠ p i) (top : Top p q x A)
    (zero : cubic p q x (basis 2) = 0) :
    ∃ w, Node p q x w ∧ coefficient p q x w ≤ -A/2 := by
  by_cases base : coefficient p q x (basis 2) ≤ -A/2
  · exact ⟨basis 2,⟨unit 2,orthogonal (by decide),zero⟩,base⟩
  have hn : (-1/2:ℝ)^2 = 1/4 := by norm_num
  have hp : (1/2:ℝ)^2 = 1/4 := by norm_num
  by_cases neg : coefficient p q x (ray (-1/2)) ≤ -A/2
  · exact ⟨_,node off top zero hn,neg⟩
  refine ⟨_,node off top zero hp,?_⟩
  have trace := (harmonic off q).trace 1
  rw [Fin.sum_univ_three,← value off,top.value] at trace
  rw [coefficient,index off] at base
  rw [evaluate off q _ hn] at neg
  rw [evaluate off q _ hp]
  linarith only [neg,base,trace]

/-- Aligned cubic with a negative tangent coefficient of controlled size. -/
structure FrameData (p : Fin n → Space) (q : Fin n → ℝ) (x : Space) (A : ℝ) : Prop
    extends Top p q x A where
  zero : cubic p q x (basis 2) = 0
  negative : tensor p q x 1 2 2 ≤ -A/2

theorem adapted (off : ∀ i, x ≠ p i) (q : Fin n → ℝ) :
    ∃ (U : Frame) (A : ℝ), FrameData (U ∘ p) q (U x) A := by
  obtain ⟨V,A,top⟩ := maximum off q
  have away : ∀ i, V x ≠ (V ∘ p) i := fun i => V.injective.ne (off i)
  obtain ⟨U,top',zero⟩ := aligned away top
  have good : ∀ i, U (V x) ≠ (U ∘ V ∘ p) i := fun i => U.injective.ne (away i)
  obtain ⟨w,nd,le⟩ := choose good top' zero
  obtain ⟨W,fix,hit⟩ := align nd
  refine ⟨(V.trans U).trans W,A,?_⟩
  change FrameData (W ∘ U ∘ V ∘ p) q (W (U (V x))) A
  refine ⟨top'.transport good W fix,?_,?_⟩
  · rw [← hit,move W good,nd.zero]
  have final : ∀ i, W (U (V x)) ≠ (W ∘ U ∘ V ∘ p) i := fun i => W.injective.ne (good i)
  rw [← index final,← hit,← fix,rotate W good,W.inner_map_map]
  exact le

end
end Max.Hypotheses.PolyMax.Scratch.Resolution.BranchHarmonicTriad

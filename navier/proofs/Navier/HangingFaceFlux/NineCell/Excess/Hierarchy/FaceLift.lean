import Navier.HangingFaceFlux.NineCell.Excess.Hierarchy.Detail
import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

/-! Face-normal data in cyclic order around an interface and their physical
minimum-mass representative after removal of supported bubbles. -/

namespace Navier.HangingFaceFlux.NineCell.Excess.Hierarchy

noncomputable section

variable {𝕜 : Type*} [Field 𝕜] [LinearOrder 𝕜] [IsStrictOrderedRing 𝕜]

/-- Circulations in the cyclic order `00, 10, 11, 01` of the local check. -/
def cycleFlux (b : Fin 4 → 𝕜) : Fin 4 → 𝕜 :=
  ![b 0 - b 3, b 1 - b 0, b 2 - b 1, b 3 - b 2]

/-- The zero-mean edge flow for the four-cycle incidence. The input is
integrated face flux, with the physical area factor included by the caller. -/
def cycleFlow (g : Fin 4 → 𝕜) : Fin 4 → 𝕜 :=
  ![(3 * g 0 - 3 * g 1 - g 2 + g 3) / 8, (g 0 + 3 * g 1 - 3 * g 2 - g 3) / 8,
    (-g 0 + g 1 + 3 * g 2 - 3 * g 3) / 8, (-3 * g 0 - g 1 + g 2 + 3 * g 3) / 8]

theorem cycleFlow_right_inverse (g : Fin 4 → 𝕜) (hg : ∑ i, g i = 0) :
    cycleFlux (cycleFlow g) = g := by
  simp only [Fin.sum_univ_four] at hg
  funext i
  fin_cases i <;> simp [cycleFlux, cycleFlow] <;> linarith

/-- Every other flow with the prescribed circulations differs by a constant
edge circulation. Its squared Euclidean cost exceeds the minimum by exactly
four times the square of that constant. -/
theorem cycleFlow_minimum (g b : Fin 4 → 𝕜) (hg : ∑ i, g i = 0) (hb : cycleFlux b = g) :
    (∑ i, (b i)^2) = (∑ i, (cycleFlow g i)^2) + 4 * (b 0 - cycleFlow g 0)^2 := by
  let a := cycleFlow g
  let c := b 0 - a 0
  have rows : cycleFlux b = cycleFlux a := hb.trans (cycleFlow_right_inverse g hg).symm
  have r₁ : b 1 - b 0 = a 1 - a 0 := congrFun rows 1
  have r₂ : b 2 - b 1 = a 2 - a 1 := congrFun rows 2
  have r₃ : b 3 - b 2 = a 3 - a 2 := congrFun rows 3
  have shifted (i : Fin 4) : b i = a i + c := by fin_cases i <;> dsimp [c] <;> linarith
  have mean : a 0 + a 1 + a 2 + a 3 = 0 := by
    simp [a, cycleFlow]
    ring
  change (∑ i, (b i)^2) = (∑ i, (a i)^2) + 4 * c^2
  simp only [Fin.sum_univ_four, shifted]
  linear_combination 2 * c * mean

/-- Exact squared-norm slack of the face incidence inverse. In particular
its squared Euclidean norm is at most `1/2` on zero-sum data. -/
theorem cycleFlow_cost (g : Fin 4 → 𝕜) :
    ∑ i, (cycleFlow g i) ^ 2 ≤ (1/2 : 𝕜) * ∑ i, (g i) ^ 2 := by
  have h : (1/2 : 𝕜) * (∑ i, (g i) ^ 2) - (∑ i, (cycleFlow g i) ^ 2) =
      (g 0 + g 1 + g 2 + g 3) ^ 2 / 8 + (g 0 - g 1 + g 2 - g 3) ^ 2 / 16 := by
    simp [cycleFlow, Fin.sum_univ_four]
    ring
  linarith [sq_nonneg (g 0 + g 1 + g 2 + g 3), sq_nonneg (g 0 - g 1 + g 2 - g 3)]

/-- Coefficient estimate for cyclic edge integrals with the child face area
included. The native curl energy is computed in `NativeFaceEnergy`. -/
theorem scaled_cycleFlow_cost {h : 𝕜} (hh : 0 < h) (g : Fin 4 → 𝕜) :
    2 * (8 / (3*h)) * (∑ i, (cycleFlow (fun j => h^2 * g j) i) ^ 2) ≤
      (8/3 : 𝕜) * h ^ 3 * ∑ i, (g i) ^ 2 := by
  have hcost := cycleFlow_cost (fun j => h^2 * g j)
  simp only [mul_pow, ← Finset.mul_sum] at hcost
  calc
    _ ≤ 2 * (8 / (3*h)) * ((1/2) * ((h^2)^2 * ∑ i, (g i)^2)) :=
      mul_le_mul_of_nonneg_left hcost (by positivity)
    _ = _ := by field_simp

variable {X Z : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X]
  [AddCommGroup Z] [Module ℝ Z]

/-- Subtracting the projection onto the supported trace kernel produces the
minimum-physical-mass lift. The last equality gives its exact energy gap to
every supported competitor with the same trace. -/
theorem harmonic_face_lift (S U : Submodule ℝ X) [U.HasOrthogonalProjection]
    (T : X →ₗ[ℝ] Z) (kernel_eq : U = S ⊓ T.ker) {x : X} (hx : x ∈ S) :
    let q := x - U.starProjection x
    q ∈ S ∧ T q = T x ∧ q ∈ Uᗮ ∧ ‖q‖ ^ 2 ≤ ‖x‖ ^ 2 ∧
      ∀ y ∈ S, T y = T x → ‖y‖ ^ 2 = ‖q‖ ^ 2 + ‖y - q‖ ^ 2 := by
  let q := x - U.starProjection x
  have hp : U.starProjection x ∈ S ⊓ T.ker := kernel_eq ▸ U.starProjection_apply_mem x
  have hq : q ∈ S := S.sub_mem hx hp.1
  have ht : T q = T x := by simp [q, LinearMap.mem_ker.mp hp.2]
  have ho : q ∈ Uᗮ := U.sub_starProjection_mem_orthogonal x
  have split (y : X) (hy : y ∈ S) (hty : T y = T x) :
      ‖y‖ ^ 2 = ‖q‖ ^ 2 + ‖y - q‖ ^ 2 := by
    have hk : y - q ∈ U := by
      rw [kernel_eq]
      exact ⟨S.sub_mem hy hq, LinearMap.mem_ker.mpr (by simp [hty, ht])⟩
    have hinner := Submodule.inner_left_of_mem_orthogonal hk ho
    have h := norm_add_sq_eq_norm_sq_add_norm_sq_of_inner_eq_zero _ _ hinner
    rw [show q + (y - q) = y by abel] at h
    simpa only [pow_two] using h
  exact ⟨hq, ht, ho, by linarith [split x hx rfl, sq_nonneg ‖x - q‖], split⟩

end
end Navier.HangingFaceFlux.NineCell.Excess.Hierarchy

import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Algebra.QuadraticDiscriminant
import Mathlib.LinearAlgebra.Matrix.Symmetric
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# Storage windows from compressed eigenvectors

The storage need only be symmetric on the input subspace. Its image
can leave the subspace. At a Rayleigh extremum, testing against any
vector in the subspace sees the same scalar multiplier.
-/

namespace Mhd.Kyp.Hall.Model.Cycle.Window
noncomputable section

open Matrix

variable {ι : Type} [Fintype ι] {B : Matrix ι ι ℝ} {V : Submodule ℝ (ι → ℝ)}

theorem positive {x : ι → ℝ} (hn : x ≠ 0) : 0 < x ⬝ᵥ x := by
  obtain ⟨i,hi⟩ := Function.ne_iff.mp hn
  exact Finset.sum_pos' (fun _ _ => mul_self_nonneg _)
    ⟨i,Finset.mem_univ _,mul_self_pos.mpr hi⟩

private theorem extremum (hB : ∀ x y : ι → ℝ, x ∈ V → y ∈ V → x ⬝ᵥ (B *ᵥ y) = (B *ᵥ x) ⬝ᵥ y)
    {x : ι → ℝ} (hx : x ∈ V) {a b : ℝ} (ha : a ≠ 0)
    (he : (B *ᵥ x) ⬝ᵥ x = b*(x ⬝ᵥ x))
    (h : ∀ y ∈ V, 0 ≤ a*(b*(y ⬝ᵥ y)-(B *ᵥ y) ⬝ᵥ y)) :
    ∀ y ∈ V, (B *ᵥ x) ⬝ᵥ y = b*(x ⬝ᵥ y) := by
  intro y hy
  have hd := discrim_le_zero (a := a*(b*(y ⬝ᵥ y)-(B *ᵥ y) ⬝ᵥ y))
    (b := 2*a*(b*(x ⬝ᵥ y)-(B *ᵥ x) ⬝ᵥ y)) (c := 0) fun t => by
      have hk := h (x+t • y) (V.add_mem hx (V.smul_mem t hy))
      simp only [mulVec_add,mulVec_smul,add_dotProduct,dotProduct_add,smul_dotProduct,
        dotProduct_smul,smul_eq_mul,he,dotProduct_comm y x,dotProduct_comm (B *ᵥ y) x,
        hB x y hx hy] at hk
      linarith only [hk]
  have hz := sq_eq_zero_iff.mp (le_antisymm (by simpa [discrim] using hd)
    (sq_nonneg (2*a*(b*(x ⬝ᵥ y)-(B *ᵥ x) ⬝ᵥ y))))
  exact (sub_eq_zero.mp ((mul_eq_zero.mp hz).resolve_left (mul_ne_zero two_ne_zero ha))).symm

private theorem side (hB : ∀ x y : ι → ℝ, x ∈ V → y ∈ V → x ⬝ᵥ (B *ᵥ y) = (B *ᵥ x) ⬝ᵥ y)
    {a c : ℝ} (ha : a ≠ 0)
    (h : ∀ x ∈ V, x ≠ 0 → ∀ b : ℝ, (∀ y ∈ V, (B *ᵥ x) ⬝ᵥ y = b*(x ⬝ᵥ y)) → a*b < c)
    {x : ι → ℝ} (hx : x ∈ V) (hn : x ≠ 0) :
    a*(x ⬝ᵥ (B *ᵥ x)) < c*(x ⬝ᵥ x) := by
  let K := Metric.sphere (0 : ι → ℝ) 1 ∩ (V : Set (ι → ℝ))
  have hc : IsCompact K := (isCompact_sphere _ _).inter_right V.closed_of_finiteDimensional
  let f (y : ι → ℝ) := (B *ᵥ y) ⬝ᵥ y / (y ⬝ᵥ y)
  have normed {y : ι → ℝ} (hy : y ∈ V) (hne : y ≠ 0) :
      ‖y‖⁻¹ • y ∈ K ∧ f (‖y‖⁻¹ • y) = f y := by
    refine ⟨⟨by simp [norm_smul,hne],V.smul_mem _ hy⟩,?_⟩
    have hp := norm_pos_iff.mpr hne
    have he := positive hne
    simp only [f,mulVec_smul,smul_dotProduct,dotProduct_smul,smul_eq_mul]
    field_simp
  have hf : ContinuousOn (fun y => a*f y) K := by
    refine continuousOn_const.mul (ContinuousOn.div ?_ ?_ ?_)
    · unfold mulVec dotProduct
      fun_prop
    · unfold dotProduct
      fun_prop
    intro y hy
    have hm := hy.1
    exact (positive (show y ≠ 0 by rintro rfl; simp at hm)).ne'
  obtain ⟨z,hz,hm⟩ := hc.exists_isMaxOn ⟨_,(normed hx hn).1⟩ hf
  have hz' : z ≠ 0 := by
    have hm := hz.1
    rintro rfl
    simp at hm
  have aux {y : ι → ℝ} (hy : y ∈ V) (hne : y ≠ 0) : a*f y ≤ a*f z := by
    obtain ⟨hw,he⟩ := normed hy hne
    rw [← he]
    exact hm hw
  have eig := extremum hB hz.2 ha (b := f z) (div_mul_cancel₀ _ (positive hz').ne').symm (by
    intro y hy
    by_cases hne : y = 0
    · simp [hne]
    have h₁ := aux hy hne
    unfold f at h₁
    rw [← mul_div_assoc,div_le_iff₀ (positive hne)] at h₁
    unfold f
    linarith only [h₁])
  have e := (aux hx hn).trans_lt (h z hz.2 hz' _ eig)
  unfold f at e
  rw [← mul_div_assoc,div_lt_iff₀ (positive hn),dotProduct_comm (B *ᵥ x) x] at e
  exact e

theorem bounds (hB : ∀ x y : ι → ℝ, x ∈ V → y ∈ V → x ⬝ᵥ (B *ᵥ y) = (B *ᵥ x) ⬝ᵥ y)
    (h : ∀ x ∈ V, x ≠ 0 → ∀ b : ℝ, (∀ y ∈ V, (B *ᵥ x) ⬝ᵥ y = b*(x ⬝ᵥ y)) →
      (b-6/5)^2 ≤ 28/75)
    {x : ι → ℝ} (hx : x ∈ V) (hn : x ≠ 0) :
    1/2*(x ⬝ᵥ x) < x ⬝ᵥ (B *ᵥ x) ∧ x ⬝ᵥ (B *ᵥ x) < 2*(x ⬝ᵥ x) := by
  have low := side hB (show (-1:ℝ) ≠ 0 by norm_num) (c := -1/2)
    (fun y hy hne b he => by nlinarith only [h y hy hne b he]) hx hn
  have high := side hB (show (1:ℝ) ≠ 0 by norm_num) (c := 2)
    (fun y hy hne b he => by nlinarith only [h y hy hne b he]) hx hn
  constructor <;> linarith only [low,high]

end
end Mhd.Kyp.Hall.Model.Cycle.Window

import Max.Hypotheses.Electrostatics.FourCaps
import Max.Hypotheses.Electrostatics.FourCapsMixedMap
import Mathlib.Tactic.Module

/-! # Four separated components for mixed coefficients

Move the first source of the positive example to the origin. Its contribution
becomes the new level, while the old level becomes a negative source. The
remaining two terms retain their signs. A single positive factor relates
the two equations on the whole sphere.
-/

namespace Max.Hypotheses.Electrostatics.FourCaps.Mixed

open Metric

set_option autoImplicit false
noncomputable section

attribute [local simp] Matrix.cons_val_two

def rows : Fin 3 → Point :=
  ![-sources 0, boost (-sources 0) (sources 1), boost (-sources 0) (sources 2)]

def strengths : Fin 3 → ℝ :=
  ![-level, kernel (den (-sources 0) (sources 1)), kernel (den (-sources 0) (sources 2))]

def threshold : ℝ := -kernel (den (-sources 0) (sources 0))

private theorem neg_inside : ‖-sources 0‖ < 1 := by
  rw [norm_neg]
  exact sources_inside 0

theorem rows_inside (i : Fin 3) : ‖rows i‖ < 1 := by
  fin_cases i
  · exact neg_inside
  · exact inside neg_inside (sources_inside 1)
  · exact inside neg_inside (sources_inside 2)

/-- The change of rows is triangular up to adding multiples of the first row. -/
theorem rows_independent : LinearIndependent ℝ rows := by
  let a (i : Fin 3) := (den (-sources 0) (sources i))⁻¹ * scale (-sources 0)
  let c (i : Fin 3) := (den (-sources 0) (sources i))⁻¹ *
    (1 + inner ℝ (-sources 0) (sources i) / (1 + scale (-sources 0)))
  have nz (i : Fin 3) : a i ≠ 0 :=
    (mul_pos (inv_pos.mpr (den_pos neg_inside (sources_inside i).le)) (scale_pos neg_inside)).ne'
  have form (i : Fin 3) : boost (-sources 0) (sources i) =
      a i • sources i - c i • sources 0 := by
    rw [boost, smul_add, smul_neg, smul_neg, ← mul_smul, ← mul_smul, ← sub_eq_add_neg]
  rw [Fintype.linearIndependent_iff]
  intro g hg i
  simp [rows, Fin.sum_univ_three, form] at hg
  let f : Fin 3 → ℝ := ![-g 0 - g 1 * c 1 - g 2 * c 2, g 1 * a 1, g 2 * a 2]
  have rel : ∑ j, f j • sources j = 0 := by
    rw [← hg]
    simp [f, Fin.sum_univ_three]
    module
  have eq := Fintype.linearIndependent_iff.mp sources_independent f rel
  have e₁ : g 1 = 0 := (mul_eq_zero.mp (show g 1 * a 1 = 0 from eq 1)).resolve_right (nz 1)
  have e₂ : g 2 = 0 := (mul_eq_zero.mp (show g 2 * a 2 = 0 from eq 2)).resolve_right (nz 2)
  have e₀ : g 0 = 0 := by simpa [f, e₁, e₂] using eq 0
  fin_cases i
  · exact e₀
  · exact e₁
  · exact e₂

private theorem kernel_pos {d : ℝ} (hd : 0 < d) : 0 < kernel d := by
  unfold kernel
  positivity

theorem signs : strengths 0 < 0 ∧ 0 < strengths 1 ∧ 0 < strengths 2 ∧ threshold < 0 := by
  have h (i : Fin 3) := kernel_pos (den_pos neg_inside (sources_inside i).le)
  exact ⟨by norm_num [strengths, level], h 1, h 2, neg_neg_of_pos (h 0)⟩

theorem strengths_ne_zero (i : Fin 3) : strengths i ≠ 0 := by
  fin_cases i
  · exact signs.1.ne
  · exact signs.2.1.ne'
  · exact signs.2.2.1.ne'

private theorem kernel_mul {d : ℝ} (hd : 0 < d) (e : ℝ) :
    kernel (d * e) = kernel d * kernel e := by
  rw [kernel, Real.sqrt_mul hd.le, mul_pow, kernel, kernel, div_mul_div_comm, one_mul]

theorem multiplier_pos {z : Point} (hz : z ∈ sphere 0 1) :
    0 < kernel (den (sources 0) z) :=
  kernel_pos (den_pos (sources_inside 0) (by simpa using hz.le))

/-- The factor multiplying the old equation is positive. In particular, this
moves the constant as well as the three source terms. -/
theorem covariance {z : Point} (hz : z ∈ sphere 0 1) :
    profile rows strengths z - threshold =
      kernel (den (sources 0) z) * (value (boost (sources 0) z) - level) := by
  have hd := den_pos (sources_inside 0) (x := z) (by simpa using hz.le)
  have term (i : Fin 3) :
      kernel (den (sources 0) z) * kernel (1 - inner ℝ (sources i) (boost (sources 0) z)) =
      kernel (den (-sources 0) (sources i)) *
        kernel (1 - inner ℝ (boost (-sources 0) (sources i)) z) := by
    rw [← kernel_mul hd, gap (sources_inside 0) (sources_inside i).le hz,
      kernel_mul (den_pos neg_inside (sources_inside i).le)]
  have first := term 0
  rw [annihilate (sources_inside 0), inner_zero_left, sub_zero,
    show kernel 1 = 1 by norm_num [kernel], mul_one] at first
  have expand (b : Fin 3 → Point) (A : Fin 3 → ℝ) (x : Point) :
      profile b A x = ∑ i, A i * kernel (1 - inner ℝ (b i) x) := by
    simp only [profile, kernel, mul_one_div]
  rw [expand, value, expand, Fin.sum_univ_three, Fin.sum_univ_three]
  simp only [strengths, rows, threshold, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_two, inner_neg_left, sub_neg_eq_add, one_mul]
  rw [← show den (sources 0) z = 1 + inner ℝ (sources 0) z from rfl,
    mul_sub, mul_add, mul_add, first, term 1, term 2]
  ring!

def levelHomeomorph :
    {x : Point // x ∈ sphere 0 1 ∧ value x = level} ≃ₜ
    {z : Point // z ∈ sphere 0 1 ∧ profile rows strengths z = threshold} := by
  refine transfer (sources_inside 0) fun z hz => ?_
  rw [← sub_eq_zero, ← sub_eq_zero (a := profile rows strengths z), covariance hz,
    mul_eq_zero, or_iff_right (multiplier_pos hz).ne']

def superlevelHomeomorph :
    {x : Point // x ∈ sphere 0 1 ∧ level < value x} ≃ₜ
    {z : Point // z ∈ sphere 0 1 ∧ threshold < profile rows strengths z} := by
  refine transfer (sources_inside 0) fun z hz => ?_
  rw [← sub_pos, ← sub_pos (b := threshold), covariance hz,
    mul_pos_iff_of_pos_left (multiplier_pos hz)]

private def components {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
    (e : X ≃ₜ Y) : ConnectedComponents X ≃ₜ ConnectedComponents Y :=
  e.isQuotientMap.isCoinducing.connectedComponentsHomeomorph fun y => by
    rw [← e.image_symm, Set.image_singleton]
    exact isConnected_singleton

theorem four_level_components :
    Nonempty (Fin 4 ↪ ConnectedComponents
      {z : Point // z ∈ sphere 0 1 ∧ profile rows strengths z = threshold}) := by
  obtain ⟨e⟩ := FourCaps.four_level_components
  exact ⟨e.trans (components levelHomeomorph).toEquiv.toEmbedding⟩

theorem four_superlevel_components :
    Nonempty (Fin 4 ↪ ConnectedComponents
      {z : Point // z ∈ sphere 0 1 ∧ threshold < profile rows strengths z}) := by
  obtain ⟨e⟩ := FourCaps.four_superlevel_components
  exact ⟨e.trans (components superlevelHomeomorph).toEquiv.toEmbedding⟩

end
end Max.Hypotheses.Electrostatics.FourCaps.Mixed

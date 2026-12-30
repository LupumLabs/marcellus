import Max.Hypotheses.PolyMax.JetDirection
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.FinCases
import Mathlib.LinearAlgebra.AffineSpace.FiniteDimensional

/-! # Finite configurations with every secant direction through every point

Choose a separating horizontal coordinate and work at the leftmost
point. The segment joining points of least and greatest slope cannot
itself have a slope between those extrema unless all slopes agree.
-/

namespace Max.Hypotheses.PolyMax.Extremal

open Complex
open scoped RealInnerProductSpace

set_option autoImplicit false
noncomputable section

/-- A null projection that forgets exactly the specified real axis. -/
theorem axis_projection {d : Space} (hd : d ≠ 0) :
    ∃ z : NullDirection, ∀ y, z.coord y = 0 ↔ ∃ r : ℝ, r • d = y := by
  letI : Fact (Module.finrank ℝ Space = 2 + 1) := ⟨by simp [Space]⟩
  let b := OrthonormalBasis.fromOrthogonalSpanSingleton (𝕜 := ℝ) 2 hd
  let z : NullDirection := ⟨b 0, b 1, b.orthonormal.inner_eq_zero (by decide : (0 : Fin 2) ≠ 1),
    (b.norm_eq_one 0).trans (b.norm_eq_one 1).symm⟩
  refine ⟨z, fun y => ?_⟩
  constructor
  · intro h
    have hz : ∀ i, ⟪(b i : Space), y⟫ = 0 := by
      intro i
      fin_cases i
      · simpa [z, NullDirection.coord_apply] using congrArg Complex.re h
      · simpa [z, NullDirection.coord_apply] using congrArg Complex.im h
    rw [← Submodule.mem_span_singleton, ← Submodule.orthogonal_orthogonal (ℝ ∙ d),
      Submodule.mem_orthogonal]
    intro w hw
    have eq : (∑ i, ⟪b i, (⟨w, hw⟩ : (ℝ ∙ d)ᗮ)⟫ • (b i : Space)) = w := by
      simpa using congrArg (fun u : (ℝ ∙ d)ᗮ => (u : Space)) (b.sum_repr' ⟨w, hw⟩)
    rw [← eq, sum_inner]
    simp only [real_inner_smul_left, hz, mul_zero, Finset.sum_const_zero]
  · rintro ⟨r, rfl⟩
    have h (i) := Submodule.mem_orthogonal_singleton_iff_inner_left.mp (b i).property
    simp [map_smul, z, NullDirection.coord_apply, h]

variable {ι : Type*} [Fintype ι] {w : ι → Space}

private theorem slope_eq {X Y : Space →ₗ[ℝ] ℝ} {a b c : Space}
    (ha : 0 < X a) (hb : 0 < X b) (hc : 0 < X c)
    (hl : Y a / X a ≤ Y c / X c) (hr : Y c / X c ≤ Y b / X b)
    (par : ∃ s : ℝ, a - b = s • c) : Y a / X a = Y b / X b := by
  obtain ⟨s, hs⟩ := par
  have ex := congrArg X hs
  have ey := congrArg Y hs
  simp only [map_sub, map_smul, smul_eq_mul] at ex ey
  rw [div_le_div_iff₀ ha hc] at hl
  rw [div_le_div_iff₀ hc hb] at hr
  have eq : Y a * X c - Y c * X a = Y b * X c - Y c * X b := by
    linear_combination X c * ey - Y c * ex
  apply Eq.trans (b := Y c / X c)
  · rw [div_eq_div_iff ha.ne' hc.ne']
    linarith
  · rw [div_eq_div_iff hc.ne' hb.ne']
    linarith

/-- If every direction determined by two points occurs through any chosen
base point, the configuration is collinear. -/
theorem collinear_of_secants [Nontrivial ι] (hw : Function.Injective w)
    (parallel : ∀ i j, i ≠ j → ∀ a, ∃ l, l ≠ a ∧ ∃ s : ℝ, w i - w j = s • (w l - w a)) :
    Collinear ℝ (Set.range w) := by
  classical
  let pairs := {p : ι × ι // p.1 ≠ p.2}
  obtain ⟨X, hX⟩ := Module.exists_dual_forall_apply_ne_zero (K := ℝ)
    (fun p : pairs => w p.val.1 - w p.val.2) (fun p => sub_ne_zero.mpr (hw.ne p.property))
  obtain ⟨a, _, ha⟩ := Finset.univ.exists_min_image (fun i => X (w i)) Finset.univ_nonempty
  let s := Finset.univ.erase a
  let d (i : ι) := w i - w a
  have pos (i) (hi : i ∈ s) : 0 < X (d i) := by
    refine lt_of_le_of_ne ?_ (hX ⟨(i, a), (Finset.mem_erase.mp hi).1⟩).symm
    unfold d
    rw [map_sub]
    exact sub_nonneg.mpr (ha i (Finset.mem_univ _))
  obtain ⟨o, ho⟩ := exists_ne a
  have mem : o ∈ s := Finset.mem_erase.mpr ⟨ho, Finset.mem_univ _⟩
  let v (i) := (X (d i))⁻¹ • d i
  have same (i) (hi : i ∈ s) : v i = v o := by
    apply ext_inner_left ℝ
    intro u
    let Y := (innerSL ℝ u).toLinearMap
    let m (j) := Y (d j) / X (d j)
    obtain ⟨b, hb, lo⟩ := s.exists_min_image m ⟨o, mem⟩
    obtain ⟨c, hc, up⟩ := s.exists_max_image m ⟨o, mem⟩
    have eq : m b = m c := by
      by_cases h : b = c
      · rw [h]
      obtain ⟨l, hl, t, ht⟩ := parallel b c h a
      have hl' : l ∈ s := Finset.mem_erase.mpr ⟨hl, Finset.mem_univ _⟩
      exact slope_eq (pos _ hb) (pos _ hc) (pos _ hl') (Y := Y) (lo _ hl') (up _ hl')
        ⟨t, by simpa [d] using ht⟩
    have h : m i = m o :=
      le_antisymm ((up _ hi).trans (eq.ge.trans (lo _ mem)))
        ((up _ mem).trans (eq.ge.trans (lo _ hi)))
    simpa [v, real_inner_smul_right, m, Y, div_eq_inv_mul] using h
  rw [collinear_iff_of_mem (Set.mem_range_self a)]
  refine ⟨v o, ?_⟩
  rintro _ ⟨i, rfl⟩
  by_cases h : i = a
  · exact ⟨0, by simp [h]⟩
  have hi : i ∈ s := Finset.mem_erase.mpr ⟨h, Finset.mem_univ _⟩
  refine ⟨X (d i), ?_⟩
  rw [← same i hi, show v i = (X (d i))⁻¹ • d i from rfl, smul_inv_smul₀ (pos _ hi).ne']
  simp [d]

end
end Max.Hypotheses.PolyMax.Extremal

import Max.Hypotheses.PolyMax.Annulus.WeakCore.Regular
import Max.Hypotheses.PolyMax.Discrete.Dilation

/-! # Normalizing the strongest charge in a separated family -/

namespace Max.Hypotheses.PolyMax.Annulus.WeakCore

open Filter Topology ComplexRoots

set_option autoImplicit false
noncomputable section

open Finset Sheet Electrostatics
open scoped Classical

variable {n : ℕ} {p : Fin n → Space} {o : Fin n} {M : ℝ} {T : Finset (Fin n)}
  {q : Fin n → ℝ}

/-- A power gap from one largest charge. No lower bound on any other
magnitude is imposed, even in the retained set. -/
structure Gap (q : Fin n → ℝ) (o : Fin n) (T : Finset (Fin n)) (M : ℝ) : Prop where
  anchor : o ∈ T
  active : q o ≠ 0
  peak : ∀ i, |q i| ≤ |q o|
  tail : ∀ i, i ∉ T → |q i| * M^(17 + 128 * order T.card) ≤ |q o|

private theorem strict {m : ℕ} {x y : ℝ} (big : 8 ≤ M) (py : 0 < y)
    (le : x * M^(17 + 128 * order m) ≤ y) :
    x / y < radius m M := by
  have pm : 0 < M := by linarith
  let r := M^16 * (M^128)^order m
  have pr : 0 < r := by unfold r; positivity
  have identity : M * r = M^(17 + 128 * order m) := by
    rw [pow_add,pow_mul]
    unfold r
    ring
  have price : x / y ≤ 1 / (M*r) := by
    rw [div_le_div_iff₀ py (mul_pos pm pr),one_mul,identity]
    exact le
  exact price.trans_lt (one_div_lt_one_div_of_lt pr (lt_mul_of_one_lt_left pr (by linarith)))

theorem Gap.normalize (gap : Gap q o T M) (big : 8 ≤ M) :
    ∃ c, Core T o c ∧ Inside c (radius T.card M)
      (fun i => ((|q o|⁻¹ • q) i : ℂ)) := by
  have py := abs_pos.mpr gap.active
  have mag (i) : ‖((|q o|⁻¹ • q) i : ℂ)‖ = |q i| / |q o| := by
    simp [Complex.norm_real,smul_eq_mul,div_eq_inv_mul]
  let c := fun i => if i ∈ T then ((|q o|⁻¹ • q) i : ℂ) else 0
  refine ⟨c,⟨gap.anchor,?_,?_,?_⟩,?_⟩
  · simp only [c,if_pos gap.anchor,mag,div_self py.ne']
  · intro i
    by_cases hi : i ∈ T
    · rw [show c i = _ from if_pos hi,mag]
      exact div_le_one_of_le₀ (gap.peak i) py.le
    simp [c,hi]
  · intro i hi
    simp [c,hi]
  intro i
  by_cases hi : i ∈ T
  · simp only [c,if_pos hi,sub_self,norm_zero]
    exact radius_pos _ (by linarith)
  simp only [c,if_neg hi,sub_zero,mag]
  exact strict big py (gap.tail i hi)

theorem Gap.regular {J : Type} [Fintype J]
    (gap : Gap q o T M) (scale : Scale p o M)
    {s : J → Signs n} {x : J → Space} (aligned : ∀ j, Aligned T o (s j))
    (distinct : ∀ i j, s i = s j → x i = x j → i = j)
    (roots : ∀ j, Nondegenerate p (charges q (s j)) (x j)) :
    Fintype.card J ≤ budget n T.card := by
  obtain ⟨c,core,near⟩ := gap.normalize scale.large
  apply WeakCore.regular scale core near aligned distinct
  intro j
  have change : charges (|q o|⁻¹ • q) (s j) = |q o|⁻¹ • charges q (s j) := by
    funext i
    simp only [charges,Pi.smul_apply,smul_eq_mul]
    ring
  rw [change]
  simpa using regular_dilate (roots j) (a := 1) zero_lt_one
    (inv_ne_zero (abs_pos.mpr gap.active).ne')

end
end Max.Hypotheses.PolyMax.Annulus.WeakCore

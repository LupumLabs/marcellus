import Max.Hypotheses.PolyMax.Scratch.Maxima.Duality.RectBlock

/-! # A global source test with two reciprocal contacts

The marks in inverted coordinates lie in opposite directions perpendicular
to the observation difference, at reciprocal distance ratios. This is the
image of two opposite corners of a rectangle under the source inversion.
-/

namespace Max.Hypotheses.PolyMax.Scratch.Maxima.Duality.RectRay

open Jet Inversion Pencil Angular Schur RectBlock
set_option autoImplicit false
noncomputable section

variable {d θ : V} {r t : ℝ}

/-- Compactify the positive ray so that inversion of the ratio becomes negation. -/
def bounded (t : ℝ) : ℝ := (t - 1) / (t + 1)

theorem bounded_one : bounded 1 = 0 := by norm_num [bounded]

theorem bounded_sq (ht : 0 < t) : bounded t ^ 2 < 1 := by
  rw [bounded, div_pow, div_lt_iff₀ (by positivity)]
  linarith

theorem bounded_inv (ht : 0 < t) : bounded (1 / t) = -bounded t := by
  unfold bounded
  field_simp
  ring

theorem bounded_ne (ht : 0 < t) (hn : t ≠ 1) : bounded t ≠ 0 :=
  div_ne_zero (sub_ne_zero.mpr hn) (by positivity)

private theorem smooth : ContinuousOn bounded (Set.Ioi 0) :=
  (continuousOn_id.sub continuousOn_const).div (continuousOn_id.add continuousOn_const)
    (fun z hz => (add_pos (show 0 < z from hz) one_pos).ne')

/-- The determinant and the three isolated pivot checks give both strict pivots
along the entire test ray. -/
theorem good (hr : r ^ 2 < 1) (hn : r ≠ 0) (ht : 0 < t) : Good (matrix r (bounded t)) := by
  let F := fun s => matrix r (bounded s)
  have hc : ContinuousOn (fun s => (F s).c) (Set.Ioi 0) := by
    apply Continuous.comp_continuousOn (g := fun k => (matrix r k).c) _ smooth
    simp only [matrix, correction]
    fun_prop
  have hp : ContinuousOn (fun s => pivot (F s)) (Set.Ioi 0) := by
    apply Continuous.comp_continuousOn (g := fun k => pivot (matrix r k)) _ smooth
    simp only [pivot, matrix, correction, even, along, across]
    fun_prop
  have h₁ : Good (F 1) := by simpa [F, bounded_one] using good_anchor hr hn
  refine Schur.path hc hp h₁ (fun s hs => determinant hr (bounded_sq hs)) ?_ t ht
  intro s hs h
  change Good (matrix r (bounded s))
  rcases roots hr (bounded_sq hs) h with eq | eq | eq
  · rw [eq]
    exact good_anchor hr hn
  · rw [eq]
    exact (good_contact hr hn).1
  rw [eq]
  exact (good_contact hr hn).2

private theorem compact (ht : 0 < t) :
    (t + 1) ^ 5 * even (bounded t) = 16 * (1 + t ^ 5) ∧
    (t + 1) ^ 5 * odd (bounded t) = 16 * (t ^ 5 - 1) ∧
    (t + 1) ^ 5 * along (bounded t) = 16 * (t + t ^ 4) ∧
    (t + 1) ^ 5 * across (bounded t) = 16 * (t ^ 4 - t) ∧
    (t + 1) ^ 5 * (1 - bounded t ^ 2) ^ 2 = 16 * (t ^ 2 + t ^ 3) := by
  unfold even odd along across bounded
  refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> field_simp <;> ring

private theorem collect (r k u v : ℝ) (h : u ^ 2 + v ^ 2 = 1) :
    let W := weights r
    form (matrix r k) u v 1 =
      even k * (W.a * u ^ 2 + W.c * v ^ 2) + odd k * (2 * W.b * u * v) -
      along k * (2 * (W.m + W.a) * u) - across k * (2 * (W.n + W.b) * v) +
      (1 - k ^ 2) ^ 2 * (2 * W.m + W.a) := by
  simp only [matrix, form]
  linear_combination correction r k * h

/-- The global trigonometric quadratic is the original radial test times an
explicit positive rational factor. -/
theorem evaluated (r : ℝ) (hd : d ≠ 0) (ht : 0 < t) (hθ : radius d * radius θ = 1) :
    (t + 1) ^ 5 * form (matrix r (bounded t)) (dot d θ) (dot (twist d) θ) 1 =
      16 * radial d (test d (weights r)) t θ := by
  obtain ⟨h₁, h₂, h₃, h₄, h₅⟩ := compact ht
  rw [collect _ _ _ _ (unit hθ), Angular.expand hd]
  simp only [mul_add, mul_sub, ← mul_assoc] at h₁ h₂ h₃ h₄ h₅ ⊢
  rw [h₁, h₂, h₃, h₄, h₅]
  rw [show (weights r).u = (weights r).a by rfl, show (weights r).v = (weights r).b by rfl,
    show (weights r).w = (weights r).c by rfl]
  ring

theorem positive (hd : d ≠ 0) (hr : r ^ 2 < 1) (hn : r ≠ 0) :
    Pencil.Positive d (test d (weights r)) := by
  intro s hs u hu
  have h := form_nonneg (good hr hn hs) (determinant hr (bounded_sq hs))
    (dot d u) (dot (twist d) u) 1
  apply nonneg_of_mul_nonneg_right _ (by norm_num : (0 : ℝ) < 16)
  rw [← evaluated r hd hs hu]
  exact mul_nonneg (by positivity) h

/-- The two angular contacts of a single functional. -/
theorem tight {φ : V} (hd : d ≠ 0) (ht : 0 < t)
    (hθ : radius d * radius θ = 1) (hφ : radius d * radius φ = 1)
    (x₁ : dot d θ = 0) (y₁ : dot (twist d) θ = 1)
    (x₂ : dot d φ = 0) (y₂ : dot (twist d) φ = -1) :
    radial d (test d (weights (bounded t))) t θ = 0 ∧
    radial d (test d (weights (bounded t))) (1 / t) φ = 0 := by
  have e₁ := evaluated (bounded t) hd ht hθ
  have e₂ := evaluated (bounded t) hd (one_div_pos.mpr ht) hφ
  rw [x₁, y₁, (contacts _).1, mul_zero] at e₁
  rw [x₂, y₂, bounded_inv ht, (contacts _).2, mul_zero] at e₂
  exact ⟨(mul_eq_zero.mp e₁.symm).resolve_left (by norm_num),
    (mul_eq_zero.mp e₂.symm).resolve_left (by norm_num)⟩

/-- Reciprocal, opposite and perpendicular marked rays admit a certificate
as long as the radius differs from one. The unit case is supplied by Mirror. -/
theorem fits {φ : V} (hd : d ≠ 0) (ht : 0 < t) (hn : t ≠ 1)
    (hθ : radius d * radius θ = 1) (hφ : radius d * radius φ = 1)
    (x₁ : dot d θ = 0) (y₁ : dot (twist d) θ = 1)
    (x₂ : dot d φ = 0) (y₂ : dot (twist d) φ = -1) :
    Fits d (t • θ) ((1 / t) • φ) (test d (weights (bounded t))) := by
  refine ⟨nonzero hd (leading (bounded_sq ht)),
    positive hd (bounded_sq ht) (bounded_ne ht hn), ?_⟩
  rw [value_ray d _ ht hθ, value_ray d _ (one_div_pos.mpr ht) hφ]
  exact tight hd ht hθ hφ x₁ y₁ x₂ y₂

end
end Max.Hypotheses.PolyMax.Scratch.Maxima.Duality.RectRay

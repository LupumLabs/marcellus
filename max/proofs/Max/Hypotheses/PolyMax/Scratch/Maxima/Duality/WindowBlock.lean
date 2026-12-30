import Max.Hypotheses.PolyMax.Scratch.Maxima.Duality.RectRay

/-! # A compact polynomial test without symmetry assumptions

The first eight entries of W are the two gradient and six matrix coefficients.
The final two entries determine a multiplier. The compact ray parameter k lies
in (-1,1). Using (x,y,1-k²) as the angular vector removes a common endpoint
zero from the determinant and makes a strict matrix test possible all the way
to k = ±1. The two marked rays are independently prescribed.
-/

namespace Max.Hypotheses.PolyMax.Scratch.Maxima.Duality.WindowBlock

open Jet Inversion Pencil Schur
open Angular (Weights twist test)
open RectRay (bounded bounded_sq)

set_option autoImplicit false
noncomputable section

/-- Eight weights followed by two multiplier parameters. -/
abbrev Data := Fin 10 → ℝ

/-- Signed compact radius, then the two angular coordinates. -/
abbrev Ray := ℝ × ℝ × ℝ

/-- Coordinates for a prescribed pair. -/
abbrev Pair := Ray × Ray

/-- The physical test discards both multiplier parameters. -/
def weights (W : Data) : Weights := ⟨W 0, W 1, W 2, W 3, W 4, W 5, W 6, W 7⟩

/-- Common endpoint factor. -/
def height (k : ℝ) := 1 - k ^ 2

/-- The multiplier after removing the square of the endpoint factor. -/
def offset (W : Data) (k : ℝ) := W 0 + W 8 * k + W 9 * k ^ 2

/-- Polynomial matrix on the whole compactified ray. -/
def matrix (W : Data) (k : ℝ) : Block :=
  let a := (1 - k) ^ 5 / 2
  let b := (1 + k) ^ 5 / 2
  let c := (1 - k) ^ 3 / 2
  let d := (1 + k) ^ 3 / 2
  let m := height k ^ 2 * offset W k
  ⟨a * W 2 + b * W 5 + m, a * W 4 + b * W 7 + m, -a * W 3 + b * W 6,
    -c * (W 0 + W 2) - d * (W 0 + W 5), c * (W 1 + W 3) - d * (W 1 + W 6),
    2 * W 0 + ((1 - k) * W 2 + (1 + k) * W 5) / 2 - offset W k⟩

/-- Matrix derivative with respect to the signed parameter. -/
def slope (W : Data) (k : ℝ) : Block :=
  let a := -5 * (1 - k) ^ 4 / 2
  let b := 5 * (1 + k) ^ 4 / 2
  let c := -3 * (1 - k) ^ 2 / 2
  let d := 3 * (1 + k) ^ 2 / 2
  let e := W 8 + 2 * W 9 * k
  let m := -4 * k * height k * offset W k + height k ^ 2 * e
  ⟨a * W 2 + b * W 5 + m, a * W 4 + b * W 7 + m, -a * W 3 + b * W 6,
    -c * (W 0 + W 2) - d * (W 0 + W 5), c * (W 1 + W 3) - d * (W 1 + W 6),
    (-W 2 + W 5) / 2 - e⟩

/-- Three matrix rows at a ray and the radial derivative of the quadratic form. -/
def rows (W : Data) (z : Ray) : Fin 4 → ℝ :=
  let B := matrix W z.1
  let x := z.2.1
  let y := z.2.2
  let w := height z.1
  ![B.x * x + B.z * y + B.p * w, B.z * x + B.y * y + B.q * w,
    B.p * x + B.q * y + B.c * w, form (slope W z.1) x y w]

/-- Contact equations, linear in W even at an exceptional contact. -/
def Hit (W : Data) (z : Ray) : Prop := rows W z = 0

/-- The ray corresponding to the source at infinity. -/
def origin : Ray := (0, 1, 0)

theorem automatic (W : Data) : Hit W origin := by
  ext i
  fin_cases i <;> norm_num [rows, origin, matrix, slope, height, form, offset] <;> ring

theorem zero (W : Data) (z : Ray) (h : Hit W z) :
    form (matrix W z.1) z.2.1 z.2.2 (height z.1) = 0 := by
  have row (i) : rows W z i = 0 := congrFun h i
  have a := row 0
  have b := row 1
  have c := row 2
  simp [rows] at a b c
  unfold form
  linear_combination z.2.1 * a + z.2.2 * b + height z.1 * c

/-- The offset vanishes on the angle circle. -/
theorem unchanged (W : Data) (k x y : ℝ) (circle : x ^ 2 + y ^ 2 = 1) :
    form (matrix W k) x y (height k) =
    (1 - k) ^ 5 / 2 * (W 2 * x ^ 2 - 2 * W 3 * x * y + W 4 * y ^ 2) +
    (1 + k) ^ 5 / 2 * (W 5 * x ^ 2 + 2 * W 6 * x * y + W 7 * y ^ 2) +
    ((1 - k) ^ 3 / 2 * height k) * (-2 * (W 0 + W 2) * x + 2 * (W 1 + W 3) * y) +
    ((1 + k) ^ 3 / 2 * height k) * (-2 * (W 0 + W 5) * x - 2 * (W 1 + W 6) * y) +
    ((1 - k) / 2 * height k ^ 2) * (2 * W 0 + W 2) +
    ((1 + k) / 2 * height k ^ 2) * (2 * W 0 + W 5) := by
  simp only [matrix, form]
  linear_combination height k ^ 2 * offset W k * circle

variable {d θ φ : V} {t s : ℝ}

private theorem compact (ht : 0 < t) :
    let k := bounded t
    (t + 1) ^ 5 * ((1 - k) ^ 5 / 2) = 16 ∧
    (t + 1) ^ 5 * ((1 + k) ^ 5 / 2) = 16 * t ^ 5 ∧
    (t + 1) ^ 5 * ((1 - k) ^ 3 / 2 * height k) = 16 * t ∧
    (t + 1) ^ 5 * ((1 + k) ^ 3 / 2 * height k) = 16 * t ^ 4 ∧
    (t + 1) ^ 5 * ((1 - k) / 2 * height k ^ 2) = 16 * t ^ 2 ∧
    (t + 1) ^ 5 * ((1 + k) / 2 * height k ^ 2) = 16 * t ^ 3 := by
  dsimp only [height, bounded]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> field_simp <;> ring

/-- Exact transfer to the physical functional, including the scaling constant. -/
theorem evaluated (W : Data) (hd : d ≠ 0) (ht : 0 < t) (hθ : radius d * radius θ = 1) :
    (t + 1) ^ 5 *
      form (matrix W (bounded t)) (dot d θ) (dot (twist d) θ) (height (bounded t)) =
      16 * radial d (test d (weights W)) t θ := by
  obtain ⟨h₁, h₂, h₃, h₄, h₅, h₆⟩ := compact ht
  rw [unchanged _ _ _ _ (Angular.unit hθ), Angular.expand hd]
  simp only [mul_add ((t + 1) ^ 5), ← mul_assoc ((t + 1) ^ 5)] at h₃ h₄ h₅ h₆ ⊢
  rw [h₁, h₂, h₃, h₄, h₅, h₆]
  simp only [weights]
  ring

/-- A scalar determinant test, a strict pivot check, and two contacts. -/
structure Ready (W : Data) (p : Pair) : Prop where
  lead : 0 < W 2
  first : Hit W p.1
  second : Hit W p.2
  good : ∀ k ∈ Set.Icc (-1 : ℝ) 1, Good (matrix W k)
  sign : ∀ k ∈ Set.Icc (-1 : ℝ) 1, 0 ≤ det (matrix W k)

/-- Compact ray coordinates, allowing either sign of the vertical component. -/
def ray (d : V) (t : ℝ) (θ : V) : Ray := (bounded t, dot d θ, dot (twist d) θ)

theorem contact {W : Data} (hd : d ≠ 0) (ht : 0 < t) (hθ : radius d * radius θ = 1)
    (h : Hit W (ray d t θ)) : value d (test d (weights W)) (t • θ) = 0 := by
  have e := evaluated W hd ht hθ
  have ez := zero W _ h
  dsimp only [ray] at ez
  rw [ez, mul_zero] at e
  rw [value_ray d _ ht hθ]
  exact (mul_eq_zero.mp e.symm).resolve_left (by norm_num)

theorem fits {W : Data} (hd : d ≠ 0) (ht : 0 < t) (hs : 0 < s)
    (hθ : radius d * radius θ = 1) (hφ : radius d * radius φ = 1)
    (r : Ready W (ray d t θ, ray d s φ)) : Fits d (t • θ) (s • φ) (test d (weights W)) := by
  refine ⟨Angular.nonzero hd r.lead, ?_, contact hd ht hθ r.first, contact hd hs hφ r.second⟩
  intro z hz ψ hψ
  apply nonneg_of_mul_nonneg_right _ (by norm_num : (0 : ℝ) < 16)
  rw [← evaluated W hd hz hψ]
  have bound := bounded_sq hz
  have mem : bounded z ∈ Set.Icc (-1 : ℝ) 1 := ⟨by nlinarith, by nlinarith⟩
  exact mul_nonneg (by positivity) (form_nonneg (r.good _ mem) (r.sign _ mem) _ _ _)

end
end Max.Hypotheses.PolyMax.Scratch.Maxima.Duality.WindowBlock

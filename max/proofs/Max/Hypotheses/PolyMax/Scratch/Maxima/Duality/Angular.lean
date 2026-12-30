import Max.Hypotheses.PolyMax.Scratch.Maxima.Duality.Pencil
import Max.Hypotheses.PolyMax.Scratch.Maxima.Duality.Schur

/-! # A polynomial matrix for the two-point test

Let d be the vector between the observations. In coordinates along d and its
quarter-turn, the angular vector has unit length. Adding a multiple of the
unit circle equation leaves the source test unchanged. A quadratic numerator
and linear denominator for this multiple lead to a polynomial block matrix.
-/

namespace Max.Hypotheses.PolyMax.Scratch.Maxima.Duality.Angular

open Jet Inversion Pencil Schur Module
set_option autoImplicit false
noncomputable section

/-- Half the two gradient coefficients and the symmetric entries of two
matrix functionals. The two gradients have opposite coefficients. -/
structure Weights where
  m : ℝ
  n : ℝ
  a : ℝ
  b : ℝ
  c : ℝ
  u : ℝ
  v : ℝ
  w : ℝ

/-- The free shift s and coefficients of the multiplier numerator. -/
structure Shift where
  s : ℝ
  i : ℝ
  j : ℝ
  k : ℝ

variable {d θ : V} {W : Weights} {S : Shift}

/-- Quarter turn in the plane. -/
def twist (d : V) : V := (-d.2, d.1)

/-- Polarized matrix evaluation with one slot along d and one perpendicular. -/
def cross (d : V) : Dual ℝ Sym :=
  quad (d + twist d) - quad d - quad (twist d)

/-- The functional on the actual paired jets, for arbitrary noncoincident
observations with difference vector d. -/
def test (d : V) (W : Weights) : Dual ℝ Two where
  toFun J :=
    2 * W.m * dot d (J.1.1 - J.2.1) + 2 * W.n * dot (twist d) (J.1.1 - J.2.1) +
    W.a * quad d J.1.2 + W.b * cross d J.1.2 + W.c * quad (twist d) J.1.2 +
    W.u * quad d J.2.2 + W.v * cross d J.2.2 + W.w * quad (twist d) J.2.2
  map_add' J K := by simp [dot]; ring
  map_smul' s J := by simp [dot]; ring

/-- A multiplier numerator in the physical ratio variable. -/
def num (S : Shift) (t : ℝ) : ℝ := S.i + S.j * t + S.k * t ^ 2

/-- A polynomial block. Its quadratic form is evaluated at (horizontal,
vertical, ratio) rather than (horizontal, vertical, one). -/
def block (W : Weights) (S : Shift) (t : ℝ) : Block where
  x := (t + S.s) * (W.a + t ^ 5 * W.u) + t ^ 2 * num S t
  y := (t + S.s) * (W.c + t ^ 5 * W.w) + t ^ 2 * num S t
  z := (t + S.s) * (-W.b + t ^ 5 * W.v)
  p := -(t + S.s) * (W.m + W.a + t ^ 3 * (W.m + W.u))
  q := (t + S.s) * (W.n + W.b - t ^ 3 * (W.n + W.v))
  c := (t + S.s) * ((2 * W.m + W.a) + t * (2 * W.m + W.u)) - num S t

theorem unit (h : radius d * radius θ = 1) :
    dot d θ ^ 2 + dot (twist d) θ ^ 2 = 1 := by
  rw [← one_pow 2, ← h, mul_pow, radius_sq, radius_sq]
  unfold dot twist
  dsimp
  ring

private theorem along (hd : d ≠ 0) : dot d (invert d) = 1 := by
  have h := radius_pos hd
  have e : dot d (invert d) = (1 / radius d ^ 2) * radius d ^ 2 := by
    simp [invert, dot, radius_sq]
    ring
  rw [e]
  field_simp

private theorem across (d : V) : dot (twist d) (invert d) = 0 := by
  simp [twist, dot, invert]
  ring

private theorem sub (v a b : V) : dot v (a - b) = dot v a - dot v b := by
  simp [dot]
  ring

private theorem mul (v a : V) (t : ℝ) : dot v (t • a) = t * dot v a := by
  simp [dot]
  ring

private theorem matrix (v z : V) : quad v (outer z) = dot v z ^ 2 := by
  rw [quad_outer]
  unfold dot
  ring

private theorem mixed (v z : V) : cross v (outer z) = 2 * dot v z * dot (twist v) z := by
  simp only [cross, LinearMap.sub_apply, matrix, dot, Prod.fst_add, Prod.snd_add]
  ring

private theorem components (hd : d ≠ 0) (t : ℝ) (θ : V) :
    dot d (t • invert d - reflect d θ) = t - dot d θ ∧
    dot (twist d) (t • invert d - reflect d θ) = dot (twist d) θ ∧
    dot d (t • θ - invert d) = t * dot d θ - 1 ∧
    dot (twist d) (t • θ - invert d) = t * dot (twist d) θ := by
  simp only [reflect, sub, mul, along hd, across]
  constructor
  · ring
  simp

/-- Explicit scalar expansion for a prescribed choice of the eight weights. -/
theorem expand (hd : d ≠ 0) (W : Weights) (t : ℝ) (θ : V) :
    radial d (test d W) t θ =
      2 * W.m * (t * (t - dot d θ) - t ^ 3 * (t * dot d θ - 1)) +
      2 * W.n * (t * dot (twist d) θ - t ^ 3 * (t * dot (twist d) θ)) +
      W.a * (t - dot d θ) ^ 2 + W.b * (2 * (t - dot d θ) * dot (twist d) θ) +
      W.c * dot (twist d) θ ^ 2 + W.u * (t ^ 3 * (t * dot d θ - 1) ^ 2) +
      W.v * (t ^ 3 * (2 * (t * dot d θ - 1) * (t * dot (twist d) θ))) +
      W.w * (t ^ 3 * (t * dot (twist d) θ) ^ 2) := by
  obtain ⟨e₁,e₂,e₃,e₄⟩ := components hd t θ
  simp only [radial, test, LinearMap.coe_mk, AddHom.coe_mk, piece, Prod.smul_fst,
    Prod.smul_snd, one_smul, map_smul, smul_eq_mul, matrix, mixed]
  simp only [sub _ (t • _) (t ^ 3 • _), mul, e₁, e₂, e₃, e₄]

/-- The multiplier is t² num(t)/(t+s) on the unit circle constraint. The denominator
has been cleared. Its sign is handled separately in the certificate. -/
theorem evaluated (hd : d ≠ 0) (W : Weights) (S : Shift) (t : ℝ)
    (hθ : radius d * radius θ = 1) :
    form (block W S t) (dot d θ) (dot (twist d) θ) t =
      (t + S.s) * radial d (test d W) t θ := by
  rw [expand hd]
  unfold form block
  dsimp
  linear_combination t ^ 2 * num S t * unit hθ

/-- The resulting test acts nontrivially on the first matrix as soon as its
first diagonal coefficient is positive. -/
theorem nonzero (hd : d ≠ 0) (ha : 0 < W.a) : test d W ≠ 0 := by
  intro h
  have e := LinearMap.congr_fun h (((0 : V), outer (invert d)), 0)
  simp only [test, LinearMap.coe_mk, AddHom.coe_mk, Prod.fst_zero, Prod.snd_zero, map_zero,
    matrix, mixed, along hd, across, LinearMap.zero_apply] at e
  simp [dot] at e
  exact ha.ne' e

/-- A determinant and strict pivot check replaces all source inequalities. -/
theorem positive (hd : d ≠ 0) (hs : 0 ≤ S.s) (h₁ : Good (block W S 1))
    (hdet : ∀ t > 0, 0 ≤ det (block W S t))
    (roots : ∀ t > 0, det (block W S t) = 0 → Good (block W S t)) :
    Pencil.Positive d (test d W) := by
  have hc : Continuous (fun t => (block W S t).c) := by
    simp only [block, num]
    fun_prop
  have hp : Continuous (fun t => pivot (block W S t)) := by
    simp only [pivot, block, num]
    fun_prop
  intro t ht θ hθ
  apply nonneg_of_mul_nonneg_right _ (add_pos_of_pos_of_nonneg ht hs)
  rw [← evaluated hd W S t hθ]
  exact form_nonneg (Schur.path hc.continuousOn hp.continuousOn h₁ hdet roots t ht)
    (hdet t ht) _ _ _

/-- The determinant often factors with one double root at 1 and one at each
marked ratio. The two marked ratios need not be distinct here. -/
theorem from_factor {r s : ℝ} {P : ℝ → ℝ} (hd : d ≠ 0) (hs : 0 ≤ S.s)
    (h₁ : Good (block W S 1)) (hr : Good (block W S r)) (hu : Good (block W S s))
    (hp : ∀ t > 0, 0 < P t)
    (he : ∀ t : ℝ, det (block W S t) = ((t - 1) * (t - r) * (t - s)) ^ 2 * P t) :
    Pencil.Positive d (test d W) := by
  apply positive hd hs h₁
  · intro t ht
    rw [he]
    exact mul_nonneg (sq_nonneg _) (hp t ht).le
  intro t ht e
  rw [he] at e
  have z := sq_eq_zero_iff.mp ((mul_eq_zero.mp e).resolve_right (hp _ ht).ne')
  simp only [mul_eq_zero, sub_eq_zero] at z
  rcases z with (h | h) | h
  · rwa [h]
  · rwa [h]
  rwa [h]

/-- Evaluation in the matrix coordinates detects a contact exactly. -/
theorem contact {t : ℝ} (hd : d ≠ 0) (hs : 0 ≤ S.s) (ht : 0 < t)
    (hθ : radius d * radius θ = 1) :
    value d (test d W) (t • θ) = 0 ↔
      form (block W S t) (dot d θ) (dot (twist d) θ) t = 0 := by
  rw [value_ray d _ ht hθ, evaluated hd W S t hθ, mul_eq_zero,
    or_iff_right (add_pos_of_pos_of_nonneg ht hs).ne']

end
end Max.Hypotheses.PolyMax.Scratch.Maxima.Duality.Angular

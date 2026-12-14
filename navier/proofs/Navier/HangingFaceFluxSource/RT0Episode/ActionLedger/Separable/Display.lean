import Navier.HangingFaceFluxSource.RT0Episode.ActionLedger.StopCalibration.Display

/-! # Separable diagonal metrics displayed by landed cells

A wet landed family on the unit square with action `a(x₁) v₁² + c(x₂) v₂²` has flat second
differences along `x₂` at `v = e₁` and along `x₁` at `v = e₂`. By `Display.flat_kills` each cell
then has `q(e₁) (∂₂m)² = 0` and `q(e₂) (∂₁m)² = 0`; with the kernel inequality every cell has
constant mass, or form `q(e₁) v₁²` and a mass depending on `x₁` only, or form `q(e₂) v₂²` and a mass
depending on `x₂` only. So `a` is a nonnegative constant plus a sum `Σ αⱼ/(pⱼ + qⱼ x₁)` with
`αⱼ ≥ 0`, and likewise `c`. Conversely every such pair with `αⱼ > 0` and positive denominators on
`[0, 1]` is displayed (`Display.displayed_iff`). The same convexity argument applies to prescribed
metrics `Σ Sᵢ/mᵢ` with positive semidefinite `Sᵢ` and affine `mᵢ`: in a separable diagonal one every
summand has constant mass, is an `x₁`-cell or an `x₂`-cell, or has `Sᵢ = 0` and any positive mass,
and a wet landed family has the same summed action (a zero summand becomes a zero cell of constant
mass). Since a landed action is such a sum by definition, the displayed separable diagonal class
is the prescribed one.
-/

open Set

namespace Navier.HangingFaceFluxSource.RT0Episode.ActionLedger.Separable

open PotentialLower (Coord Cell action)
open CornerDominance (slope1 slope2 mass_expand s11 s12 s22 quadratic_expand)
open StopCalibration.Display (flat_kills slope_eq_zero_of_quadratic displayed_iff)

noncomputable section

private theorem mem_square {x : Coord} (h₁ : x.1 ∈ Icc (0 : ℝ) 1) (h₂ : x.2 ∈ Icc (0 : ℝ) 1) :
    x ∈ Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1 := ⟨h₁, h₂⟩

/-- A cell whose form vanishes on `e₁` has form `q(e₂) v₂²`. -/
private theorem form_of_first_zero (K : Cell) (h : K.quadratic (1, 0) = 0) (v : Coord) :
    K.quadratic v = K.quadratic (0, 1) * v.2 ^ 2 := by
  have e (w : Coord) := quadratic_expand K w
  have z : s11 K = 0 := h
  have b : s12 K = 0 := by
    by_contra hb
    have k := K.quadratic_nonneg (-(s22 K + 1) / (2 * s12 K), 1)
    rw [e, z] at k
    have h2 : 2 * s12 K * (-(s22 K + 1) / (2 * s12 K)) = -(s22 K + 1) := by
      field_simp
    simp only [zero_mul, one_pow, mul_one, zero_add] at k
    linarith
  rw [e v, z, b]
  simp [s22]

/-- A cell whose form vanishes on `e₂` has form `q(e₁) v₁²`. -/
private theorem form_of_second_zero (K : Cell) (h : K.quadratic (0, 1) = 0) (v : Coord) :
    K.quadratic v = K.quadratic (1, 0) * v.1 ^ 2 := by
  have e (w : Coord) := quadratic_expand K w
  have z : s22 K = 0 := h
  have b : s12 K = 0 := by
    by_contra hb
    have k := K.quadratic_nonneg (1, -(s11 K + 1) / (2 * s12 K))
    rw [e, z] at k
    have h2 : 2 * s12 K * (-(s11 K + 1) / (2 * s12 K)) = -(s11 K + 1) := by
      field_simp
    simp only [zero_mul, one_pow, mul_one, add_zero] at k
    linarith
  rw [e v, z, b]
  simp [s11]

/-- Headline (displayed separable cells). In a wet landed family whose action on the unit square
is `a(x₁) v₁² + c(x₂) v₂²`, every cell has constant mass, or has form `q(e₁) v₁²` and a mass that
depends on `x₁` only, or has form `q(e₂) v₂²` and a mass that depends on `x₂` only. -/
theorem separable_cells {ι : Type*} [Fintype ι] (cells : ι → Cell)
    (wet : ∀ x ∈ Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1, ∀ i, 0 < (cells i).mass x) (a c : ℝ → ℝ)
    (sep : ∀ x ∈ Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1, ∀ v : Coord,
      action cells x v = a x.1 * v.1 ^ 2 + c x.2 * v.2 ^ 2) (i : ι) :
    (∀ x y : Coord, (cells i).mass x = (cells i).mass y) ∨
      ((∀ x y : Coord, x.1 = y.1 → (cells i).mass x = (cells i).mass y) ∧
        ∀ v : Coord, (cells i).quadratic v = (cells i).quadratic (1, 0) * v.1 ^ 2) ∨
      ((∀ x y : Coord, x.2 = y.2 → (cells i).mass x = (cells i).mass y) ∧
        ∀ v : Coord, (cells i).quadratic v = (cells i).quadratic (0, 1) * v.2 ^ 2) := by
  have ev (x : Coord) (h₁ : x.1 ∈ Icc (0 : ℝ) 1) (h₂ : x.2 ∈ Icc (0 : ℝ) 1) (v : Coord) :=
    sep x (mem_square h₁ h₂) v
  have w (x : Coord) (h₁ : x.1 ∈ Icc (0 : ℝ) 1) (h₂ : x.2 ∈ Icc (0 : ℝ) 1) (j : ι) :=
    wet x (mem_square h₁ h₂) j
  have c₂ : ((1 / 2, 1 / 2) : Coord) + (1 / 2 : ℝ) • ((0, 1) : Coord) = (1 / 2, 1) := by
    ext <;> norm_num
  have c₂' : ((1 / 2, 1 / 2) : Coord) - (1 / 2 : ℝ) • ((0, 1) : Coord) = (1 / 2, 0) := by
    ext <;> norm_num
  have c₁ : ((1 / 2, 1 / 2) : Coord) + (1 / 2 : ℝ) • ((1, 0) : Coord) = (1, 1 / 2) := by
    ext <;> norm_num
  have c₁' : ((1 / 2, 1 / 2) : Coord) - (1 / 2 : ℝ) • ((1, 0) : Coord) = (0, 1 / 2) := by
    ext <;> norm_num
  -- Flat along `x₂` at `v = e₁`: `q(e₁) (∂₂m)² = 0`.
  have k₁ := flat_kills cells (x := (1 / 2, 1 / 2)) (u := (0, 1)) (v := (1, 0)) (t := 1 / 2)
    (by norm_num) (fun j => by
      rw [c₂, c₂']
      exact ⟨w _ (by norm_num) (by norm_num) j, w _ (by norm_num) (by norm_num) j,
        w _ (by norm_num) (by norm_num) j⟩)
    (by
      rw [c₂, c₂', ev _ (by norm_num) (by norm_num), ev _ (by norm_num) (by norm_num),
        ev _ (by norm_num) (by norm_num)]
      ring) i
  -- Flat along `x₁` at `v = e₂`: `q(e₂) (∂₁m)² = 0`.
  have k₂ := flat_kills cells (x := (1 / 2, 1 / 2)) (u := (1, 0)) (v := (0, 1)) (t := 1 / 2)
    (by norm_num) (fun j => by
      rw [c₁, c₁']
      exact ⟨w _ (by norm_num) (by norm_num) j, w _ (by norm_num) (by norm_num) j,
        w _ (by norm_num) (by norm_num) j⟩)
    (by
      rw [c₁, c₁', ev _ (by norm_num) (by norm_num), ev _ (by norm_num) (by norm_num),
        ev _ (by norm_num) (by norm_num)]
      ring) i
  simp only [mul_zero, zero_add, mul_one, add_zero] at k₁ k₂
  set K := cells i
  have me := mass_expand K
  by_cases s₂ : slope2 K = 0
  · by_cases s₁ : slope1 K = 0
    · left
      intro x y
      rw [me x, me y, s₁, s₂]
      ring
    · right; left
      have q₂ : K.quadratic (0, 1) = 0 := by
        rcases mul_eq_zero.1 k₂ with h | h
        · exact h
        · exact absurd (pow_eq_zero_iff two_ne_zero |>.1 h) s₁
      refine ⟨fun x y hxy => ?_, form_of_second_zero K q₂⟩
      rw [me x, me y, s₂, hxy]
      ring
  · right; right
    have q₁ : K.quadratic (1, 0) = 0 := by
      rcases mul_eq_zero.1 k₁ with h | h
      · exact h
      · exact absurd (pow_eq_zero_iff two_ne_zero |>.1 h) s₂
    have s₁ : slope1 K = 0 := by
      have := slope_eq_zero_of_quadratic q₁
      simpa using this
    refine ⟨fun x y hxy => ?_, form_of_first_zero K q₁⟩
    rw [me x, me y, s₁, hxy]
    ring

/-- The coefficients of a displayed separable diagonal action: `a(x₁)` is the sum of the
nonnegative `q_i(e₁)` over the masses `m_i(x₁, 0)`, and `c(x₂)` the sum of `q_i(e₂)` over
`m_i(0, x₂)`; each such mass is affine in its one coordinate. -/
theorem separable_coefficients {ι : Type*} [Fintype ι] (cells : ι → Cell)
    (wet : ∀ x ∈ Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1, ∀ i, 0 < (cells i).mass x) (a c : ℝ → ℝ)
    (sep : ∀ x ∈ Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1, ∀ v : Coord,
      action cells x v = a x.1 * v.1 ^ 2 + c x.2 * v.2 ^ 2)
    {x : Coord} (hx : x ∈ Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1) :
    a x.1 = ∑ i, (cells i).quadratic (1, 0) / (cells i).mass (x.1, 0) ∧
      c x.2 = ∑ i, (cells i).quadratic (0, 1) / (cells i).mass (0, x.2) := by
  have e₁ := sep x hx (1, 0)
  have e₂ := sep x hx (0, 1)
  simp only [one_pow, mul_one, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
    mul_zero, add_zero, zero_add] at e₁ e₂
  rw [← e₁, ← e₂]
  simp only [action]
  constructor <;> refine Finset.sum_congr rfl fun i _ => ?_
  · rcases separable_cells cells wet a c sep i with h | ⟨h, -⟩ | ⟨-, h⟩
    · rw [h x (x.1, 0)]
    · rw [h x (x.1, 0) rfl]
    · rw [h (1, 0)]
      simp
  · rcases separable_cells cells wet a c sep i with h | ⟨-, h⟩ | ⟨h, -⟩
    · rw [h x (0, x.2)]
    · rw [h (0, 1)]
      simp
    · rw [h x (0, x.2) rfl]

/-- Headline (the displayed class). For `a₀, c₀ ≥ 0`, positive numerators and denominators
positive on `[0, 1]`, some wet landed family has action
`(a₀ + Σⱼ αⱼ/(pⱼ + qⱼ x₁)) v₁² + (c₀ + Σₖ γₖ/(p'ₖ + q'ₖ x₂)) v₂²` on the unit square. -/
theorem separable_displayed {J K : Type*} [Fintype J] [Fintype K] {a₀ c₀ : ℝ} (ha₀ : 0 ≤ a₀)
    (hc₀ : 0 ≤ c₀) (α p q : J → ℝ) (hα : ∀ j, 0 < α j)
    (hp : ∀ j, ∀ x ∈ Icc (0 : ℝ) 1, 0 < p j + q j * x) (γ p' q' : K → ℝ) (hγ : ∀ k, 0 < γ k)
    (hp' : ∀ k, ∀ y ∈ Icc (0 : ℝ) 1, 0 < p' k + q' k * y) :
    ∃ cells : Option (J ⊕ K) → Cell,
      (∀ x ∈ Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1, ∀ i, 0 < (cells i).mass x) ∧
      ∀ x ∈ Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1, ∀ v : Coord, action cells x v =
        (a₀ + ∑ j, α j / (p j + q j * x.1)) * v.1 ^ 2 +
          (c₀ + ∑ k, γ k / (p' k + q' k * x.2)) * v.2 ^ 2 := by
  -- Each summand passes the one-cell test of `displayed_iff`.
  have base := (displayed_iff 1 0 0 a₀ 0 c₀).2 ⟨1, one_pos, fun v => by
    simp only [zero_mul, add_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
      mul_zero]
    positivity⟩
  have first (j : J) := (displayed_iff (p j) (q j) 0 (α j) 0 0).2
    ⟨α j / (q j ^ 2 + 1), div_pos (hα j) (by positivity), fun v => by
      simp only [zero_mul, add_zero, mul_zero]
      have h1 : 0 < q j ^ 2 + 1 := by positivity
      rw [div_mul_eq_mul_div, div_le_iff₀ h1]
      nlinarith [sq_nonneg v.1, sq_nonneg (q j * v.1), (hα j).le,
        mul_nonneg (hα j).le (sq_nonneg v.1)]⟩
  have second (k : K) := (displayed_iff (p' k) 0 (q' k) 0 0 (γ k)).2
    ⟨γ k / (q' k ^ 2 + 1), div_pos (hγ k) (by positivity), fun v => by
      simp only [zero_mul, zero_add, mul_zero]
      have h1 : 0 < q' k ^ 2 + 1 := by positivity
      rw [div_mul_eq_mul_div, div_le_iff₀ h1]
      nlinarith [sq_nonneg v.2, sq_nonneg (q' k * v.2), (hγ k).le,
        mul_nonneg (hγ k).le (sq_nonneg v.2)]⟩
  choose K₀ hK₀ using base
  choose K₁ hK₁ using first
  choose K₂ hK₂ using second
  let cells : Option (J ⊕ K) → Cell := fun i => match i with
    | none => K₀
    | some (Sum.inl j) => K₁ j
    | some (Sum.inr k) => K₂ k
  refine ⟨cells, fun x hx i => ?_, fun x hx v => ?_⟩
  · rcases i with _ | j | k
    · change 0 < K₀.mass x
      rw [hK₀.2]
      norm_num
    · change 0 < (K₁ j).mass x
      rw [(hK₁ j).2]
      simpa using hp j x.1 hx.1
    · change 0 < (K₂ k).mass x
      rw [(hK₂ k).2]
      simpa using hp' k x.2 hx.2
  · simp only [action, Fintype.sum_option, Fintype.sum_sum_type, cells]
    rw [hK₀.1, hK₀.2]
    simp only [(hK₁ _).1, (hK₁ _).2, (hK₂ _).1, (hK₂ _).2]
    simp only [mul_zero, zero_mul, add_zero, zero_add]
    rw [add_mul, add_mul, Finset.sum_mul, Finset.sum_mul]
    have e₁ (j : J) : α j * v.1 ^ 2 / (p j + q j * x.1) = α j / (p j + q j * x.1) * v.1 ^ 2 := by
      ring
    have e₂ (k : K) : γ k * v.2 ^ 2 / (p' k + q' k * x.2) =
        γ k / (p' k + q' k * x.2) * v.2 ^ 2 := by
      ring
    simp only [e₁, e₂]
    ring

/-! ## Prescribed metrics -/

private theorem second_difference_term {q m d : ℝ} (hm : 0 < m) (hp : 0 < m + d)
    (hn : 0 < m - d) :
    q / (m + d) + q / (m - d) - 2 * (q / m) = 2 * q * d ^ 2 / (m * (m + d) * (m - d)) := by
  field_simp
  ring

/-- A flat second difference of a sum `Σ qᵢ/mᵢ` with `qᵢ ≥ 0` and affine positive `mᵢ` kills each
`qᵢ dᵢ²`, where `dᵢ` is the change of `mᵢ` over the step. -/
private theorem flat_sum {ι : Type*} [Fintype ι] (q m d : ι → ℝ) (hq : ∀ i, 0 ≤ q i)
    (hm : ∀ i, 0 < m i ∧ 0 < m i + d i ∧ 0 < m i - d i)
    (flat : ∑ i, q i / (m i + d i) + ∑ i, q i / (m i - d i) - 2 * ∑ i, q i / m i = 0) (i : ι) :
    q i * d i ^ 2 = 0 := by
  rw [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib] at flat
  have term (j : ι) : q j / (m j + d j) + q j / (m j - d j) - 2 * (q j / m j) =
      2 * q j * d j ^ 2 / (m j * (m j + d j) * (m j - d j)) :=
    second_difference_term (hm j).1 (hm j).2.1 (hm j).2.2
  simp only [term] at flat
  have nonneg (j : ι) : 0 ≤ 2 * q j * d j ^ 2 / (m j * (m j + d j) * (m j - d j)) := by
    obtain ⟨h1, h2, h3⟩ := hm j
    have := hq j
    positivity
  have z := (Finset.sum_eq_zero_iff_of_nonneg fun j _ => nonneg j).1 flat i (Finset.mem_univ i)
  have den : 0 < m i * (m i + d i) * (m i - d i) := by
    obtain ⟨a, b, c⟩ := hm i
    positivity
  rw [div_eq_zero_iff, or_iff_left den.ne'] at z
  linarith

/-- Headline (prescribed separable metrics). Let `Sᵢ = [[Aᵢ, Bᵢ], [Bᵢ, Cᵢ]]` be positive
semidefinite and `mᵢ = m⁰ᵢ + gᵢ·x` positive on the unit square. If `Σ Sᵢ(v)/mᵢ(x)` equals
`a(x₁) v₁² + c(x₂) v₂²` there, then each `i` has constant mass, or `Bᵢ = Cᵢ = 0` and a mass
depending on `x₁` only, or `Aᵢ = Bᵢ = 0` and a mass depending on `x₂` only, or `Sᵢ = 0`. -/
theorem prescribed_separable {ι : Type*} [Fintype ι] (A B C m₀ g₁ g₂ : ι → ℝ)
    (psd : ∀ i, 0 ≤ A i ∧ 0 ≤ C i ∧ B i ^ 2 ≤ A i * C i)
    (wet : ∀ x ∈ Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1, ∀ i, 0 < m₀ i + g₁ i * x.1 + g₂ i * x.2)
    (a c : ℝ → ℝ)
    (sep : ∀ x ∈ Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1, ∀ v : Coord,
      ∑ i, (A i * v.1 ^ 2 + 2 * B i * v.1 * v.2 + C i * v.2 ^ 2) /
        (m₀ i + g₁ i * x.1 + g₂ i * x.2) = a x.1 * v.1 ^ 2 + c x.2 * v.2 ^ 2) (i : ι) :
    (g₁ i = 0 ∧ g₂ i = 0) ∨ (g₂ i = 0 ∧ B i = 0 ∧ C i = 0) ∨ (g₁ i = 0 ∧ A i = 0 ∧ B i = 0) ∨
      (A i = 0 ∧ B i = 0 ∧ C i = 0) := by
  have w (x : Coord) (h₁ : x.1 ∈ Icc (0 : ℝ) 1) (h₂ : x.2 ∈ Icc (0 : ℝ) 1) (j : ι) :=
    wet x (mem_square h₁ h₂) j
  -- Along `x₂` at `v = e₁`.
  have k₁ := flat_sum A (fun j => m₀ j + g₁ j * (1 / 2) + g₂ j * (1 / 2)) (fun j => g₂ j / 2)
    (fun j => (psd j).1)
    (fun j => ⟨w (1 / 2, 1 / 2) (by norm_num) (by norm_num) j,
      by have := w (1 / 2, 1) (by norm_num) (by norm_num) j; simp only at this; linarith,
      by have := w (1 / 2, 0) (by norm_num) (by norm_num) j; simp only at this; linarith⟩)
    (by
      have e₁ := sep (1 / 2, 1) (mem_square (by norm_num) (by norm_num)) (1, 0)
      have e₂ := sep (1 / 2, 0) (mem_square (by norm_num) (by norm_num)) (1, 0)
      have e₃ := sep (1 / 2, 1 / 2) (mem_square (by norm_num) (by norm_num)) (1, 0)
      simp only [one_pow, mul_one, mul_zero, add_zero, ne_eq, OfNat.ofNat_ne_zero,
        not_false_eq_true, zero_pow] at e₁ e₂ e₃
      have r₁ : ∑ j, A j / (m₀ j + g₁ j * (1 / 2) + g₂ j * (1 / 2) + g₂ j / 2) =
          ∑ j, A j / (m₀ j + g₁ j * (1 / 2) + g₂ j) :=
        Finset.sum_congr rfl fun j _ => by ring_nf
      have r₂ : ∑ j, A j / (m₀ j + g₁ j * (1 / 2) + g₂ j * (1 / 2) - g₂ j / 2) =
          ∑ j, A j / (m₀ j + g₁ j * (1 / 2)) :=
        Finset.sum_congr rfl fun j _ => by ring_nf
      rw [r₁, r₂, e₁, e₂, e₃]
      ring) i
  -- Along `x₁` at `v = e₂`.
  have k₂ := flat_sum C (fun j => m₀ j + g₁ j * (1 / 2) + g₂ j * (1 / 2)) (fun j => g₁ j / 2)
    (fun j => (psd j).2.1)
    (fun j => ⟨w (1 / 2, 1 / 2) (by norm_num) (by norm_num) j,
      by have := w (1, 1 / 2) (by norm_num) (by norm_num) j; simp only at this; linarith,
      by have := w (0, 1 / 2) (by norm_num) (by norm_num) j; simp only at this; linarith⟩)
    (by
      have e₁ := sep (1, 1 / 2) (mem_square (by norm_num) (by norm_num)) (0, 1)
      have e₂ := sep (0, 1 / 2) (mem_square (by norm_num) (by norm_num)) (0, 1)
      have e₃ := sep (1 / 2, 1 / 2) (mem_square (by norm_num) (by norm_num)) (0, 1)
      simp only [one_pow, mul_one, mul_zero, add_zero, zero_add, ne_eq,
        OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow] at e₁ e₂ e₃
      have r₁ : ∑ j, C j / (m₀ j + g₁ j * (1 / 2) + g₂ j * (1 / 2) + g₁ j / 2) =
          ∑ j, C j / (m₀ j + g₁ j + g₂ j * (1 / 2)) :=
        Finset.sum_congr rfl fun j _ => by ring_nf
      have r₂ : ∑ j, C j / (m₀ j + g₁ j * (1 / 2) + g₂ j * (1 / 2) - g₁ j / 2) =
          ∑ j, C j / (m₀ j + g₂ j * (1 / 2)) :=
        Finset.sum_congr rfl fun j _ => by ring_nf
      rw [r₁, r₂, e₁, e₂, e₃]
      ring) i
  obtain ⟨hA, hC, hB⟩ := psd i
  have z₁ : A i = 0 ∨ g₂ i = 0 := by
    rcases mul_eq_zero.1 k₁ with h | h
    · exact Or.inl h
    · exact Or.inr (by have := pow_eq_zero_iff two_ne_zero |>.1 h; linarith)
  have z₂ : C i = 0 ∨ g₁ i = 0 := by
    rcases mul_eq_zero.1 k₂ with h | h
    · exact Or.inl h
    · exact Or.inr (by have := pow_eq_zero_iff two_ne_zero |>.1 h; linarith)
  have bA (h : A i = 0) : B i = 0 := by
    have : B i ^ 2 ≤ 0 := by rw [h, zero_mul] at hB; exact hB
    exact pow_eq_zero_iff two_ne_zero |>.1 (le_antisymm this (sq_nonneg _))
  have bC (h : C i = 0) : B i = 0 := by
    have : B i ^ 2 ≤ 0 := by rw [h, mul_zero] at hB; exact hB
    exact pow_eq_zero_iff two_ne_zero |>.1 (le_antisymm this (sq_nonneg _))
  rcases z₁ with a0 | g0 <;> rcases z₂ with c0 | g1
  · exact Or.inr (Or.inr (Or.inr ⟨a0, bA a0, c0⟩))
  · exact Or.inr (Or.inr (Or.inl ⟨g1, a0, bA a0⟩))
  · exact Or.inr (Or.inl ⟨g0, bC c0, c0⟩)
  · exact Or.inl ⟨g1, g0⟩

/-- Headline (prescribed separable metrics are displayed). A prescribed separable diagonal metric
`Σ Sᵢ/mᵢ` as in `prescribed_separable` is the action of a wet landed family on the unit square. -/
theorem prescribed_displayed {ι : Type*} [Fintype ι] (A B C m₀ g₁ g₂ : ι → ℝ)
    (psd : ∀ i, 0 ≤ A i ∧ 0 ≤ C i ∧ B i ^ 2 ≤ A i * C i)
    (wet : ∀ x ∈ Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1, ∀ i, 0 < m₀ i + g₁ i * x.1 + g₂ i * x.2)
    (a c : ℝ → ℝ)
    (sep : ∀ x ∈ Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1, ∀ v : Coord,
      ∑ i, (A i * v.1 ^ 2 + 2 * B i * v.1 * v.2 + C i * v.2 ^ 2) /
        (m₀ i + g₁ i * x.1 + g₂ i * x.2) = a x.1 * v.1 ^ 2 + c x.2 * v.2 ^ 2) :
    ∃ cells : ι → Cell, (∀ x ∈ Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1, ∀ i, 0 < (cells i).mass x) ∧
      ∀ x ∈ Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1, ∀ v : Coord,
        action cells x v = a x.1 * v.1 ^ 2 + c x.2 * v.2 ^ 2 := by
  have one (i : ι) : ∃ K : Cell, (∀ x ∈ Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1, 0 < K.mass x) ∧
      ∀ x ∈ Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1, ∀ v : Coord, K.quadratic v / K.mass x =
        (A i * v.1 ^ 2 + 2 * B i * v.1 * v.2 + C i * v.2 ^ 2) /
          (m₀ i + g₁ i * x.1 + g₂ i * x.2) := by
    obtain ⟨hA, hC, hB⟩ := psd i
    have form_nonneg (v : Coord) : 0 ≤ A i * v.1 ^ 2 + 2 * B i * v.1 * v.2 + C i * v.2 ^ 2 := by
      rcases hA.eq_or_lt with h | h
      · have : B i = 0 := by
          have : B i ^ 2 ≤ 0 := by rw [← h, zero_mul] at hB; exact hB
          exact pow_eq_zero_iff two_ne_zero |>.1 (le_antisymm this (sq_nonneg _))
        rw [← h, this]
        nlinarith [sq_nonneg v.2]
      · have e : A i * (A i * v.1 ^ 2 + 2 * B i * v.1 * v.2 + C i * v.2 ^ 2) =
            (A i * v.1 + B i * v.2) ^ 2 + (A i * C i - B i ^ 2) * v.2 ^ 2 := by ring
        have : 0 ≤ A i * (A i * v.1 ^ 2 + 2 * B i * v.1 * v.2 + C i * v.2 ^ 2) := by
          rw [e]
          nlinarith [sq_nonneg (A i * v.1 + B i * v.2), sq_nonneg v.2]
        exact (mul_nonneg_iff_of_pos_left h).1 this
    -- Either the pair passes the one-cell test, or the form vanishes.
    have test : (∃ ε > 0, ∀ v : Coord, ε * (g₁ i * v.1 + g₂ i * v.2) ^ 2 ≤
        A i * v.1 ^ 2 + 2 * B i * v.1 * v.2 + C i * v.2 ^ 2) ∨
        (A i = 0 ∧ B i = 0 ∧ C i = 0) := by
      rcases prescribed_separable A B C m₀ g₁ g₂ psd wet a c sep i with
        ⟨h₁, h₂⟩ | ⟨h₂, hb, hc⟩ | ⟨h₁, ha, hb⟩ | h
      · exact Or.inl ⟨1, one_pos, fun v => by rw [h₁, h₂]; simpa using form_nonneg v⟩
      · rcases hA.eq_or_lt with z | z
        · exact Or.inr ⟨z.symm, hb, hc⟩
        · refine Or.inl ⟨A i / (g₁ i ^ 2 + 1), div_pos z (by positivity), fun v => ?_⟩
          rw [h₂, hb, hc]
          simp only [zero_mul, add_zero, mul_zero]
          have h1 : 0 < g₁ i ^ 2 + 1 := by positivity
          rw [div_mul_eq_mul_div, div_le_iff₀ h1]
          nlinarith [sq_nonneg v.1, sq_nonneg (g₁ i * v.1), mul_nonneg z.le (sq_nonneg v.1)]
      · rcases hC.eq_or_lt with z | z
        · exact Or.inr ⟨ha, hb, z.symm⟩
        · refine Or.inl ⟨C i / (g₂ i ^ 2 + 1), div_pos z (by positivity), fun v => ?_⟩
          rw [h₁, ha, hb]
          simp only [zero_mul, zero_add, mul_zero]
          have h1 : 0 < g₂ i ^ 2 + 1 := by positivity
          rw [div_mul_eq_mul_div, div_le_iff₀ h1]
          nlinarith [sq_nonneg v.2, sq_nonneg (g₂ i * v.2), mul_nonneg z.le (sq_nonneg v.2)]
      · exact Or.inr h
    rcases test with t | ⟨ha, hb, hc⟩
    · obtain ⟨K, hq, hm⟩ := (displayed_iff (m₀ i) (g₁ i) (g₂ i) (A i) (B i) (C i)).2 t
      refine ⟨K, fun x hx => ?_, fun x hx v => ?_⟩
      · rw [hm]
        exact wet x hx i
      · rw [hq, hm]
    · obtain ⟨K, hq, hm⟩ := (displayed_iff 1 0 0 0 0 0).2 ⟨1, one_pos, fun v => by simp⟩
      refine ⟨K, fun x hx => ?_, fun x hx v => ?_⟩
      · rw [hm]
        norm_num
      · rw [hq, ha, hb, hc]
        simp
  choose cells hw he using one
  refine ⟨cells, fun x hx i => hw i x hx, fun x hx v => ?_⟩
  rw [← sep x hx v]
  exact Finset.sum_congr rfl fun i _ => he i x hx v

end

/-- info: 'Navier.HangingFaceFluxSource.RT0Episode.ActionLedger.Separable.separable_cells'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms separable_cells

/-- info: 'Navier.HangingFaceFluxSource.RT0Episode.ActionLedger.Separable.separable_coefficients'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms separable_coefficients

/-- info: 'Navier.HangingFaceFluxSource.RT0Episode.ActionLedger.Separable.separable_displayed'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms separable_displayed

/-- info: 'Navier.HangingFaceFluxSource.RT0Episode.ActionLedger.Separable.prescribed_separable'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms prescribed_separable

/-- info: 'Navier.HangingFaceFluxSource.RT0Episode.ActionLedger.Separable.prescribed_displayed'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms prescribed_displayed

end Navier.HangingFaceFluxSource.RT0Episode.ActionLedger.Separable

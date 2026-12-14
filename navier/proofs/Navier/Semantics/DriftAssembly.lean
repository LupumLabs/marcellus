import Navier.Semantics.DriftSharp

/-! Assembly of the sharp drift pencil from nodal moments, for the rows of `assembly.rs` and the
forms of `shape.rs`.

With moments `F_m (x) = ∫_0^x y^m γ` and increments `D_m (e) = F_m (x_{e+1}) - F_m (x_e)`,
the hats and their primitives are linear and quadratic on each element, and the cubic terms of
`φ_i Φ_j - φ_j Φ_i` cancel, so `H i j - H j i` is a combination of `D_0, D_1, D_2` on the two
elements right of node `i - 1`. At `Δ = 1/5` the combination for `20 B`, `B = (H - Hᵀ) / 2`,
is the integer form `shape.rs` evaluates: `near i` for column `i - 1`, `w_j far i` below it.
The kernel's interval of a form takes `lo` on a positive coefficient and `hi` otherwise, so it
holds the form at every moment in the premises. With `0 < t`, `0 ≤ a`, `b = d / t`, the rows
`30 t floor ≤ t λ 30 M + d 30 K`, `30 t lo ≤ t λ 30 M + d 30 K ≤ 30 t hi` and
`20 lo ≤ a L`, `a U ≤ 20 hi` then put `λ M - (a G - b K) = λ M + b K + i a B` in the box of
`DefiniteCertificate`, entry `(i, j)` for `j < i`, imaginary part `a B i j`: the hypothesis
of `scalar_relaxation_of_certificate`. -/

namespace Navier.Semantics.DriftAssembly

open MeasureTheory Set Finset Matrix
open DriftRelaxation DriftGalerkin DefiniteCertificate DriftSharp

set_option autoImplicit false

noncomputable section

/-! ### Moments and hats on one element -/

/-- Moment `F_m (x) = ∫_0^x y^m γ (y) dy`. -/
def moment (γ : ℝ → ℝ) (m : ℕ) (x : ℝ) : ℝ := ∫ y in (0 : ℝ)..x, y ^ m * γ y

/-- Increment `D_m (e) = F_m (x_{e+1}) - F_m (x_e)` over element `e`. -/
def increment (γ : ℝ → ℝ) (N : ℕ) (L : ℝ) (m e : ℕ) : ℝ :=
  moment γ m (node N L (e + 1)) - moment γ m (node N L e)

/-- Antisymmetric shear entry `B i j = (H i j - H j i) / 2`. -/
def antisymmetric (γ : ℝ → ℝ) (N : ℕ) (L : ℝ) (i j : ℕ) : ℝ :=
  (shearEntry γ N L i j - shearEntry γ N L j i) / 2

/-- Hat primitive `Φ_j (x_e)`: `Δ / 2` per element of the support of `φ_j` left of `x_e`. -/
def nodePrimitive (N : ℕ) (L : ℝ) (j e : ℕ) : ℝ :=
  width N L / 2 * ((if j < e then 1 else 0) + (if 0 < j ∧ j ≤ e then 1 else 0))

/-- `[j = e]`. -/
def kronecker (j e : ℕ) : ℝ := if j = e then 1 else 0

private theorem node_le_succ {N : ℕ} {L : ℝ} (hN : 0 < N) (hL : 0 < L) (e : ℕ) :
    node N L e ≤ node N L (e + 1) := by
  rw [node_succ]; linarith [width_pos hN hL]

/-- On element `e`, `φ_j = [j = e] + ([j = e + 1] - [j = e]) (x - x_e) / Δ`. -/
theorem hat_element {N : ℕ} {L : ℝ} (hN : 0 < N) (hL : 0 < L) (j e : ℕ) {x : ℝ}
    (hx : x ∈ Icc (node N L e) (node N L (e + 1))) :
    hat N L j x =
      kronecker j e + (kronecker j (e + 1) - kronecker j e) * ((x - node N L e) / width N L) := by
  have hw := width_pos hN hL
  have shift : (x - node N L e) / width N L = x / width N L - e := by
    simp only [node]; field_simp
  rw [shift]
  set y := x / width N L with hy
  have ylo : (e : ℝ) ≤ y := by
    rw [hy, le_div_iff₀ hw]; exact hx.1
  have yhi : y ≤ e + 1 := by
    rw [hy, div_le_iff₀ hw]
    have := hx.2
    simp only [node, Nat.cast_add, Nat.cast_one] at this
    linarith
  unfold hat kronecker
  rw [← hy]
  by_cases h1 : j = e
  · subst h1
    rw [if_pos rfl, if_neg (by omega), abs_of_nonneg (by linarith), max_eq_right (by linarith)]
    ring
  · by_cases h2 : j = e + 1
    · subst h2
      rw [if_neg h1, if_pos rfl, Nat.cast_add, Nat.cast_one, abs_of_nonpos (by linarith),
        max_eq_right (by linarith)]
      ring
    · rw [if_neg h1, if_neg h2, sub_self, zero_mul, add_zero]
      apply max_eq_left
      rcases lt_or_gt_of_ne h1 with hlt | hgt
      · have : (j : ℝ) + 1 ≤ e := by exact_mod_cast hlt
        rw [abs_of_nonneg (by linarith)]; linarith
      · have : (e : ℝ) + 2 ≤ j := by
          have : e + 2 ≤ j := by omega
          exact_mod_cast this
        rw [abs_of_nonpos (by linarith)]; linarith

private theorem integral_hat_element {N : ℕ} {L : ℝ} (hN : 0 < N) (hL : 0 < L) (j e : ℕ) {x : ℝ}
    (hx : x ∈ Icc (node N L e) (node N L (e + 1))) :
    ∫ t in node N L e..x, hat N L j t = kronecker j e * (x - node N L e) +
      (kronecker j (e + 1) - kronecker j e) * ((x - node N L e) ^ 2 / (2 * width N L)) := by
  have hw := (width_pos hN hL).ne'
  set κ := kronecker j e
  set σ := kronecker j (e + 1) - kronecker j e
  have same : EqOn (hat N L j) (fun t => κ + σ * ((t - node N L e) / width N L))
      (uIcc (node N L e) x) := by
    intro t ht
    rw [uIcc_of_le hx.1] at ht
    exact hat_element hN hL j e ⟨ht.1, ht.2.trans hx.2⟩
  rw [intervalIntegral.integral_congr same]
  have deriv : ∀ t ∈ uIcc (node N L e) x, HasDerivAt
      (fun t => κ * (t - node N L e) + σ * ((t - node N L e) ^ 2 / (2 * width N L)))
      (κ + σ * ((t - node N L e) / width N L)) t := by
    intro t _
    have d1 : HasDerivAt (fun t : ℝ => t - node N L e) 1 t := (hasDerivAt_id t).sub_const _
    have h := (d1.const_mul κ).add (((d1.fun_pow 2).div_const (2 * width N L)).const_mul σ)
    refine h.congr_deriv ?_
    field_simp
    ring
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt deriv
    ((by fun_prop : Continuous fun t => κ + σ * ((t - node N L e) / width N L)).intervalIntegrable
      _ _)]
  simp

/-- `Φ_j (x_e)` is `nodePrimitive N L j e`. -/
theorem hatPrimitive_node {N : ℕ} {L : ℝ} (hN : 0 < N) (hL : 0 < L) (j e : ℕ) :
    hatPrimitive N L j (node N L e) = nodePrimitive N L j e := by
  induction e with
  | zero =>
    simp only [hatPrimitive, node_zero, intervalIntegral.integral_same, nodePrimitive,
      Nat.not_lt_zero, if_false, nonpos_iff_eq_zero]
    rw [if_neg (by omega)]
    ring
  | succ e ih =>
    have hw := (width_pos hN hL).ne'
    have step := intervalIntegral.integral_add_adjacent_intervals (μ := volume)
      ((continuous_hat N L j).intervalIntegrable 0 (node N L e))
      ((continuous_hat N L j).intervalIntegrable (node N L e) (node N L (e + 1)))
    have elem := integral_hat_element hN hL j e ⟨node_le_succ hN hL e, le_rfl⟩
    have gap : node N L (e + 1) - node N L e = width N L := by rw [node_succ]; ring
    have half : width N L ^ 2 / (2 * width N L) = width N L / 2 := by field_simp
    rw [hatPrimitive, ← step, ← hatPrimitive, ih, elem, gap, half]
    unfold nodePrimitive kronecker
    split_ifs <;> first | omega | ring

/-- On element `e`, `Φ_j = Φ_j (x_e) + [j = e] t + ([j = e + 1] - [j = e]) t² / (2 Δ)`,
`t = x - x_e`. -/
theorem hatPrimitive_element {N : ℕ} {L : ℝ} (hN : 0 < N) (hL : 0 < L) (j e : ℕ) {x : ℝ}
    (hx : x ∈ Icc (node N L e) (node N L (e + 1))) :
    hatPrimitive N L j x = nodePrimitive N L j e + kronecker j e * (x - node N L e) +
      (kronecker j (e + 1) - kronecker j e) * ((x - node N L e) ^ 2 / (2 * width N L)) := by
  have step := intervalIntegral.integral_add_adjacent_intervals (μ := volume)
    ((continuous_hat N L j).intervalIntegrable 0 (node N L e))
    ((continuous_hat N L j).intervalIntegrable (node N L e) x)
  rw [hatPrimitive, ← step, ← hatPrimitive, hatPrimitive_node hN hL,
    integral_hat_element hN hL j e hx]
  ring

/-- `[k = e + 1] - [k = e]`: `Δ` times the slope of `φ_k` on element `e`. -/
private def hatSlope (k e : ℕ) : ℝ := kronecker k (e + 1) - kronecker k e

/-- On element `e` the cubic terms cancel: `φ_i Φ_j - φ_j Φ_i` is
`(κ_i P_j - κ_j P_i) + (σ_i P_j - σ_j P_i) t / Δ + (σ_i κ_j - κ_i σ_j) t² / (2 Δ)`,
`κ_k = [k = e]`, `σ_k = [k = e + 1] - [k = e]`, `P_k = Φ_k (x_e)`, `t = x - x_e`. -/
private theorem cross_element {N : ℕ} {L : ℝ} (hN : 0 < N) (hL : 0 < L) (i j e : ℕ) {x : ℝ}
    (hx : x ∈ Icc (node N L e) (node N L (e + 1))) :
    hat N L i x * hatPrimitive N L j x - hat N L j x * hatPrimitive N L i x =
      (kronecker i e * nodePrimitive N L j e - kronecker j e * nodePrimitive N L i e) +
        (hatSlope i e * nodePrimitive N L j e - hatSlope j e * nodePrimitive N L i e) *
          ((x - node N L e) / width N L) +
        (hatSlope i e * kronecker j e - kronecker i e * hatSlope j e) *
          ((x - node N L e) ^ 2 / (2 * width N L)) := by
  have hw := (width_pos hN hL).ne'
  rw [hat_element hN hL i e hx, hat_element hN hL j e hx, hatPrimitive_element hN hL i e hx,
    hatPrimitive_element hN hL j e hx]
  unfold hatSlope
  field_simp
  ring

private theorem moment_integrable {γ : ℝ → ℝ} {N : ℕ} {L : ℝ} (hN : 0 < N) (hL : 0 < L)
    (hγ : IntervalIntegrable γ volume 0 L) (m : ℕ) {k : ℕ} (hk : k ≤ N) :
    IntervalIntegrable (fun y => y ^ m * γ y) volume 0 (node N L k) :=
  (hγ.mono_set (uIcc_subset_uIcc left_mem_uIcc
    (by rw [uIcc_of_le hL.le]; exact node_mem hN hL.le hk))).continuousOn_mul
    (continuous_pow m).continuousOn

private theorem increment_eq {γ : ℝ → ℝ} {N : ℕ} {L : ℝ} (hN : 0 < N) (hL : 0 < L)
    (hγ : IntervalIntegrable γ volume 0 L) (m : ℕ) {e : ℕ} (he : e < N) :
    increment γ N L m e = ∫ y in node N L e..node N L (e + 1), y ^ m * γ y :=
  intervalIntegral.integral_interval_sub_left (moment_integrable hN hL hγ m (by omega))
    (moment_integrable hN hL hγ m he.le)

/-- `∫_e γ (c₀ + c₁ t / Δ + c₂ t² / (2 Δ))`, `t = x - x_e`, in increments. -/
private theorem integral_shifted {γ : ℝ → ℝ} {N : ℕ} {L : ℝ} (hN : 0 < N) (hL : 0 < L)
    (hγ : IntervalIntegrable γ volume 0 L) {e : ℕ} (he : e < N) (c₀ c₁ c₂ : ℝ) :
    ∫ x in node N L e..node N L (e + 1), γ x * (c₀ + c₁ * ((x - node N L e) / width N L) +
        c₂ * ((x - node N L e) ^ 2 / (2 * width N L))) =
      c₀ * increment γ N L 0 e +
        c₁ / width N L * (increment γ N L 1 e - node N L e * increment γ N L 0 e) +
        c₂ / (2 * width N L) * (increment γ N L 2 e - 2 * node N L e * increment γ N L 1 e +
          node N L e ^ 2 * increment γ N L 0 e) := by
  have hw := (width_pos hN hL).ne'
  have hI : ∀ m, IntervalIntegrable (fun y => y ^ m * γ y) volume (node N L e)
      (node N L (e + 1)) := fun m =>
    (moment_integrable hN hL hγ m he.le).symm.trans (moment_integrable hN hL hγ m (by omega))
  set a := node N L e
  set Δ := width N L
  have expand : (fun x => γ x * (c₀ + c₁ * ((x - a) / Δ) + c₂ * ((x - a) ^ 2 / (2 * Δ)))) =
      fun x => (c₀ - c₁ * a / Δ + c₂ * a ^ 2 / (2 * Δ)) * (x ^ 0 * γ x) +
        (c₁ / Δ - c₂ * a / Δ) * (x ^ 1 * γ x) + c₂ / (2 * Δ) * (x ^ 2 * γ x) := by
    funext x
    field_simp
    ring
  rw [expand, intervalIntegral.integral_add (((hI 0).const_mul _).add ((hI 1).const_mul _))
      ((hI 2).const_mul _), intervalIntegral.integral_add ((hI 0).const_mul _) ((hI 1).const_mul _),
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
    intervalIntegral.integral_const_mul, ← increment_eq hN hL hγ 0 he,
    ← increment_eq hN hL hγ 1 he, ← increment_eq hN hL hγ 2 he]
  field_simp
  ring

/-- `∫` of `γ (φ_i Φ_j - φ_j Φ_i)` over element `e`, in increments. -/
private def crossElement (γ : ℝ → ℝ) (N : ℕ) (L : ℝ) (i j e : ℕ) : ℝ :=
  (kronecker i e * nodePrimitive N L j e - kronecker j e * nodePrimitive N L i e) *
      increment γ N L 0 e +
    (hatSlope i e * nodePrimitive N L j e - hatSlope j e * nodePrimitive N L i e) / width N L *
      (increment γ N L 1 e - node N L e * increment γ N L 0 e) +
    (hatSlope i e * kronecker j e - kronecker i e * hatSlope j e) / (2 * width N L) *
      (increment γ N L 2 e - 2 * node N L e * increment γ N L 1 e +
        node N L e ^ 2 * increment γ N L 0 e)

private theorem integral_cross_element {γ : ℝ → ℝ} {N : ℕ} {L : ℝ} (hN : 0 < N) (hL : 0 < L)
    (hγ : IntervalIntegrable γ volume 0 L) (i j : ℕ) {e : ℕ} (he : e < N) :
    ∫ x in node N L e..node N L (e + 1),
        γ x * (hat N L i x * hatPrimitive N L j x - hat N L j x * hatPrimitive N L i x) =
      crossElement γ N L i j e := by
  have same : EqOn
      (fun x => γ x * (hat N L i x * hatPrimitive N L j x - hat N L j x * hatPrimitive N L i x))
      (fun x => γ x * ((kronecker i e * nodePrimitive N L j e -
          kronecker j e * nodePrimitive N L i e) +
        (hatSlope i e * nodePrimitive N L j e - hatSlope j e * nodePrimitive N L i e) *
          ((x - node N L e) / width N L) +
        (hatSlope i e * kronecker j e - kronecker i e * hatSlope j e) *
          ((x - node N L e) ^ 2 / (2 * width N L))))
      (uIcc (node N L e) (node N L (e + 1))) := by
    intro x hx
    rw [uIcc_of_le (node_le_succ hN hL e)] at hx
    simp only [cross_element hN hL i j e hx]
  rw [intervalIntegral.integral_congr same, integral_shifted hN hL hγ he, crossElement]

private theorem skew_elements {γ : ℝ → ℝ} {N : ℕ} {L : ℝ} (hN : 0 < N) (hL : 0 < L)
    (hγ : IntervalIntegrable γ volume 0 L) (i j : ℕ) :
    shearEntry γ N L i j - shearEntry γ N L j i = ∑ e ∈ range N, crossElement γ N L i j e := by
  have hc : ∀ p q : ℕ, Continuous fun x => hat N L p x * hatPrimitive N L q x := fun p q =>
    (continuous_hat N L p).mul (continuous_hatPrimitive N L q)
  have hI : ∀ p q : ℕ, IntervalIntegrable (fun x => γ x * hat N L p x * hatPrimitive N L q x)
      volume 0 L := fun p q => by
    simpa only [mul_assoc] using hγ.mul_continuousOn (hc p q).continuousOn
  have hdiff : IntervalIntegrable (fun x => γ x *
      (hat N L i x * hatPrimitive N L j x - hat N L j x * hatPrimitive N L i x)) volume 0 L :=
    hγ.mul_continuousOn ((hc i j).sub (hc j i)).continuousOn
  have same : (fun x => γ x * hat N L i x * hatPrimitive N L j x -
      γ x * hat N L j x * hatPrimitive N L i x) = fun x => γ x *
        (hat N L i x * hatPrimitive N L j x - hat N L j x * hatPrimitive N L i x) := by
    funext x; ring
  unfold shearEntry
  rw [← intervalIntegral.integral_sub (hI i j) (hI j i), same, ← integral_elements hN hL hdiff]
  exact Finset.sum_congr rfl fun e he => integral_cross_element hN hL hγ i j (mem_range.mp he)

/-- **Shear entries in moments.** For `j ≤ k < N` the integrand of `H (k + 1) j - H j (k + 1)`
lives on elements `k` and `k + 1`:
`P_j (k) / Δ ∫_k γ t + [j = k] / (2 Δ) ∫_k γ t² + [k + 1 < N] P_j (k + 1) ∫_{k+1} γ φ_{k+1}`,
`t = x - x_k`, each integral written in increments. -/
theorem shear_skew {γ : ℝ → ℝ} {N : ℕ} {L : ℝ} (hN : 0 < N) (hL : 0 < L)
    (hγ : IntervalIntegrable γ volume 0 L) {j k : ℕ} (hjk : j ≤ k) (hk : k < N) :
    shearEntry γ N L (k + 1) j - shearEntry γ N L j (k + 1) =
      nodePrimitive N L j k / width N L *
          (increment γ N L 1 k - node N L k * increment γ N L 0 k) +
        (if j = k then (increment γ N L 2 k - 2 * node N L k * increment γ N L 1 k +
          node N L k ^ 2 * increment γ N L 0 k) / (2 * width N L) else 0) +
        (if k + 1 < N then nodePrimitive N L j (k + 1) * ((k + 2) * increment γ N L 0 (k + 1) -
          increment γ N L 1 (k + 1) / width N L) else 0) := by
  have hw := (width_pos hN hL).ne'
  rw [skew_elements hN hL hγ]
  have zero : ∀ e, e ≠ k → e ≠ k + 1 → crossElement γ N L (k + 1) j e = 0 := by
    intro e h1 h2
    have hi : kronecker (k + 1) e = 0 := if_neg (by omega)
    have hs : hatSlope (k + 1) e = 0 := by
      unfold hatSlope kronecker; rw [if_neg (by omega), if_neg (by omega), sub_self]
    rcases lt_or_gt_of_ne h1 with hlt | hgt
    · have hP : nodePrimitive N L (k + 1) e = 0 := by
        simp [nodePrimitive, show ¬ k + 1 < e by omega, show ¬ k + 1 ≤ e by omega]
      simp [crossElement, hi, hs, hP]
    · have hj : kronecker j e = 0 := if_neg (by omega)
      have hsj : hatSlope j e = 0 := by
        unfold hatSlope kronecker; rw [if_neg (by omega), if_neg (by omega), sub_self]
      simp [crossElement, hi, hs, hj, hsj]
  have atk : crossElement γ N L (k + 1) j k =
      nodePrimitive N L j k / width N L *
          (increment γ N L 1 k - node N L k * increment γ N L 0 k) +
        (if j = k then (increment γ N L 2 k - 2 * node N L k * increment γ N L 1 k +
          node N L k ^ 2 * increment γ N L 0 k) / (2 * width N L) else 0) := by
    have h1 : kronecker (k + 1) k = 0 := if_neg (by omega)
    have h2 : hatSlope (k + 1) k = 1 := by simp [hatSlope, kronecker]
    have h3 : kronecker j (k + 1) = 0 := if_neg (by omega)
    have h4 : nodePrimitive N L (k + 1) k = 0 := by simp [nodePrimitive]
    unfold crossElement
    rw [h1, h2, h4]
    unfold hatSlope
    rw [h3]
    unfold kronecker
    split_ifs <;> ring
  have atk1 : crossElement γ N L (k + 1) j (k + 1) =
      nodePrimitive N L j (k + 1) * ((k + 2) * increment γ N L 0 (k + 1) -
        increment γ N L 1 (k + 1) / width N L) := by
    have h1 : kronecker (k + 1) (k + 1) = 1 := if_pos rfl
    have h2 : hatSlope (k + 1) (k + 1) = -1 := by simp [hatSlope, kronecker]
    have h3 : kronecker j (k + 1) = 0 := if_neg (by omega)
    have h4 : hatSlope j (k + 1) = 0 := by
      unfold hatSlope kronecker; rw [if_neg (by omega), if_neg (by omega), sub_self]
    unfold crossElement
    rw [h1, h2, h3, h4]
    simp only [node, Nat.cast_add, Nat.cast_one]
    field_simp
    ring
  by_cases hk1 : k + 1 < N
  · rw [Finset.sum_eq_add k (k + 1) (by omega) (fun e _ h => zero e h.1 h.2)
      (fun h => absurd (mem_range.mpr hk) h) (fun h => absurd (mem_range.mpr hk1) h), atk, atk1,
      if_pos hk1]
  · rw [Finset.sum_eq_single k (fun e he h => zero e h (by have := mem_range.mp he; omega))
      (fun h => absurd (mem_range.mpr hk) h), atk, if_neg hk1, add_zero]

/-- `s = [0 < k]` of `shape.rs`: `0` on the surface element, `1` below it. -/
def interior (k : ℕ) : ℝ := if k = 0 then 0 else 1

/-- Far weight `w_j`: `1` on the surface column, `2` below it. -/
def farWeight (j : ℕ) : ℝ := if j = 0 then 1 else 2

/-- **Band entry.** `(4 / Δ) B (k + 1) k = D₂ / Δ² + (s - 2 k) D₁ / Δ + (k² - s k) D₀ + w j₀`,
increments on element `k`, `s = [0 < k]`, `w = 1 + s`,
`j₀ = (k + 2) D₀ (k + 1) - D₁ (k + 1) / Δ = ∫_{k+1} γ φ_{k+1}` for `k + 1 < N`. -/
theorem antisymmetric_near {γ : ℝ → ℝ} {N : ℕ} {L : ℝ} (hN : 0 < N) (hL : 0 < L)
    (hγ : IntervalIntegrable γ volume 0 L) {k : ℕ} (hk : k < N) :
    4 / width N L * antisymmetric γ N L (k + 1) k =
      increment γ N L 2 k / width N L ^ 2 +
        (interior k - 2 * k) * increment γ N L 1 k / width N L +
        (k ^ 2 - interior k * k) * increment γ N L 0 k +
        (if k + 1 < N then (1 + interior k) * ((k + 2) * increment γ N L 0 (k + 1) -
          increment γ N L 1 (k + 1) / width N L) else 0) := by
  have hw := (width_pos hN hL).ne'
  have hP0 : nodePrimitive N L k k = width N L / 2 * interior k := by
    simp only [nodePrimitive, interior, lt_irrefl, if_false, le_refl, and_true, zero_add]
    split_ifs <;> first | omega | ring
  have hP1 : nodePrimitive N L k (k + 1) = width N L / 2 * (1 + interior k) := by
    simp only [nodePrimitive, interior, Nat.lt_succ_self, if_true, Nat.le_succ, and_true]
    split_ifs <;> first | omega | ring
  rw [antisymmetric, mul_div_assoc', shear_skew hN hL hγ le_rfl hk, if_pos rfl, hP0, hP1]
  simp only [node]
  split_ifs
  · field_simp
    ring
  · field_simp
    ring

/-- **Far entry.** For `j < k`, `(4 / Δ) B (k + 1) j = w_j (j₁ + j₀)`,
`j₁ = D₁ (k) / Δ - k D₀ (k) = ∫_k γ φ_{k+1}`, `j₀` as in `antisymmetric_near`. -/
theorem antisymmetric_far {γ : ℝ → ℝ} {N : ℕ} {L : ℝ} (hN : 0 < N) (hL : 0 < L)
    (hγ : IntervalIntegrable γ volume 0 L) {j k : ℕ} (hjk : j < k) (hk : k < N) :
    4 / width N L * antisymmetric γ N L (k + 1) j =
      farWeight j * (increment γ N L 1 k / width N L - k * increment γ N L 0 k +
        (if k + 1 < N then (k + 2) * increment γ N L 0 (k + 1) -
          increment γ N L 1 (k + 1) / width N L else 0)) := by
  have hw := (width_pos hN hL).ne'
  have hP : ∀ e, j < e → nodePrimitive N L j e = width N L / 2 * farWeight j := by
    intro e he
    simp only [nodePrimitive, farWeight, if_pos he]
    split_ifs <;> first | omega | ring
  rw [antisymmetric, mul_div_assoc', shear_skew hN hL hγ hjk.le hk, if_neg hjk.ne,
    hP k hjk, hP (k + 1) (by omega)]
  simp only [node]
  split_ifs
  · field_simp
    ring
  · field_simp
    ring

/-! ### The integer forms of `shape.rs` -/

/-- Integer coefficients on `F_m (x_{base + n})`, `n, m < 3`: `shape.rs` `Form`. -/
structure MomentForm where
  base : ℕ
  coefficients : ℕ → ℕ → ℤ

namespace MomentForm

/-- The zero form at `base`. -/
def zero (base : ℕ) : MomentForm := ⟨base, fun _ _ => 0⟩

/-- Adds `c D_m (e)`: `shape.rs` `difference`. -/
def difference (form : MomentForm) (element moment : ℕ) (c : ℤ) : MomentForm :=
  ⟨form.base, fun n m => form.coefficients n m +
    ((if n = element + 1 - form.base ∧ m = moment then c else 0) -
      if n = element - form.base ∧ m = moment then c else 0)⟩

/-- Adds `w j₀ (i)`, absent on the last node `i = N`: `shape.rs` `left`. -/
def left (N : ℕ) (form : MomentForm) (i : ℕ) (w : ℤ) : MomentForm :=
  if i < N then (form.difference i 0 (w * (i + 1))).difference i 1 (-5 * w) else form

/-- Adds `w j₁ (e)`: `shape.rs` `right`. -/
def right (form : MomentForm) (element : ℕ) (w : ℤ) : MomentForm :=
  (form.difference element 1 (5 * w)).difference element 0 (-w * element)

/-- `20 B_{i, i-1}`, `i ≥ 1`, on `N` elements: `shape.rs` `near`. -/
def near (N i : ℕ) : MomentForm :=
  let element := i - 1
  let e : ℤ := element
  let s : ℤ := if element = 0 then 0 else 1
  MomentForm.left N ((((zero element).difference element 2 25).difference element 1
    (5 * s - 10 * e)).difference element 0 (e * e - s * e)) i (1 + s)

/-- `j₀ (i) + j₁ (i - 1)`, `i ≥ 2`, on `N` elements: `shape.rs` `far`. -/
def far (N i : ℕ) : MomentForm := (MomentForm.left N (zero (i - 1)) i 1).right (i - 1) 1

/-- Value at the moments `F node moment`. -/
def value (form : MomentForm) (F : ℕ → ℕ → ℝ) : ℝ :=
  ∑ n ∈ range 3, ∑ m ∈ range 3, (form.coefficients n m : ℝ) * F (form.base + n) m

/-- Lower end of `c [lo, hi]`: `lo` on a positive coefficient, `hi` otherwise (`shape.rs`
`term`). -/
def lowerTerm (c : ℤ) (lo hi : ℝ) : ℝ := if 0 < c then c * lo else c * hi

/-- Upper end of `c [lo, hi]`. -/
def upperTerm (c : ℤ) (lo hi : ℝ) : ℝ := if 0 < c then c * hi else c * lo

/-- Lower end of the form over the premise intervals (`shape.rs` `evaluate`). -/
def lower (form : MomentForm) (lo hi : ℕ → ℕ → ℝ) : ℝ :=
  ∑ n ∈ range 3, ∑ m ∈ range 3,
    lowerTerm (form.coefficients n m) (lo (form.base + n) m) (hi (form.base + n) m)

/-- Upper end of the form over the premise intervals. -/
def upper (form : MomentForm) (lo hi : ℕ → ℕ → ℝ) : ℝ :=
  ∑ n ∈ range 3, ∑ m ∈ range 3,
    upperTerm (form.coefficients n m) (lo (form.base + n) m) (hi (form.base + n) m)

/-- **Interval of a form.** If every moment with a nonzero coefficient lies in its premise
interval, the form lies in `[lower, upper]`. -/
theorem value_mem (form : MomentForm) (lo hi F : ℕ → ℕ → ℝ)
    (h : ∀ n < 3, ∀ m < 3, form.coefficients n m ≠ 0 →
      lo (form.base + n) m ≤ F (form.base + n) m ∧ F (form.base + n) m ≤ hi (form.base + n) m) :
    form.lower lo hi ≤ form.value F ∧ form.value F ≤ form.upper lo hi := by
  have term : ∀ n ∈ range 3, ∀ m ∈ range 3,
      lowerTerm (form.coefficients n m) (lo (form.base + n) m) (hi (form.base + n) m) ≤
        (form.coefficients n m : ℝ) * F (form.base + n) m ∧
      (form.coefficients n m : ℝ) * F (form.base + n) m ≤
        upperTerm (form.coefficients n m) (lo (form.base + n) m) (hi (form.base + n) m) := by
    intro n hn m hm
    by_cases hc : form.coefficients n m = 0
    · simp [lowerTerm, upperTerm, hc]
    obtain ⟨h1, h2⟩ := h n (mem_range.mp hn) m (mem_range.mp hm) hc
    unfold lowerTerm upperTerm
    by_cases hpos : 0 < form.coefficients n m
    · have c0 : (0 : ℝ) ≤ form.coefficients n m := by exact_mod_cast hpos.le
      rw [if_pos hpos, if_pos hpos]
      exact ⟨mul_le_mul_of_nonneg_left h1 c0, mul_le_mul_of_nonneg_left h2 c0⟩
    · have c0 : (form.coefficients n m : ℝ) ≤ 0 := by exact_mod_cast not_lt.mp hpos
      rw [if_neg hpos, if_neg hpos]
      exact ⟨mul_le_mul_of_nonpos_left h2 c0, mul_le_mul_of_nonpos_left h1 c0⟩
  exact ⟨Finset.sum_le_sum fun n hn => Finset.sum_le_sum fun m hm => (term n hn m hm).1,
    Finset.sum_le_sum fun n hn => Finset.sum_le_sum fun m hm => (term n hn m hm).2⟩

@[simp] theorem base_zero (b : ℕ) : (zero b).base = b := rfl

@[simp] theorem base_difference (form : MomentForm) (element moment : ℕ) (c : ℤ) :
    (form.difference element moment c).base = form.base := rfl

@[simp] theorem base_left (N : ℕ) (form : MomentForm) (i : ℕ) (w : ℤ) :
    (MomentForm.left N form i w).base = form.base := by
  unfold MomentForm.left; split_ifs <;> rfl

private theorem value_zero (b : ℕ) (F : ℕ → ℕ → ℝ) : (zero b).value F = 0 := by
  simp [value, zero]

private theorem value_difference (form : MomentForm) (F : ℕ → ℕ → ℝ) {element moment : ℕ}
    (c : ℤ) (h0 : form.base ≤ element) (h1 : element + 1 < form.base + 3) (hm : moment < 3) :
    (form.difference element moment c).value F =
      form.value F + c * (F (element + 1) moment - F element moment) := by
  obtain ⟨d, rfl⟩ : ∃ d, element = form.base + d := ⟨element - form.base, by omega⟩
  have hd : d ≤ 1 := by omega
  have e1 : form.base + d + 1 - form.base = d + 1 := by omega
  have e0 : form.base + d - form.base = d := by omega
  simp only [value, difference, e1, e0]
  interval_cases d <;> interval_cases moment <;> simp [Finset.sum_range_succ] <;> ring

/-- The band form: `25 D₂ + (5 s - 10 k) D₁ + (k² - s k) D₀ + w j₀`, `j₀` absent on the last
node. -/
theorem value_near (N k : ℕ) (F : ℕ → ℕ → ℝ) :
    (near N (k + 1)).value F =
      25 * (F (k + 1) 2 - F k 2) + (5 * interior k - 10 * k) * (F (k + 1) 1 - F k 1) +
        (k * k - interior k * k) * (F (k + 1) 0 - F k 0) +
        (if k + 1 < N then (1 + interior k) * (k + 1 + 1) * (F (k + 2) 0 - F (k + 1) 0) +
          -5 * (1 + interior k) * (F (k + 2) 1 - F (k + 1) 1) else 0) := by
  simp only [near, Nat.add_sub_cancel, MomentForm.left]
  by_cases hk : k + 1 < N
  · simp only [hk, ↓reduceIte]
    rw [value_difference _ _ _ (by simp) (by simp) (by norm_num),
      value_difference _ _ _ (by simp) (by simp) (by norm_num),
      value_difference _ _ _ (by simp) (by simp) (by norm_num),
      value_difference _ _ _ (by simp) (by simp) (by norm_num),
      value_difference _ _ _ (by simp) (by simp) (by norm_num), value_zero]
    unfold interior
    split_ifs <;> push_cast <;> ring
  · simp only [hk, ↓reduceIte]
    rw [value_difference _ _ _ (by simp) (by simp) (by norm_num),
      value_difference _ _ _ (by simp) (by simp) (by norm_num),
      value_difference _ _ _ (by simp) (by simp) (by norm_num), value_zero]
    unfold interior
    split_ifs <;> push_cast <;> ring

/-- The far form: `j₁ (k) + j₀ (k + 1) = 5 D₁ (k) - k D₀ (k) + (k + 2) D₀ (k + 1) - 5 D₁ (k + 1)`,
`j₀` absent on the last node. -/
theorem value_far (N k : ℕ) (F : ℕ → ℕ → ℝ) :
    (far N (k + 1)).value F =
      (if k + 1 < N then (k + 1 + 1) * (F (k + 2) 0 - F (k + 1) 0) +
          -5 * (F (k + 2) 1 - F (k + 1) 1) else 0) +
        5 * (F (k + 1) 1 - F k 1) + -k * (F (k + 1) 0 - F k 0) := by
  simp only [far, right, Nat.add_sub_cancel, MomentForm.left]
  split_ifs with hk
  · rw [value_difference _ _ _ (by simp) (by simp) (by norm_num),
      value_difference _ _ _ (by simp) (by simp) (by norm_num),
      value_difference _ _ _ (by simp) (by simp) (by norm_num),
      value_difference _ _ _ (by simp) (by simp) (by norm_num), value_zero]
    push_cast
    ring
  · rw [value_difference _ _ _ (by simp) (by simp) (by norm_num),
      value_difference _ _ _ (by simp) (by simp) (by norm_num), value_zero]
    push_cast
    ring

/-- The band form reads nodes `≤ N` only: its last column is the absent `j₀` at `i = N`. -/
theorem near_support {N i : ℕ} (hi : i ≤ N) (h1 : 0 < i) {n m : ℕ} (hn : n < 3)
    (hc : (near N i).coefficients n m ≠ 0) : (near N i).base + n ≤ N := by
  obtain ⟨k, rfl⟩ : ∃ k, i = k + 1 := ⟨i - 1, by omega⟩
  have hb : (near N (k + 1)).base = k := by simp [near]
  rw [hb]
  by_contra hcon
  have h2 : n = 2 := by omega
  have hkN : ¬ k + 1 < N := by omega
  subst h2
  apply hc
  simp [near, MomentForm.left, hkN, difference, zero]

/-- The far form reads nodes `≤ N` only. -/
theorem far_support {N i : ℕ} (hi : i ≤ N) (h1 : 0 < i) {n m : ℕ} (hn : n < 3)
    (hc : (far N i).coefficients n m ≠ 0) : (far N i).base + n ≤ N := by
  obtain ⟨k, rfl⟩ : ∃ k, i = k + 1 := ⟨i - 1, by omega⟩
  have hb : (far N (k + 1)).base = k := by simp [far, right]
  rw [hb]
  by_contra hcon
  have h2 : n = 2 := by omega
  have hkN : ¬ k + 1 < N := by omega
  subst h2
  apply hc
  simp [far, right, MomentForm.left, hkN, difference, zero]

end MomentForm

/-! ### The forms at `Δ = 1/5` -/

/-- The moments in the word layout `moments[k][m]` of `shape.rs`: `F_m (x_k)`. -/
def nodalMoments (γ : ℝ → ℝ) (N : ℕ) (L : ℝ) (k m : ℕ) : ℝ := moment γ m (node N L k)

/-- The kernel mesh: `80` elements on `[0, 16]`. -/
theorem width_kernel : width 80 16 = 1 / 5 := by norm_num [width]

private theorem kernel_mesh {N : ℕ} {L : ℝ} (hw : width N L = 1 / 5) : 0 < N ∧ 0 < L := by
  have hN : 0 < N := by
    rcases Nat.eq_zero_or_pos N with h | h
    · norm_num [width, h] at hw
    · exact h
  have hL : L = N / 5 := by
    have hN' : (N : ℝ) ≠ 0 := by positivity
    unfold width at hw
    field_simp at hw
    linarith
  exact ⟨hN, by rw [hL]; positivity⟩

/-- **Band form.** At `Δ = 1/5`, `near (k + 1)` is `20 B (k + 1) k`. -/
theorem value_near_eq {γ : ℝ → ℝ} {N : ℕ} {L : ℝ} (hw : width N L = 1 / 5)
    (hγ : IntervalIntegrable γ volume 0 L) {k : ℕ} (hk : k < N) :
    (MomentForm.near N (k + 1)).value (nodalMoments γ N L) =
      20 * antisymmetric γ N L (k + 1) k := by
  obtain ⟨hN, hL⟩ := kernel_mesh hw
  have h := antisymmetric_near hN hL hγ hk
  rw [hw] at h
  rw [show (20 : ℝ) = 4 / (1 / 5) by norm_num, h, MomentForm.value_near]
  simp only [increment, nodalMoments, show k + 1 + 1 = k + 2 from rfl]
  split_ifs <;> ring

/-- **Far form.** At `Δ = 1/5`, `20 B (k + 1) j = w_j far (k + 1)` for `j < k`. -/
theorem value_far_eq {γ : ℝ → ℝ} {N : ℕ} {L : ℝ} (hw : width N L = 1 / 5)
    (hγ : IntervalIntegrable γ volume 0 L) {j k : ℕ} (hjk : j < k) (hk : k < N) :
    20 * antisymmetric γ N L (k + 1) j =
      farWeight j * (MomentForm.far N (k + 1)).value (nodalMoments γ N L) := by
  obtain ⟨hN, hL⟩ := kernel_mesh hw
  have h := antisymmetric_far hN hL hγ hjk hk
  rw [hw] at h
  rw [show (20 : ℝ) = 4 / (1 / 5) by norm_num, h, MomentForm.value_far]
  simp only [increment, nodalMoments, show k + 1 + 1 = k + 2 from rfl]
  split_ifs <;> ring

/-! ### The enclosure rows -/

/-- Diagonal of `30 M` in `assembly.rs`: `2` at the ends, `4` inside. -/
def massRow (N i : ℕ) : ℝ := if i = 0 ∨ i = N then 2 else 4

/-- Diagonal of `30 K` in `assembly.rs`: `150` at the ends, `300` inside. -/
def stiffnessRow (N i : ℕ) : ℝ := if i = 0 ∨ i = N then 150 else 300

/-- The premise `shape.rs` leaves to the caller: the words `lo k m ≤ hi k m` enclose
`F_m (x_k) = ∫_0^{x_k} y^m γ`, for nodes `k ≤ N` and `m < 3`. -/
def MomentPremise (γ : ℝ → ℝ) (N : ℕ) (L : ℝ) (lo hi : ℕ → ℕ → ℝ) : Prop :=
  ∀ k ≤ N, ∀ m < 3, lo k m ≤ moment γ m (node N L k) ∧ moment γ m (node N L k) ≤ hi k m

/-- The rows of `assembly.rs` on real words: `t` the cell end `t1`, `a` the amplitude `a1`, `d`
the derivative budget, `lo, hi` the moment words; `cert` carries the box. Row `i ≤ N`: the
floor; for `0 < i` the band entry `(i, i - 1)`; for `j + 2 ≤ i` the far entries, real part
`0` and imaginary part `a w_j far i`. -/
structure EnclosureRows (N : ℕ) (cert : Certificate) (lo hi : ℕ → ℕ → ℝ) (lam a d t : ℝ) :
    Prop where
  floor : ∀ i ≤ N, 30 * (t * cert.floor i) ≤ t * lam * massRow N i + d * stiffnessRow N i
  band : ∀ i ≤ N, 0 < i → 30 * (t * cert.reLo i (i - 1)) ≤ t * lam * 1 + d * (-150) ∧
    t * lam * 1 + d * (-150) ≤ 30 * (t * cert.reHi i (i - 1))
  zero : ∀ i ≤ N, ∀ j, j + 2 ≤ i → cert.reLo i j ≤ 0 ∧ 0 ≤ cert.reHi i j
  near : ∀ i ≤ N, 0 < i → 20 * cert.imLo i (i - 1) ≤ a * (MomentForm.near N i).lower lo hi ∧
    a * (MomentForm.near N i).upper lo hi ≤ 20 * cert.imHi i (i - 1)
  far : ∀ i ≤ N, ∀ j, j + 2 ≤ i →
    20 * cert.imLo i j ≤ a * (MomentForm.far N i).lower lo hi * farWeight j ∧
      a * (MomentForm.far N i).upper lo hi * farWeight j ≤ 20 * cert.imHi i j

private theorem pencil_apply (γ : ℝ → ℝ) (N : ℕ) (L lam a b : ℝ) (i j : Fin (N + 1)) :
    ((lam : ℂ) • massMatrix N L - ((a : ℂ) • shearMatrix γ N L - (b : ℂ) • stiffnessMatrix N L))
        i j =
      ⟨lam * massEntry N L i j + b * stiffnessEntry N L i j, a * antisymmetric γ N L i j⟩ := by
  apply Complex.ext
  · simp [massMatrix, stiffnessMatrix, shearMatrix, ofEntries]
  · simp [massMatrix, stiffnessMatrix, shearMatrix, ofEntries, antisymmetric]

private theorem mass_diagonal {N : ℕ} {L : ℝ} (hw : width N L = 1 / 5) (hN : 0 < N) {i : ℕ}
    (hi : i ≤ N) : 30 * massEntry N L i i = massRow N i := by
  unfold massEntry tridiagonal massRow
  rw [if_pos rfl, hw]
  split_ifs <;> first | omega | norm_num

private theorem stiffness_diagonal {N : ℕ} {L : ℝ} (hw : width N L = 1 / 5) (hN : 0 < N) {i : ℕ}
    (hi : i ≤ N) : 30 * stiffnessEntry N L i i = stiffnessRow N i := by
  unfold stiffnessEntry tridiagonal stiffnessRow
  rw [if_pos rfl, hw]
  split_ifs <;> first | omega | norm_num

private theorem tridiagonal_band (N : ℕ) (p q : ℝ) (k : ℕ) : tridiagonal N p q (k + 1) k = q := by
  simp [tridiagonal]

private theorem tridiagonal_far (N : ℕ) (p q : ℝ) {i j : ℕ} (h : j + 2 ≤ i) :
    tridiagonal N p q i j = 0 := by
  unfold tridiagonal
  rw [if_neg (by omega), if_neg (by omega)]

private theorem lower_entry {γ : ℝ → ℝ} {N : ℕ} {L lam a b d t : ℝ} {cert : Certificate}
    {lo hi : ℕ → ℕ → ℝ} (hw : width N L = 1 / 5) (hγ : IntervalIntegrable γ volume 0 L)
    (hmoment : MomentPremise γ N L lo hi) (rows : EnclosureRows N cert lo hi lam a d t)
    (ht : 0 < t) (ha : 0 ≤ a) (hd : d = b * t) {i j : ℕ} (hji : j < i) (hiN : i ≤ N) :
    cert.reLo i j ≤ lam * massEntry N L i j + b * stiffnessEntry N L i j ∧
      lam * massEntry N L i j + b * stiffnessEntry N L i j ≤ cert.reHi i j ∧
      cert.imLo i j ≤ a * antisymmetric γ N L i j ∧
      a * antisymmetric γ N L i j ≤ cert.imHi i j := by
  obtain ⟨k, rfl⟩ : ∃ k, i = k + 1 := ⟨i - 1, by omega⟩
  have hk : k < N := by omega
  have premise : ∀ form : MomentForm,
      (∀ n < 3, ∀ m, form.coefficients n m ≠ 0 → form.base + n ≤ N) →
      form.lower lo hi ≤ form.value (nodalMoments γ N L) ∧
        form.value (nodalMoments γ N L) ≤ form.upper lo hi := fun form hsupp =>
    form.value_mem lo hi _ fun n hn m hm hc => hmoment _ (hsupp n hn m hc) m hm
  have h30 : (0 : ℝ) < 30 * t := by positivity
  rcases (show j = k ∨ j + 2 ≤ k + 1 by omega) with hjk | hfar
  · subst hjk
    have band := rows.band (j + 1) hiN (by omega)
    have near := rows.near (j + 1) hiN (by omega)
    simp only [Nat.add_sub_cancel] at band near
    have hM : 30 * massEntry N L (j + 1) j = 1 := by
      rw [massEntry, tridiagonal_band, hw]; norm_num
    have hK : 30 * stiffnessEntry N L (j + 1) j = -150 := by
      rw [stiffnessEntry, tridiagonal_band, hw]; norm_num
    have hreal : 30 * t * (lam * massEntry N L (j + 1) j + b * stiffnessEntry N L (j + 1) j) =
        t * lam * 1 + d * (-150) := by
      rw [hd, ← hM, ← hK]; ring
    obtain ⟨vlo, vhi⟩ := premise (MomentForm.near N (j + 1))
      fun n hn m hc => MomentForm.near_support hiN (by omega) hn hc
    rw [value_near_eq hw hγ hk] at vlo vhi
    have l1 := mul_le_mul_of_nonneg_left vlo ha
    have u1 := mul_le_mul_of_nonneg_left vhi ha
    refine ⟨le_of_mul_le_mul_left ?_ h30, le_of_mul_le_mul_left ?_ h30, ?_, ?_⟩
    · rw [hreal]; linarith [band.1]
    · rw [hreal]; linarith [band.2]
    · nlinarith [near.1]
    · nlinarith [near.2]
  · have hjk : j < k := by omega
    have zero := rows.zero (k + 1) hiN j hfar
    have far := rows.far (k + 1) hiN j hfar
    have hM : massEntry N L (k + 1) j = 0 := tridiagonal_far N _ _ hfar
    have hK : stiffnessEntry N L (k + 1) j = 0 := tridiagonal_far N _ _ hfar
    have hval := value_far_eq hw hγ hjk hk
    obtain ⟨vlo, vhi⟩ := premise (MomentForm.far N (k + 1))
      fun n hn m hc => MomentForm.far_support hiN (by omega) hn hc
    have w0 : 0 ≤ farWeight j := by unfold farWeight; split_ifs <;> norm_num
    have l1 := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left vlo ha) w0
    have u1 := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left vhi ha) w0
    have e : a * (MomentForm.far N (k + 1)).value (nodalMoments γ N L) * farWeight j =
        20 * (a * antisymmetric γ N L (k + 1) j) := by
      linear_combination (-a) * hval
    rw [e] at l1 u1
    rw [hM, hK, mul_zero, mul_zero, add_zero]
    exact ⟨zero.1, zero.2, by linarith [far.1], by linarith [far.2]⟩

/-- **Enclosure from the rows.** If the moment words enclose the nodal moments of `γ` and the
rows of `assembly.rs` hold on the words with `0 < t`, `0 ≤ a`, `b = d / t`, then the box of
`cert` holds `λ M - (a G - b K) = λ M + b K + i a B` on the mesh of width `1/5`: the hypothesis
`hbox` of `scalar_relaxation_of_certificate`. -/
theorem encloses_of_rows {γ : ℝ → ℝ} {N : ℕ} {L lam a b d t : ℝ} {cert : Certificate}
    {lo hi : ℕ → ℕ → ℝ} (hw : width N L = 1 / 5) (hγ : IntervalIntegrable γ volume 0 L)
    (hmoment : MomentPremise γ N L lo hi) (rows : EnclosureRows N cert lo hi lam a d t)
    (ht : 0 < t) (ha : 0 ≤ a) (hb : b = d / t) :
    cert.Encloses ((lam : ℂ) • massMatrix N L -
      ((a : ℂ) • shearMatrix γ N L - (b : ℂ) • stiffnessMatrix N L)) := by
  obtain ⟨hN, hL⟩ := kernel_mesh hw
  have hd : d = b * t := by rw [hb]; field_simp
  refine ⟨fun i => ?_, fun i j hji => ?_⟩
  · have hiN : (i : ℕ) ≤ N := Nat.lt_succ_iff.mp i.isLt
    rw [pencil_apply]
    show cert.floor i ≤ lam * massEntry N L i i + b * stiffnessEntry N L i i
    have hrow := rows.floor i hiN
    rw [← mass_diagonal hw hN hiN, ← stiffness_diagonal hw hN hiN, hd] at hrow
    refine le_of_mul_le_mul_left ?_ (by positivity : (0 : ℝ) < 30 * t)
    linarith
  · rw [pencil_apply]
    exact lower_entry hw hγ hmoment rows ht ha hd (show (j : ℕ) < i from hji)
      (Nat.lt_succ_iff.mp i.isLt)

/-- The pencil bound of `DriftSharp` from the moment premise, the rows and an accepted
definiteness row. -/
theorem pencilBound_of_rows {γ : ℝ → ℝ} {N : ℕ} {L lam a b d t : ℝ} {cert : Certificate}
    {lo hi : ℕ → ℕ → ℝ} (hw : width N L = 1 / 5) (hγ : IntervalIntegrable γ volume 0 L)
    (hmoment : MomentPremise γ N L lo hi) (rows : EnclosureRows N cert lo hi lam a d t)
    (ht : 0 < t) (ha : 0 ≤ a) (hb : b = d / t) (hcheck : cert.Checks (N + 1)) :
    PencilBound γ N L a b lam :=
  pencilBound_of_certificate cert (encloses_of_rows hw hγ hmoment rows ht ha hb) hcheck

/-- **Scalar relaxation from moment words and kernel rows.** The moment premise, the rows of
`assembly.rs`, an accepted definiteness row and the tail row give
`|a β (f)| ≤ b ‖f'‖² + k ‖f‖²` on every two-phase `H¹` profile on `[0, L]`, `Δ = 1/5`. -/
theorem scalar_relaxation_of_rows {γ : ℝ → ℝ} {N : ℕ} {L lam a b d t k astar c2 C : ℝ}
    {cert : Certificate} {lo hi : ℕ → ℕ → ℝ} (hw : width N L = 1 / 5)
    (hγ : ContinuousOn γ (Icc 0 L)) (hC : ∫ x in (0 : ℝ)..L, x * γ x ^ 2 ≤ C)
    (hstar : 0 < astar) (hnorm : a ^ 2 * C ≤ 4 * astar ^ 2) (hc2 : 1 / 150 ≤ c2)
    (hmoment : MomentPremise γ N L lo hi) (rows : EnclosureRows N cert lo hi lam a d t)
    (ht : 0 < t) (ha : 0 ≤ a) (hb : b = d / t) (hcheck : cert.Checks (N + 1))
    (tail : TailRow lam k astar b c2) (f : LayerProfile L) :
    |a * shearPair γ L f.value f.value| ≤ b * phaseNorm L f.slope + k * phaseNorm L f.value := by
  obtain ⟨hN, hL⟩ := kernel_mesh hw
  exact scalar_relaxation_of_certificate hN hL hγ hC hstar hnorm
    (by rw [hw]; norm_num; exact hc2) cert
    (encloses_of_rows hw (hγ.intervalIntegrable_of_Icc hL.le) hmoment rows ht ha hb) hcheck tail f

end

end Navier.Semantics.DriftAssembly

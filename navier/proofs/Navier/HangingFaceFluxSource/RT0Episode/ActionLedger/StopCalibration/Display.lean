import Navier.HangingFaceFluxSource.RT0Episode.ActionLedger.CornerDominance

/-! # Metrics displayed by landed cells

A landed cell contributes `q(v)/m(x)` to the action: `q` is `side⁴` times the spatial mean square
`meanSq` of the RT₀ field reconstructed from the face traces of `v`, and `m` is affine with gradient
`-side` times the net outflow of the trace columns. The net outflow is a linear functional of the
traces with `net² ≤ 24 meanSq`. Hence the kernel inequality `side² (∇m·v)² ≤ 24 q(v)`: the gradient
of the mass lies in the range of the cell form. Conversely every form `S` and affine mass `m` with
`ε (∇m·v)² ≤ vᵀSv` for some `ε > 0` are the form and mass of one cell of side `√(24ε)`. The
inequality thus characterizes cell form and mass data. The metrics of wet families on a state domain
are exactly the finite sums `Σ Sᵢ/mᵢ(x)` of such pairs with every `mᵢ` positive on the domain (for
positive semidefinite `Sᵢ` the inequality says that `∇mᵢ` lies in the range of `Sᵢ`; that
reformulation is not formalized).

For a family wet at the three points, the landed action is convex along a line in the state: its
second difference is a sum of nonnegative terms `2t² q(v) (∇m·u)²/(m m₊ m₋)`. A flat second
difference with a nonzero step `t`, at three states where every mass is positive, therefore kills
`q(v) (∇m·u)²` cell by cell. Applied on the midlines through the centre of the unit square, along
`x₂` at `v = e₂` and along `x₁` at a direction `v₀` with `v₀.1 ≠ 0`, namely `(3, -1)` and `(1, 40)`,
the null directions of the rank-one summands, this shows that no wet landed family displays the
two-cell or three-cell metric of `Boundary` and `Interior`: it would force every mass to be
constant.
-/

open Set

namespace Navier.HangingFaceFluxSource.RT0Episode.ActionLedger.StopCalibration.Display

open PotentialLower (Coord Cell action)
open CornerDominance (slope1 slope2 mass_expand)
open Navier.HangingFaceFlux.RepairContract.OldOptimum (Faces)
open Navier.HangingFaceFlux.FrozenTrace (Square)

noncomputable section

/-! ## The kernel inequality -/

/-- The net outflow is controlled by the mean square: `net² ≤ 24 meanSq`. -/
theorem net_sq_le (f : Faces) : f.net ^ 2 ≤ 24 * f.meanSq := by
  simp only [Faces.net, Faces.meanSq]
  nlinarith [sq_nonneg (f.west + f.east), sq_nonneg (f.south + f.north),
    sq_nonneg (f.east - f.west - (f.north - f.south))]

theorem slope_dot (K : Cell) (v : Coord) :
    slope1 K * v.1 + slope2 K * v.2 = -K.square.side * (K.faces v).net := by
  simp only [slope1, slope2, Cell.mass, Cell.faces, Faces.net]
  ring

/-- Kernel inequality: `side² (∇m·v)² ≤ 24 q(v)`. A direction with zero cell form carries no
mass slope. -/
theorem kernel (K : Cell) (v : Coord) :
    K.square.side ^ 2 * (slope1 K * v.1 + slope2 K * v.2) ^ 2 ≤ 24 * K.quadratic v := by
  rw [slope_dot, Cell.quadratic, PhaseLift.cellQuadratic]
  have h := net_sq_le (K.faces v)
  have s := pow_nonneg K.square.side_pos.le 4
  nlinarith [mul_le_mul_of_nonneg_left h s]

theorem slope_eq_zero_of_quadratic {K : Cell} {v : Coord} (h : K.quadratic v = 0) :
    slope1 K * v.1 + slope2 K * v.2 = 0 := by
  have k := kernel K v
  rw [h, mul_zero] at k
  have p := pow_pos K.square.side_pos 2
  have : (slope1 K * v.1 + slope2 K * v.2) ^ 2 = 0 :=
    le_antisymm (by nlinarith [sq_nonneg (slope1 K * v.1 + slope2 K * v.2)]) (sq_nonneg _)
  exact pow_eq_zero_iff (two_ne_zero) |>.1 this

/-! ## Every admissible form and mass is displayed by one cell -/

/-- Traces `α a + β b + γ p` with `a = (1, 1, 0, 0)`, `b = (0, 0, 1, 1)` net free and
`p = (-1, 1, -1, 1)/4` of unit net. -/
def traces (α β γ : ℝ) : Faces := ⟨α - γ / 4, α + γ / 4, β - γ / 4, β + γ / 4⟩

/-- The cell of side `ℓ` and initial amount `m₀` whose trace columns have net-free components
with Gram matrix `A` (by a Cholesky factor) and net outflows `γ₁, γ₂`. For the `meanSq` polar form
the full Gram matrix of the columns is `A + γγᵀ/24`, as `gramCell_quadratic` records. -/
def gramCell (ℓ : ℝ) (hℓ : 0 < ℓ) (m₀ A₁₁ A₁₂ A₂₂ γ₁ γ₂ : ℝ) : Cell :=
  ⟨⟨0, 0, ℓ, hℓ⟩, m₀, traces (Real.sqrt A₁₁) 0 γ₁,
    traces (A₁₂ / Real.sqrt A₁₁) (Real.sqrt (A₂₂ - A₁₂ ^ 2 / A₁₁)) γ₂⟩

theorem gramCell_mass (ℓ : ℝ) (hℓ : 0 < ℓ) (m₀ A₁₁ A₁₂ A₂₂ γ₁ γ₂ : ℝ) (x : Coord) :
    (gramCell ℓ hℓ m₀ A₁₁ A₁₂ A₂₂ γ₁ γ₂).mass x = m₀ - ℓ * (γ₁ * x.1 + γ₂ * x.2) := by
  simp only [gramCell, traces, Cell.mass, Cell.faces, Faces.net]
  ring

theorem gramCell_quadratic {ℓ : ℝ} (hℓ : 0 < ℓ) (m₀ : ℝ) {A₁₁ A₁₂ A₂₂ : ℝ} (γ₁ γ₂ : ℝ)
    (h₁ : 0 ≤ A₁₁) (h₂ : 0 ≤ A₂₂) (h₃ : A₁₂ ^ 2 ≤ A₁₁ * A₂₂) (v : Coord) :
    (gramCell ℓ hℓ m₀ A₁₁ A₁₂ A₂₂ γ₁ γ₂).quadratic v =
      ℓ ^ 4 * (A₁₁ * v.1 ^ 2 + 2 * A₁₂ * v.1 * v.2 + A₂₂ * v.2 ^ 2 +
        (γ₁ * v.1 + γ₂ * v.2) ^ 2 / 24) := by
  -- The Cholesky factor: `α₁² = A₁₁`, `α₁ α₂ = A₁₂`, `α₂² + β₂² = A₂₂`.
  have gram : Real.sqrt A₁₁ ^ 2 = A₁₁ ∧ Real.sqrt A₁₁ * (A₁₂ / Real.sqrt A₁₁) = A₁₂ ∧
      (A₁₂ / Real.sqrt A₁₁) ^ 2 + Real.sqrt (A₂₂ - A₁₂ ^ 2 / A₁₁) ^ 2 = A₂₂ := by
    rcases h₁.eq_or_lt with h | h
    · have z : A₁₂ = 0 := by nlinarith [sq_nonneg A₁₂]
      rw [← h, z]
      simp [Real.sq_sqrt h₂]
    · have p := Real.sqrt_pos.2 h
      have s := Real.sq_sqrt h.le
      have d : 0 ≤ A₂₂ - A₁₂ ^ 2 / A₁₁ := by
        rw [sub_nonneg, div_le_iff₀ h]
        linarith
      refine ⟨s, by field_simp, ?_⟩
      rw [Real.sq_sqrt d, div_pow, s]
      field_simp
      ring
  obtain ⟨g₁, g₂, g₃⟩ := gram
  simp only [gramCell, traces, Cell.quadratic, PhaseLift.cellQuadratic, Cell.faces,
    Faces.meanSq]
  linear_combination (ℓ ^ 4 * v.1 ^ 2) * g₁ + (2 * ℓ ^ 4 * v.1 * v.2) * g₂ +
    (ℓ ^ 4 * v.2 ^ 2) * g₃

/-- Exact one-cell characterization. A form `[[a, b], [b, c]]` and an affine mass `m₀ + g·x` are
the form and mass of a landed cell iff `ε (g·v)² ≤ a v₁² + 2b v₁v₂ + c v₂²` for some `ε > 0`. The
right side forces the form to be positive semidefinite; for such forms it says that `g` lies in
the range of the form, a reformulation that is not formalized. -/
theorem displayed_iff (m₀ g₁ g₂ a b c : ℝ) :
    (∃ K : Cell, (∀ v : Coord, K.quadratic v = a * v.1 ^ 2 + 2 * b * v.1 * v.2 + c * v.2 ^ 2) ∧
      ∀ x : Coord, K.mass x = m₀ + g₁ * x.1 + g₂ * x.2) ↔
    ∃ ε > 0, ∀ v : Coord,
      ε * (g₁ * v.1 + g₂ * v.2) ^ 2 ≤ a * v.1 ^ 2 + 2 * b * v.1 * v.2 + c * v.2 ^ 2 := by
  constructor
  · rintro ⟨K, hq, hm⟩
    have hs : slope1 K = g₁ ∧ slope2 K = g₂ := by
      simp only [slope1, slope2, hm]
      constructor <;> ring
    refine ⟨K.square.side ^ 2 / 24, by have := K.square.side_pos; positivity, fun v => ?_⟩
    have k := kernel K v
    rw [hs.1, hs.2, hq] at k
    linarith
  · rintro ⟨ε, hε, h⟩
    set ℓ := Real.sqrt (24 * ε)
    have hℓ : 0 < ℓ := Real.sqrt_pos.2 (by positivity)
    have ℓ2 : ℓ ^ 2 = 24 * ε := Real.sq_sqrt (by positivity)
    have p4 : 0 < ℓ ^ 4 := by positivity
    set A₁₁ := (a - ε * g₁ ^ 2) / ℓ ^ 4
    set A₁₂ := (b - ε * g₁ * g₂) / ℓ ^ 4
    set A₂₂ := (c - ε * g₂ ^ 2) / ℓ ^ 4
    have e₁ := h (1, 0)
    have e₂ := h (0, 1)
    simp only [mul_one, mul_zero, add_zero, zero_add, one_pow, ne_eq,
      OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow] at e₁ e₂
    have h₁ : 0 ≤ A₁₁ := div_nonneg (by linarith) p4.le
    have h₂ : 0 ≤ A₂₂ := div_nonneg (by linarith) p4.le
    have h₃ : A₁₂ ^ 2 ≤ A₁₁ * A₂₂ := by
      -- The reduced form `P = S - ε g gᵀ` is nonnegative, so its discriminant is not positive.
      have P (v : Coord) : 0 ≤ (a - ε * g₁ ^ 2) * v.1 ^ 2 + 2 * (b - ε * g₁ * g₂) * v.1 * v.2 +
          (c - ε * g₂ ^ 2) * v.2 ^ 2 := by
        have := h v
        nlinarith
      have key : (b - ε * g₁ * g₂) ^ 2 ≤ (a - ε * g₁ ^ 2) * (c - ε * g₂ ^ 2) := by
        have k₁ := P (b - ε * g₁ * g₂, -(a - ε * g₁ ^ 2))
        have k₂ := P (-(c - ε * g₂ ^ 2 + 1), b - ε * g₁ * g₂)
        simp only at k₁ k₂
        rcases (show 0 ≤ a - ε * g₁ ^ 2 by linarith).eq_or_lt with z | z
        · rw [← z] at k₂ ⊢
          nlinarith [sq_nonneg (b - ε * g₁ * g₂)]
        · by_contra hne
          nlinarith [mul_pos z (sub_pos.2 (lt_of_not_ge hne))]
      simp only [A₁₁, A₁₂, A₂₂]
      rw [div_pow, div_mul_div_comm, ← sq]
      exact div_le_div_of_nonneg_right key (by positivity)
    refine ⟨gramCell ℓ hℓ m₀ A₁₁ A₁₂ A₂₂ (-g₁ / ℓ) (-g₂ / ℓ), fun v => ?_, fun x => ?_⟩
    · rw [gramCell_quadratic hℓ m₀ _ _ h₁ h₂ h₃]
      simp only [A₁₁, A₁₂, A₂₂]
      field_simp
      linear_combination (g₁ * v.1 + g₂ * v.2) ^ 2 * ℓ2
    · rw [gramCell_mass]
      field_simp
      ring

/-- Family form of `displayed_iff`: finitely many forms and affine masses are the forms and masses
of a family of landed cells iff each pair passes the one-cell test. The action of such a family is
`Σ qᵢ(v)/mᵢ(x)` by definition. -/
theorem family_displayed_iff {ι : Type*} (m₀ g₁ g₂ a b c : ι → ℝ) :
    (∃ cells : ι → Cell, ∀ i, (∀ v : Coord,
      (cells i).quadratic v = a i * v.1 ^ 2 + 2 * b i * v.1 * v.2 + c i * v.2 ^ 2) ∧
      ∀ x : Coord, (cells i).mass x = m₀ i + g₁ i * x.1 + g₂ i * x.2) ↔
    ∀ i, ∃ ε > 0, ∀ v : Coord, ε * (g₁ i * v.1 + g₂ i * v.2) ^ 2 ≤
      a i * v.1 ^ 2 + 2 * b i * v.1 * v.2 + c i * v.2 ^ 2 := by
  constructor
  · rintro ⟨cells, h⟩ i
    exact (displayed_iff _ _ _ _ _ _).1 ⟨cells i, h i⟩
  · intro h
    choose cells hcells using fun i =>
      (displayed_iff (m₀ i) (g₁ i) (g₂ i) (a i) (b i) (c i)).2 (h i)
    exact ⟨cells, hcells⟩

/-! ## Convexity of the landed action along lines -/

private theorem second_difference_term {q m d : ℝ} (hm : 0 < m) (hp : 0 < m + d)
    (hn : 0 < m - d) :
    q / (m + d) + q / (m - d) - 2 * (q / m) = 2 * q * d ^ 2 / (m * (m + d) * (m - d)) := by
  field_simp
  ring

/-- The second difference of the landed action along `u` is the sum of
`2 q(v) (t ∇m·u)²/(m m₊ m₋)` over the cells. -/
theorem second_difference {ι : Type*} [Fintype ι] (cells : ι → Cell) (x u v : Coord) (t : ℝ)
    (wet : ∀ i, 0 < (cells i).mass x ∧ 0 < (cells i).mass (x + t • u) ∧
      0 < (cells i).mass (x - t • u)) :
    action cells (x + t • u) v + action cells (x - t • u) v - 2 * action cells x v =
      ∑ i, 2 * (cells i).quadratic v * (t * (slope1 (cells i) * u.1 + slope2 (cells i) * u.2)) ^ 2 /
        ((cells i).mass x * (cells i).mass (x + t • u) * (cells i).mass (x - t • u)) := by
  simp only [action, Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  obtain ⟨h₀, hplus, hminus⟩ := wet i
  set d := slope1 (cells i) * u.1 + slope2 (cells i) * u.2
  have ep : (cells i).mass (x + t • u) = (cells i).mass x + t * d := by
    rw [mass_expand (cells i) (x + t • u), mass_expand (cells i) x]
    simp only [Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul, d]
    ring
  have em : (cells i).mass (x - t • u) = (cells i).mass x - t * d := by
    rw [mass_expand (cells i) (x - t • u), mass_expand (cells i) x]
    simp only [Prod.fst_sub, Prod.snd_sub, Prod.smul_fst, Prod.smul_snd, smul_eq_mul, d]
    ring
  rw [ep] at hplus
  rw [em] at hminus
  rw [ep, em]
  exact second_difference_term h₀ hplus hminus

/-- A flat second difference with a nonzero step, at three states where every mass is positive,
kills `q(v) (∇m·u)²` cell by cell. -/
theorem flat_kills {ι : Type*} [Fintype ι] (cells : ι → Cell) {x u v : Coord} {t : ℝ}
    (ht : t ≠ 0)
    (wet : ∀ i, 0 < (cells i).mass x ∧ 0 < (cells i).mass (x + t • u) ∧
      0 < (cells i).mass (x - t • u))
    (flat : action cells (x + t • u) v + action cells (x - t • u) v - 2 * action cells x v = 0)
    (i : ι) :
    (cells i).quadratic v * (slope1 (cells i) * u.1 + slope2 (cells i) * u.2) ^ 2 = 0 := by
  rw [second_difference cells x u v t wet] at flat
  have nonneg (j : ι) : 0 ≤ 2 * (cells j).quadratic v *
      (t * (slope1 (cells j) * u.1 + slope2 (cells j) * u.2)) ^ 2 /
      ((cells j).mass x * (cells j).mass (x + t • u) * (cells j).mass (x - t • u)) := by
    obtain ⟨h₀, hplus, hminus⟩ := wet j
    have := (cells j).quadratic_nonneg v
    positivity
  have term := (Finset.sum_eq_zero_iff_of_nonneg fun j _ => nonneg j).1 flat i
    (Finset.mem_univ i)
  obtain ⟨h₀, hplus, hminus⟩ := wet i
  have den : 0 < (cells i).mass x * (cells i).mass (x + t • u) * (cells i).mass (x - t • u) := by
    positivity
  rw [div_eq_zero_iff, or_iff_left den.ne'] at term
  have t2 : 0 < t ^ 2 := by positivity
  rw [mul_pow] at term
  have : 2 * t ^ 2 * ((cells i).quadratic v *
      (slope1 (cells i) * u.1 + slope2 (cells i) * u.2) ^ 2) = 0 := by
    linear_combination term
  rcases mul_eq_zero.1 this with h | h
  · nlinarith
  · exact h

/-! ## Rigidity -/

private theorem mem_square {x : Coord} (h₁ : x.1 ∈ Icc (0 : ℝ) 1) (h₂ : x.2 ∈ Icc (0 : ℝ) 1) :
    x ∈ Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1 := ⟨h₁, h₂⟩

/-- A wet landed family whose action is flat along `x₂` at `v = e₂` and flat along `x₁` at a
direction `v₀` with `v₀.1 ≠ 0`, both about the centre of the unit square, has constant masses. -/
theorem masses_constant {ι : Type*} [Fintype ι] (cells : ι → Cell)
    (wet : ∀ x ∈ Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1, ∀ i, 0 < (cells i).mass x) {v₀ : Coord}
    (hv₀ : v₀.1 ≠ 0)
    (flat₂ : action cells (1 / 2, 1) (0, 1) + action cells (1 / 2, 0) (0, 1) -
      2 * action cells (1 / 2, 1 / 2) (0, 1) = 0)
    (flat₁ : action cells (1, 1 / 2) v₀ + action cells (0, 1 / 2) v₀ -
      2 * action cells (1 / 2, 1 / 2) v₀ = 0) (i : ι) :
    slope1 (cells i) = 0 ∧ slope2 (cells i) = 0 := by
  have w (x : Coord) (h₁ : x.1 ∈ Icc (0 : ℝ) 1) (h₂ : x.2 ∈ Icc (0 : ℝ) 1) (j : ι) :=
    wet x (mem_square h₁ h₂) j
  have c : ((1 / 2, 1 / 2) : Coord) + (1 / 2 : ℝ) • ((0, 1) : Coord) = (1 / 2, 1) := by
    ext <;> norm_num
  have c' : ((1 / 2, 1 / 2) : Coord) - (1 / 2 : ℝ) • ((0, 1) : Coord) = (1 / 2, 0) := by
    ext <;> norm_num
  have d : ((1 / 2, 1 / 2) : Coord) + (1 / 2 : ℝ) • ((1, 0) : Coord) = (1, 1 / 2) := by
    ext <;> norm_num
  have d' : ((1 / 2, 1 / 2) : Coord) - (1 / 2 : ℝ) • ((1, 0) : Coord) = (0, 1 / 2) := by
    ext <;> norm_num
  have k₂ := flat_kills cells (x := (1 / 2, 1 / 2)) (u := (0, 1)) (v := (0, 1)) (t := 1 / 2)
    (by norm_num) (fun j => by
      rw [c, c']
      exact ⟨w _ (by norm_num) (by norm_num) j, w _ (by norm_num) (by norm_num) j,
        w _ (by norm_num) (by norm_num) j⟩) (by rw [c, c']; exact flat₂) i
  have s₂ : slope2 (cells i) = 0 := by
    simp only [mul_zero, zero_add, mul_one] at k₂
    rcases mul_eq_zero.1 k₂ with h | h
    · have := slope_eq_zero_of_quadratic h
      simpa using this
    · exact pow_eq_zero_iff two_ne_zero |>.1 h
  have k₁ := flat_kills cells (x := (1 / 2, 1 / 2)) (u := (1, 0)) (v := v₀) (t := 1 / 2)
    (by norm_num) (fun j => by
      rw [d, d']
      exact ⟨w _ (by norm_num) (by norm_num) j, w _ (by norm_num) (by norm_num) j,
        w _ (by norm_num) (by norm_num) j⟩) (by rw [d, d']; exact flat₁) i
  refine ⟨?_, s₂⟩
  simp only [mul_one, mul_zero, add_zero] at k₁
  rcases mul_eq_zero.1 k₁ with h | h
  · have := slope_eq_zero_of_quadratic h
    rw [s₂, zero_mul, add_zero] at this
    exact (mul_eq_zero.1 this).resolve_right hv₀
  · exact pow_eq_zero_iff two_ne_zero |>.1 h

/-- With constant masses the landed action does not depend on the state. -/
theorem action_const_of_slopes {ι : Type*} [Fintype ι] (cells : ι → Cell)
    (h : ∀ i, slope1 (cells i) = 0 ∧ slope2 (cells i) = 0) (x y v : Coord) :
    action cells x v = action cells y v := by
  simp only [action]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [mass_expand (cells i) x, mass_expand (cells i) y, (h i).1, (h i).2]
  ring_nf

/-- A wet landed family whose action has a flat second difference along `x₂` at the centre for
`v = e₂` (for instance one whose action does not depend on `x₂`) has every mass independent of
`x₂`; by the kernel inequality a cell whose mass moves along `x₁` has a form positive on every `v`
with `v₁ ≠ 0`. -/
theorem one_coordinate {ι : Type*} [Fintype ι] (cells : ι → Cell)
    (wet : ∀ x ∈ Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1, ∀ i, 0 < (cells i).mass x)
    (flat₂ : action cells (1 / 2, 1) (0, 1) + action cells (1 / 2, 0) (0, 1) -
      2 * action cells (1 / 2, 1 / 2) (0, 1) = 0) (i : ι) :
    slope2 (cells i) = 0 ∧
      ∀ v : Coord, slope1 (cells i) ≠ 0 → v.1 ≠ 0 → 0 < (cells i).quadratic v := by
  have c : ((1 / 2, 1 / 2) : Coord) + (1 / 2 : ℝ) • ((0, 1) : Coord) = (1 / 2, 1) := by
    ext <;> norm_num
  have c' : ((1 / 2, 1 / 2) : Coord) - (1 / 2 : ℝ) • ((0, 1) : Coord) = (1 / 2, 0) := by
    ext <;> norm_num
  have k₂ := flat_kills cells (x := (1 / 2, 1 / 2)) (u := (0, 1)) (v := (0, 1)) (t := 1 / 2)
    (by norm_num) (fun j => by
      rw [c, c']
      exact ⟨wet _ (mem_square (by norm_num) (by norm_num)) j,
        wet _ (mem_square (by norm_num) (by norm_num)) j,
        wet _ (mem_square (by norm_num) (by norm_num)) j⟩) (by rw [c, c']; exact flat₂) i
  have s₂ : slope2 (cells i) = 0 := by
    simp only [mul_zero, zero_add, mul_one] at k₂
    rcases mul_eq_zero.1 k₂ with h | h
    · have := slope_eq_zero_of_quadratic h
      simpa using this
    · exact pow_eq_zero_iff two_ne_zero |>.1 h
  refine ⟨s₂, fun v h₁ hv => ?_⟩
  rcases ((cells i).quadratic_nonneg v).eq_or_lt with h | h
  · have := slope_eq_zero_of_quadratic h.symm
    rw [s₂, zero_mul, add_zero] at this
    exact absurd ((mul_eq_zero.1 this).resolve_left h₁) hv
  · exact h

/-! ## The report metrics are not displayed -/

/-- No wet landed family displays the two-cell metric `I/64 + w wᵀ/(64(1 + 9x₁))`,
`w = (1, 3)`, on the unit square. -/
theorem twoCell_not_displayed {ι : Type*} [Fintype ι] (cells : ι → Cell)
    (wet : ∀ x ∈ Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1, ∀ i, 0 < (cells i).mass x) :
    ¬ ∀ x ∈ Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1, ∀ v : Coord,
      action cells x v = (v.1 ^ 2 + v.2 ^ 2) / 64 + (v.1 + 3 * v.2) ^ 2 / (64 * (1 + 9 * x.1)) := by
  intro h
  have ev (x : Coord) (h₁ : x.1 ∈ Icc (0 : ℝ) 1) (h₂ : x.2 ∈ Icc (0 : ℝ) 1) (v : Coord) :=
    h x (mem_square h₁ h₂) v
  have slopes := masses_constant cells wet (v₀ := (3, -1)) (by norm_num)
    (by
      rw [ev _ (by norm_num) (by norm_num), ev _ (by norm_num) (by norm_num),
        ev _ (by norm_num) (by norm_num)]
      norm_num)
    (by
      rw [ev _ (by norm_num) (by norm_num), ev _ (by norm_num) (by norm_num),
        ev _ (by norm_num) (by norm_num)]
      norm_num)
  have e := action_const_of_slopes cells slopes (0, 0) (1, 0) (1, 0)
  rw [ev _ (by norm_num) (by norm_num), ev _ (by norm_num) (by norm_num)] at e
  norm_num at e

/-- No wet landed family displays the three-cell metric
`([[101, 10], [10, 1]] + v vᵀ k(x₁))/32768`, `v = (40, -1)`,
`k = 1/(1 + 16x₁) + 1/(17 - 16x₁)`, on the unit square. -/
theorem threeCell_not_displayed {ι : Type*} [Fintype ι] (cells : ι → Cell)
    (wet : ∀ x ∈ Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1, ∀ i, 0 < (cells i).mass x) :
    ¬ ∀ x ∈ Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1, ∀ v : Coord,
      action cells x v = (101 * v.1 ^ 2 + 20 * v.1 * v.2 + v.2 ^ 2) / 32768 +
        (40 * v.1 - v.2) ^ 2 / (32768 * (1 + 16 * x.1)) +
        (40 * v.1 - v.2) ^ 2 / (32768 * (17 - 16 * x.1)) := by
  intro h
  have ev (x : Coord) (h₁ : x.1 ∈ Icc (0 : ℝ) 1) (h₂ : x.2 ∈ Icc (0 : ℝ) 1) (v : Coord) :=
    h x (mem_square h₁ h₂) v
  have slopes := masses_constant cells wet (v₀ := (1, 40)) (by norm_num)
    (by
      rw [ev _ (by norm_num) (by norm_num), ev _ (by norm_num) (by norm_num),
        ev _ (by norm_num) (by norm_num)]
      norm_num)
    (by
      rw [ev _ (by norm_num) (by norm_num), ev _ (by norm_num) (by norm_num),
        ev _ (by norm_num) (by norm_num)]
      norm_num)
  have e := action_const_of_slopes cells slopes (0, 0) (1 / 2, 0) (1, 0)
  rw [ev _ (by norm_num) (by norm_num), ev _ (by norm_num) (by norm_num)] at e
  norm_num at e

end

end Navier.HangingFaceFluxSource.RT0Episode.ActionLedger.StopCalibration.Display

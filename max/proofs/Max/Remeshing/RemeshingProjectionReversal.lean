import Max.Remeshing.RemeshingProjectionCycle
import Mathlib.Analysis.InnerProductSpace.PiL2

/-! # Rotating lines in a fixed Euclidean plane

The coordinates are rational at every grid point. The chronological word uses
actual orthogonal projections, and its read remains the first Cartesian
coordinate. This is an abstract control for the projection grammar. It does
not assert that these target lines are realized by Whitney meshes.
-/

namespace Max.RemeshingProjectionReversal

open Max.RemeshingProjectionCycle
open scoped InnerProductSpace

set_option autoImplicit false

abbrev Plane := EuclideanSpace ℝ (Fin 2)

private def coordinates {K : Type*} [Field K] (t : K) : Fin 2 → K :=
  ![(1 - t ^ 2) / (1 + t ^ 2), 2 * t / (1 + t ^ 2)]

noncomputable def u (t : ℝ) : Plane := WithLp.toLp 2 (coordinates t)

noncomputable def quarterTurn (v : Plane) : Plane := WithLp.toLp 2 ![-v 1, v 0]

def rationalRay (n k : ℕ) : Fin 2 → ℚ := coordinates ((k : ℚ) / n)

noncomputable def gridRay (n k : ℕ) : Plane := u ((k : ℝ) / n)

theorem grid_ray_rational (n k : ℕ) (j : Fin 2) :
    gridRay n k j = (rationalRay n k j : ℝ) := by
  fin_cases j <;> simp [gridRay, u, coordinates, rationalRay]

theorem turned_grid_ray_rational (n k : ℕ) (j : Fin 2) :
    quarterTurn (gridRay n k) j =
      ((![-rationalRay n k 1, rationalRay n k 0] : Fin 2 → ℚ) j : ℝ) := by
  fin_cases j
  · change -(gridRay n k 1) = ((-rationalRay n k 1 : ℚ) : ℝ)
    rw [grid_ray_rational, Rat.cast_neg]
  · exact grid_ray_rational n k 0

private theorem inner_coordinates (x y : Plane) :
    ⟪x, y⟫_ℝ = x 0 * y 0 + x 1 * y 1 := by
  rw [PiLp.inner_apply, Fin.sum_univ_two]
  simp only [Real.inner_apply]

theorem adjacent_inner_formula (s t : ℝ) :
    ⟪u s, u t⟫_ℝ = 1 - 2 * (s - t) ^ 2 / ((1 + s ^ 2) * (1 + t ^ 2)) := by
  rw [inner_coordinates]
  change (1 - s ^ 2) / (1 + s ^ 2) * ((1 - t ^ 2) / (1 + t ^ 2)) +
    (2 * s / (1 + s ^ 2)) * (2 * t / (1 + t ^ 2)) =
    1 - 2 * (s - t) ^ 2 / ((1 + s ^ 2) * (1 + t ^ 2))
  have hs : 1 + s ^ 2 ≠ 0 := by positivity
  have ht : 1 + t ^ 2 ≠ 0 := by positivity
  field_simp [hs, ht]
  ring

theorem u_unit (t : ℝ) : ⟪u t, u t⟫_ℝ = 1 := by
  rw [adjacent_inner_formula]
  simp

theorem turn_preserves_inner (x y : Plane) :
    ⟪quarterTurn x, quarterTurn y⟫_ℝ = ⟪x, y⟫_ℝ := by
  rw [inner_coordinates, inner_coordinates]
  change -x 1 * -y 1 + x 0 * y 0 = x 0 * y 0 + x 1 * y 1
  ring

private theorem turn_zero : quarterTurn (u 0) = u 1 := by
  ext j
  fin_cases j <;> norm_num [quarterTurn, u, coordinates]

private theorem turn_one : quarterTurn (u 1) = -u 0 := by
  ext j
  fin_cases j <;> norm_num [quarterTurn, u, coordinates]

private theorem grid_zero (n : ℕ) : gridRay n 0 = u 0 := by simp [gridRay]

private theorem grid_end {n : ℕ} (hn : n ≠ 0) : gridRay n n = u 1 := by
  simp [gridRay, show (n : ℝ) ≠ 0 by exact_mod_cast hn]

private noncomputable def line (q : Plane) (unit : ⟪q, q⟫_ℝ = 1) : Projection Plane where
  toLinearMap :=
    { toFun := fun x => ⟪q, x⟫_ℝ • q
      map_add' := fun x y => by simp [inner_add_right, add_smul]
      map_smul' := fun a x => by simp [real_inner_smul_right, smul_smul] }
  symmetric := by
    intro x y
    dsimp
    rw [real_inner_smul_left, real_inner_smul_right, real_inner_comm q x]
    ring
  idempotent := fun x => by
    dsimp
    rw [real_inner_smul_right, unit, mul_one]

private theorem line_apply (q : Plane) (unit : ⟪q, q⟫_ℝ = 1) (x : Plane) :
    line q unit x = ⟪q, x⟫_ℝ • q := rfl

/-- The actual quarter word appends the unit representative at each successive grid point. -/
private noncomputable def quarter (q : ℕ → Plane) (unit : ∀ k, ⟪q k, q k⟫_ℝ = 1) :
    ℕ → List (Projection Plane)
  | 0 => []
  | k + 1 => quarter q unit k ++ [line (q (k + 1)) (unit (k + 1))]

private noncomputable def amplitude (q : ℕ → Plane) : ℕ → ℝ
  | 0 => 1
  | k + 1 => amplitude q k * ⟪q (k + 1), q k⟫_ℝ

private theorem quarter_apply (q : ℕ → Plane) (unit : ∀ k, ⟪q k, q k⟫_ℝ = 1) (k : ℕ) :
    wordMap (quarter q unit k) (q 0) = amplitude q k • q k := by
  induction k with
  | zero => simp [quarter, amplitude]
  | succ k ih =>
    simp only [quarter, wordMap_append, wordMap_single, ih, line_apply, real_inner_smul_right, amplitude]

private theorem amplitude_turn (q : ℕ → Plane) (k : ℕ) :
    amplitude (quarterTurn ∘ q) k = amplitude q k := by
  induction k with
  | zero => rfl
  | succ k ih => simp only [amplitude, Function.comp_apply, turn_preserves_inner, ih]

private theorem grid_unit (n k : ℕ) : ⟪gridRay n k, gridRay n k⟫_ℝ = 1 := u_unit _

private theorem turned_unit (n k : ℕ) :
    ⟪quarterTurn (gridRay n k), quarterTurn (gridRay n k)⟫_ℝ = 1 := by
  rw [turn_preserves_inner, grid_unit]

noncomputable def word (n : ℕ) : List (Projection Plane) :=
  quarter (gridRay n) (grid_unit n) n ++
    quarter (quarterTurn ∘ gridRay n) (turned_unit n) n

noncomputable def a (n : ℕ) : ℝ := amplitude (gridRay n) n ^ 2

theorem rotating_endpoint {n : ℕ} (hn : n ≠ 0) :
    wordMap (word n) (u 0) = a n • (-u 0) := by
  have start : (quarterTurn ∘ gridRay n) 0 = gridRay n n := by
    rw [Function.comp_apply, grid_zero, turn_zero, grid_end hn]
  have finish : (quarterTurn ∘ gridRay n) n = -u 0 := by
    rw [Function.comp_apply, grid_end hn, turn_one]
  have first := quarter_apply (gridRay n) (grid_unit n) n
  have second := quarter_apply (quarterTurn ∘ gridRay n) (turned_unit n) n
  rw [grid_zero] at first
  rw [start, finish, amplitude_turn] at second
  rw [word, wordMap_append, first, map_smul, second, smul_smul, a, pow_two]

private theorem factor_bounds (n k : ℕ) :
    1 - 2 / (n : ℝ) ^ 2 ≤ ⟪gridRay n (k + 1), gridRay n k⟫_ℝ ∧
      ⟪gridRay n (k + 1), gridRay n k⟫_ℝ ≤ 1 := by
  let s : ℝ := ((k + 1 : ℕ) : ℝ) / n
  let t : ℝ := (k : ℝ) / n
  change 1 - 2 / (n : ℝ) ^ 2 ≤ ⟪u s, u t⟫_ℝ ∧ ⟪u s, u t⟫_ℝ ≤ 1
  have step : s - t = 1 / (n : ℝ) := by
    dsimp [s, t]
    push_cast
    ring
  have denom : 1 ≤ (1 + s ^ 2) * (1 + t ^ 2) := by
    nlinarith [sq_nonneg s, sq_nonneg t, mul_nonneg (sq_nonneg s) (sq_nonneg t)]
  have numerator : 2 * (s - t) ^ 2 = 2 / (n : ℝ) ^ 2 := by
    rw [step, div_pow, one_pow]
    ring
  rw [adjacent_inner_formula, numerator]
  exact ⟨sub_le_sub_left (div_le_self (by positivity) denom) 1, sub_le_self _ (by positivity)⟩

private theorem quarter_bounds {n : ℕ} (hn : 2 ≤ n) (k : ℕ) :
    0 < amplitude (gridRay n) k ∧ amplitude (gridRay n) k ≤ 1 ∧
      1 - (k : ℝ) * (2 / (n : ℝ) ^ 2) ≤ amplitude (gridRay n) k := by
  have r : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have eps : 0 ≤ 2 / (n : ℝ) ^ 2 := by positivity
  have pos : 0 < 1 - 2 / (n : ℝ) ^ 2 := by
    exact sub_pos.mpr ((div_lt_one (by positivity)).mpr (by nlinarith))
  induction k with
  | zero => norm_num [amplitude]
  | succ k ih =>
    obtain ⟨lower, upper⟩ := factor_bounds n k
    have step := mul_le_mul_of_nonneg_left lower ih.1.le
    have smaller := mul_le_mul_of_nonneg_right ih.2.1 eps
    simp only [amplitude]
    refine ⟨mul_pos ih.1 (pos.trans_le lower), ?_, ?_⟩
    · exact (mul_le_mul_of_nonneg_left upper ih.1.le).trans (by simpa using ih.2.1)
    · push_cast
      nlinarith only [step, smaller, ih.2.2]

theorem amplitude_bounds {n : ℕ} (hn : 2 ≤ n) : 0 < a n ∧ a n ≤ 1 ∧ 1 - 4 / (n : ℝ) ≤ a n := by
  have H := quarter_bounds hn n
  have cancel : (n : ℝ) * (2 / (n : ℝ) ^ 2) = 2 / (n : ℝ) := by
    have h : (n : ℝ) ≠ 0 := by exact_mod_cast (show n ≠ 0 by omega)
    field_simp [h]
  rw [cancel] at H
  unfold a
  refine ⟨sq_pos_of_pos H.1, ?_, ?_⟩
  · nlinarith [mul_nonneg H.1.le (sub_nonneg.mpr H.2.1)]
  · rw [show (4 : ℝ) / n = 2 * (2 / (n : ℝ)) by ring]
    nlinarith only [sq_nonneg (amplitude (gridRay n) n - 1), H.2.2]

/-- The first Cartesian coordinate stays the read on both ends. -/
theorem signed_change {n : ℕ} (hn : 2 ≤ n) :
    wordMap (word n) (u 0) 0 - u 0 0 = -1 - a n := by
  rw [rotating_endpoint (by omega)]
  change a n * (-((1 - 0 ^ 2) / (1 + 0 ^ 2))) - ((1 - 0 ^ 2) / (1 + 0 ^ 2)) = _
  ring

theorem rotating_loss {n : ℕ} (hn : 2 ≤ n) :
    loss (word n) (u 0) = (1 - a n ^ 2) / 2 ∧ loss (word n) (u 0) ≤ 4 / (n : ℝ) := by
  have unit : ‖u 0‖ ^ 2 = 1 := (real_inner_self_eq_norm_sq (u 0)).symm.trans (u_unit 0)
  have ledger := word_loss (word n) (u 0)
  rw [rotating_endpoint (by omega), norm_smul, norm_neg, mul_pow, Real.norm_eq_abs, sq_abs, unit, mul_one] at ledger
  constructor
  · linarith
  · nlinarith [sq_nonneg (a n - 1), (amplitude_bounds hn).2.2]

private theorem quarter_length (q : ℕ → Plane) (unit : ∀ k, ⟪q k, q k⟫_ℝ = 1) (n : ℕ) :
    (quarter q unit n).length = n := by
  induction n with
  | zero => rfl
  | succ n ih => simp [quarter, ih]

theorem word_length (n : ℕ) : (word n).length = 2 * n := by
  simp only [word, List.length_append, quarter_length]
  omega

noncomputable def initialProjector : Projection Plane := line (u 0) (u_unit 0)

theorem start_on_initial_line : initialProjector (u 0) = u 0 := by
  rw [initialProjector, line_apply, u_unit, one_smul]

/-- The last target is exactly the same unoriented line projector as at the start. -/
theorem last_line_is_initial {n : ℕ} (hn : n ≠ 0) :
    (word n).getLast?.map Projection.toLinearMap = some initialProjector.toLinearMap := by
  cases n with
  | zero => exact (hn rfl).elim
  | succ m =>
    let q := quarterTurn (gridRay (m + 1) (m + 1))
    have atEnd : q = -u 0 := by
      dsimp [q]
      rw [grid_end (Nat.succ_ne_zero m), turn_one]
    have lastQuarter : (quarter (quarterTurn ∘ gridRay (m + 1)) (turned_unit (m + 1))
        (m + 1)).getLast? = some (line q (turned_unit (m + 1) (m + 1))) :=
      List.getLast?_append.trans rfl
    have last :
        (word (m + 1)).getLast? = some (line q (turned_unit (m + 1) (m + 1))) := by
      rw [word, List.getLast?_append, lastQuarter]
      rfl
    simp only [last, Option.map_some, Option.some.injEq]
    apply LinearMap.ext
    intro x
    simp only [initialProjector, line_apply, atEnd, inner_neg_left, neg_smul, smul_neg, neg_neg]

theorem smallest_amplitude : a 2 = 144 / 625 := by
  norm_num [a, amplitude, gridRay, adjacent_inner_formula]

/-- No constant controls the squared signed change by twice the loss across these closed words. -/
theorem no_uniform_squared_coefficient :
    ¬ ∃ C : ℝ, ∀ n : ℕ, 2 ≤ n →
      (wordMap (word n) (u 0) 0 - u 0 0) ^ 2 ≤ C * (2 * loss (word n) (u 0)) := by
  rintro ⟨C, all⟩
  obtain ⟨m, hm⟩ := exists_nat_gt (8 * max C 0)
  let n := m + 2
  have hn : 2 ≤ n := by dsimp [n]; omega
  have above : 8 * max C 0 < (n : ℝ) := by
    dsimp [n]
    push_cast
    linarith
  have np : 0 < (n : ℝ) := by exact_mod_cast (show 0 < n by omega)
  let L := loss (word n) (u 0)
  have lossSmall : 2 * L ≤ 8 / (n : ℝ) := by
    have h := (rotating_loss hn).2
    rw [show (8 : ℝ) / n = 2 * (4 / (n : ℝ)) by ring]
    exact mul_le_mul_of_nonneg_left h (by norm_num)
  have lossPos : 0 ≤ 2 * L := mul_nonneg (by norm_num) (loss_nonnegative _ _)
  have small : max C 0 * (8 / (n : ℝ)) < 1 := by
    rw [← mul_div_assoc, div_lt_iff₀ np, one_mul, mul_comm]
    exact above
  have lower : 1 ≤ (-1 - a n) ^ 2 := by
    nlinarith only [sq_nonneg (a n), (amplitude_bounds hn).1]
  have bound := all n hn
  rw [signed_change hn] at bound
  exact (not_lt_of_ge lower)
    ((bound.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) lossPos)).trans_lt
      ((mul_le_mul_of_nonneg_left lossSmall (le_max_right _ _)).trans_lt small))

end Max.RemeshingProjectionReversal

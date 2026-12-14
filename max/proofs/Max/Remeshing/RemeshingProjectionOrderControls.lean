import Max.Remeshing.RemeshingProjectionOrder
import Max.Remeshing.RemeshingProjectionLedger
import Mathlib.Analysis.InnerProductSpace.PiL2

/-! # Controls for order certificates

`!![0, 0; 0, 2]` with the weights `(1, 0)` or `(1, -1)` satisfies both comparison inequalities
and violates the matrix bound. In three-dimensional Euclidean space `word a b` projects onto the
`yz` plane, onto the plane of `slope a b = a • axis 0 + b • axis 1` and `axis 2`, and onto the
`xy` plane. In the frames `chain a b` its cross Gram steps are `!![0, 0; 0, 1]`,
`!![0, b; 1, 0]` and `!![a, 0; b, 0]`, with product `!![0, a * b; 0, b ^ 2]`. Exact instances
violate the bound of `closed_read_le_of_order` when one step entry is negative, when only the
forward inequality holds, and for a read whose coefficients are not a multiple of the weights.
For `0 ≤ a` and `0 ≤ b` with `a ^ 2 + b ^ 2 = 1` the absolute signed read of `slope a b` at
the input `axis 0` is `a` times the bound, with equality at `a = 1`. For `a = 3/5` and
`b = 4/5` the `xy` plane followed by the first target has no static pair certificate relative
to the zero projector with read `slope a b`, for any coefficient. Among planar line words, one
has the order bound with constant one on the line through `axis 0` and least static pair
coefficient `20/7`, and another has least static pair coefficient `1` and no order certificate
for the read `axis 0` at the input `axis 0`.
-/

namespace Max.RemeshingProjectionOrderControls

open RemeshingProjectionCycle RemeshingProjectionLedger RemeshingProjectionOrder Matrix
open scoped InnerProductSpace

set_option autoImplicit false

private theorem root_lt {r P L : ℝ} (hP : 0 ≤ P) (hL : 0 ≤ L) (h : P * L < r ^ 2) :
    Real.sqrt P * Real.sqrt L < |r| := by
  rw [← Real.sqrt_mul hP, ← Real.sqrt_sq_eq_abs]
  exact Real.sqrt_lt_sqrt (mul_nonneg hP hL) h

section Matrices

/-- `T = !![0, 0; 0, 2]` has nonnegative entries. For each of the weights `(1, 0)` and `(1, -1)`,
`T *ᵥ p ≤ p` and `Tᵀ *ᵥ p ≤ p`, while for `x = (1, 1)` the squared read `p ⬝ᵥ (x - T *ᵥ x)`
exceeds `∑ j, p j ^ 2` times `∑ j, x j ^ 2 - ∑ i, (T *ᵥ x) i ^ 2`. -/
theorem weights_or_contraction_needed :
    let T : Matrix (Fin 2) (Fin 2) ℝ := !![0, 0; 0, 2]
    let x : Fin 2 → ℝ := ![1, 1]
    (∀ i j, 0 ≤ T i j) ∧
      ∀ p ∈ [(![1, 0] : Fin 2 → ℝ), ![1, -1]], T *ᵥ p ≤ p ∧ Tᵀ *ᵥ p ≤ p ∧
        (∑ j, p j ^ 2) * (∑ j, x j ^ 2 - ∑ i, (T *ᵥ x) i ^ 2) < (p ⬝ᵥ (x - T *ᵥ x)) ^ 2 := by
  intro T x
  refine ⟨fun i j => by fin_cases i <;> fin_cases j <;> simp [T], fun p hp => ?_⟩
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl
  · refine ⟨fun i => ?_, fun i => ?_, ?_⟩
    · fin_cases i <;> simp [T, mulVec, dotProduct, Fin.sum_univ_two]
    · fin_cases i <;> simp [T, mulVec, dotProduct, Fin.sum_univ_two]
    · simp [T, x, mulVec, dotProduct, Fin.sum_univ_two]
      norm_num
  · refine ⟨fun i => ?_, fun i => ?_, ?_⟩
    · fin_cases i <;> simp [T, mulVec, dotProduct, Fin.sum_univ_two]
    · fin_cases i <;> simp [T, mulVec, dotProduct, Fin.sum_univ_two]
    · simp [T, x, mulVec, dotProduct, Fin.sum_univ_two]
      norm_num

end Matrices

section Space

/-- Three-dimensional Euclidean space. -/
abbrev Space := EuclideanSpace ℝ (Fin 3)

/-- The standard unit vector with index `i`. -/
noncomputable def axis (i : Fin 3) : Space := EuclideanSpace.single i 1

theorem axis_inner (i j : Fin 3) : ⟪axis i, axis j⟫_ℝ = if i = j then 1 else 0 := by
  simp [axis, EuclideanSpace.inner_single_left, PiLp.single_apply]

@[simp] theorem norm_axis (i : Fin 3) : ‖axis i‖ = 1 := by simp [axis]

/-- The vector `a • axis 0 + b • axis 1`. -/
noncomputable def slope (a b : ℝ) : Space := a • axis 0 + b • axis 1

theorem slope_values (a b c d : ℝ) :
    ⟪axis 0, slope a b⟫_ℝ = a ∧ ⟪axis 1, slope a b⟫_ℝ = b ∧ ⟪axis 2, slope a b⟫_ℝ = 0 ∧
      ⟪slope a b, axis 0⟫_ℝ = a ∧ ⟪slope a b, axis 1⟫_ℝ = b ∧ ⟪slope a b, axis 2⟫_ℝ = 0 ∧
      ⟪slope a b, slope c d⟫_ℝ = a * c + b * d := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  rotate_left 6
  · simp [slope, inner_add_left, inner_add_right, real_inner_smul_left, real_inner_smul_right,
      axis_inner]
    ring
  all_goals simp [slope, inner_add_left, inner_add_right, real_inner_smul_left,
    real_inner_smul_right, axis_inner]

@[simp] theorem norm_slope_sq (a b : ℝ) : ‖slope a b‖ ^ 2 = a ^ 2 + b ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, (slope_values a b a b).2.2.2.2.2.2]
  ring

/-- The frames `(axis 0, axis 1)`, `(axis 2, axis 1)`, `(slope a b, axis 2)`, and
`(axis 0, axis 1)` again from index `3` on. -/
noncomputable def chain (a b : ℝ) : ℕ → Fin 2 → Space
  | 1 => ![axis 2, axis 1]
  | 2 => ![slope a b, axis 2]
  | _ => ![axis 0, axis 1]

theorem chain_orthonormal {a b : ℝ} (unit : a ^ 2 + b ^ 2 = 1) (k : ℕ) :
    Orthonormal ℝ (chain a b k) := by
  obtain ⟨s0, s1, s2, t0, t1, t2, -⟩ := slope_values a b a b
  rw [orthonormal_iff_ite]
  rcases k with _ | _ | _ | k
  · intro i j
    fin_cases i <;> fin_cases j <;> simp [chain, axis_inner]
  · intro i j
    fin_cases i <;> fin_cases j <;> simp [chain, axis_inner]
  · intro i j
    fin_cases i <;> fin_cases j <;> simp [chain, s2, t2, unit]
  · intro i j
    fin_cases i <;> fin_cases j <;> simp [chain, axis_inner]

/-- The cross Gram step matrices `crossGram (chain a b (k + 1)) (chain a b k)`. -/
noncomputable def steps (a b : ℝ) (k : ℕ) : Matrix (Fin 2) (Fin 2) ℝ :=
  crossGram (chain a b (k + 1)) (chain a b k)

theorem steps_values (a b : ℝ) :
    steps a b 0 = !![0, 0; 0, 1] ∧ steps a b 1 = !![0, b; 1, 0] ∧
      steps a b 2 = !![a, 0; b, 0] := by
  obtain ⟨s0, s1, s2, t0, t1, t2, -⟩ := slope_values a b a b
  refine ⟨?_, ?_, ?_⟩ <;> ext i j <;> fin_cases i <;> fin_cases j <;>
    simp [steps, chain, axis_inner, s0, s1, t1, t2]

theorem product_value (a b : ℝ) : stepProduct (steps a b) 3 = !![0, a * b; 0, b ^ 2] := by
  obtain ⟨h0, h1, h2⟩ := steps_values a b
  change steps a b 2 * (steps a b 1 * (steps a b 0 * 1)) = _
  rw [h0, h1, h2]
  simp
  ring_nf

/-- The word of the projectors onto the spans of `chain a b 1`, `chain a b 2`, `chain a b 3`. -/
noncomputable def word (a b : ℝ) (unit : a ^ 2 + b ^ 2 = 1) : List (Projection Space) :=
  [frameProjection (chain a b 1) (chain_orthonormal unit 1),
    frameProjection (chain a b 2) (chain_orthonormal unit 2),
    frameProjection (chain a b 3) (chain_orthonormal unit 3)]

/-- For `a ^ 2 + b ^ 2 = 1`, `word a b unit` has length `3`, every `chain a b k` is
orthonormal, `chain a b 3 = chain a b 0`, and for every `k < 3` step `k` sends `chain a b k j`
to `∑ i, steps a b k i j • chain a b (k + 1) i`, fixes every `chain a b (k + 1) i`, and sends
every `chain a b k j` into the span of `chain a b (k + 1)`. -/
theorem word_frames {a b : ℝ} (unit : a ^ 2 + b ^ 2 = 1) :
    (word a b unit).length = 3 ∧ (∀ k, Orthonormal ℝ (chain a b k)) ∧
      chain a b (word a b unit).length = chain a b 0 ∧
      (∀ k (hk : k < (word a b unit).length) j,
        (word a b unit)[k] (chain a b k j) = ∑ i, steps a b k i j • chain a b (k + 1) i) ∧
      (∀ k (hk : k < (word a b unit).length) i,
        (word a b unit)[k] (chain a b (k + 1) i) = chain a b (k + 1) i) ∧
      (∀ k (hk : k < (word a b unit).length) j,
        (word a b unit)[k] (chain a b k j) ∈ Submodule.span ℝ (Set.range (chain a b (k + 1)))) := by
  refine ⟨rfl, chain_orthonormal unit, rfl, ?_, ?_, ?_⟩
  · intro k hk j
    change k < 3 at hk
    interval_cases k <;> rfl
  · intro k hk i
    change k < 3 at hk
    interval_cases k <;> exact frameProjection_self _ (chain_orthonormal unit _) i
  · intro k hk j
    change k < 3 at hk
    interval_cases k <;> exact frameProjection_mem _ (chain_orthonormal unit _) _

/-- For `a ^ 2 + b ^ 2 = 1`, every read `g`, and `x = c₀ • axis 0 + c₁ • axis 1`, the signed read
of `g` from `x` under `word a b unit` is
`⟪g, axis 0⟫_ℝ * (a * b * c₁ - c₀) + ⟪g, axis 1⟫_ℝ * (b ^ 2 * c₁ - c₁)`, and twice the loss of
`x` is `c₀ ^ 2 + a ^ 2 * c₁ ^ 2`. -/
theorem word_coordinates {a b : ℝ} (unit : a ^ 2 + b ^ 2 = 1) (g : Space) (c₀ c₁ : ℝ) :
    ⟪g, wordMap (word a b unit) (c₀ • axis 0 + c₁ • axis 1) - (c₀ • axis 0 + c₁ • axis 1)⟫_ℝ =
        ⟪g, axis 0⟫_ℝ * (a * b * c₁ - c₀) + ⟪g, axis 1⟫_ℝ * (b ^ 2 * c₁ - c₁) ∧
      2 * loss (word a b unit) (c₀ • axis 0 + c₁ • axis 1) = c₀ ^ 2 + a ^ 2 * c₁ ^ 2 := by
  obtain ⟨-, orthonormal, closed, transport, -, -⟩ := word_frames unit
  have returns (j : Fin 2) : wordMap (word a b unit) (chain a b 0 j) =
      ∑ i, stepProduct (steps a b) 3 i j • chain a b 0 i := by
    have h := wordMap_take_frame (word a b unit) (chain a b) (steps a b) transport
      (word a b unit).length le_rfl j
    rw [List.take_length, closed] at h
    exact h
  have combination : c₀ • axis 0 + c₁ • axis 1 = ∑ j, ![c₀, c₁] j • chain a b 0 j := by
    simp [chain, Fin.sum_univ_two]
  obtain ⟨read, energy⟩ := closed_coordinates (word a b unit) (chain a b 0)
    (stepProduct (steps a b) 3) g (orthonormal 0) returns ![c₀, c₁]
  rw [combination, read, energy, product_value]
  constructor
  · simp [chain, mulVec, dotProduct, Fin.sum_univ_two]
  · simp [mulVec, dotProduct, Fin.sum_univ_two]
    linear_combination (-(b ^ 2 * c₁ ^ 2) - c₁ ^ 2) * unit

/-- The weights `(a, b)`, `(1, b)`, `(1, 1)`, and `(a, b)` again from index `3` on. -/
noncomputable def weight (a b : ℝ) : ℕ → Fin 2 → ℝ
  | 1 => ![1, b]
  | 2 => ![1, 1]
  | _ => ![a, b]

/-- For `0 ≤ a`, `0 ≤ b`, and `a ^ 2 + b ^ 2 = 1`, the steps `steps a b k` with `k < 3` have
nonnegative entries and satisfy both comparison inequalities for `weight a b`, and
`weight a b 3 = weight a b 0`. -/
theorem weight_certificate {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (unit : a ^ 2 + b ^ 2 = 1) :
    (∀ k < 3, ∀ i j, 0 ≤ steps a b k i j) ∧
      (∀ k < 3, steps a b k *ᵥ weight a b k ≤ weight a b (k + 1)) ∧
      (∀ k < 3, (steps a b k)ᵀ *ᵥ weight a b (k + 1) ≤ weight a b k) ∧
      weight a b 3 = weight a b 0 := by
  obtain ⟨h0, h1, h2⟩ := steps_values a b
  have b1 : b ≤ 1 := by nlinarith
  have bb : b * b ≤ 1 := by nlinarith
  refine ⟨fun k hk i j => ?_, fun k hk i => ?_, fun k hk i => ?_, rfl⟩ <;>
    interval_cases k <;> fin_cases i <;> try fin_cases j
  all_goals norm_num [h0, h1, h2, weight, mulVec, dotProduct, Fin.sum_univ_two, ha, hb, bb]
  all_goals nlinarith

/-- With `a = -3/5` and `b = 4/5`, the constant weights `(1, 1)` satisfy both comparison
inequalities at every step, and the read `axis 0 + axis 1` has coefficients `(1, 1)` in the
first frame. The steps `0` and `1` have nonnegative entries, and step `2` has the single negative
entry `-3/5` at `(0, 0)`. For the input `axis 0 + axis 1` the absolute signed read exceeds the
norm of `∑ j, p 0 j • φ 0 j` times the root of twice the loss. -/
theorem nonneg_needed :
    let w := word (-3 / 5) (4 / 5) (by norm_num)
    let φ := chain (-3 / 5) (4 / 5)
    let A := steps (-3 / 5) (4 / 5)
    let p : ℕ → Fin 2 → ℝ := fun _ => ![1, 1]
    let g := axis 0 + axis 1
    (∀ k < w.length, A k *ᵥ p k ≤ p (k + 1)) ∧ (∀ k < w.length, (A k)ᵀ *ᵥ p (k + 1) ≤ p k) ∧
      p w.length = p 0 ∧ (∀ j, ⟪g, φ 0 j⟫_ℝ = p 0 j) ∧
      g ∈ Submodule.span ℝ (Set.range (φ 0)) ∧
      (∀ k < 2, ∀ i j, 0 ≤ A k i j) ∧ A 2 0 0 = -3 / 5 ∧
      (∀ i j, (i, j) ≠ (0, 0) → 0 ≤ A 2 i j) ∧
      ‖∑ j, p 0 j • φ 0 j‖ * Real.sqrt (2 * loss w g) < |⟪g, wordMap w g - g⟫_ℝ| := by
  intro w φ A p g
  obtain ⟨h0, h1, h2⟩ := steps_values (-3 / 5 : ℝ) (4 / 5)
  have length : w.length = 3 := rfl
  have frame : g = (1 : ℝ) • axis 0 + (1 : ℝ) • axis 1 := by simp [g]
  have combination : g = ∑ j, p 0 j • φ 0 j := by simp [g, p, φ, chain, Fin.sum_univ_two]
  refine ⟨fun k hk i => ?_, fun k hk i => ?_, rfl, fun j => ?_, ?_, fun k hk i j => ?_, ?_,
    fun i j hij => ?_, ?_⟩
  · rw [length] at hk
    interval_cases k <;> fin_cases i <;>
      simp [A, p, h0, h1, h2, mulVec, dotProduct, Fin.sum_univ_two] <;> norm_num
  · rw [length] at hk
    interval_cases k <;> fin_cases i <;>
      simp [A, p, h0, h1, h2, mulVec, dotProduct, Fin.sum_univ_two] <;> norm_num
  · fin_cases j <;> simp [g, p, φ, chain, inner_add_left, axis_inner]
  · rw [combination]
    exact Submodule.sum_mem _ fun j _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨j, rfl⟩)
  · interval_cases k <;> fin_cases i <;> fin_cases j <;> (simp only [A, h0, h1]; norm_num)
  · simp [A, h2]
  · change 0 ≤ steps (-3 / 5) (4 / 5) 2 i j
    rw [h2]
    fin_cases i <;> fin_cases j <;> first | exact absurd rfl hij | norm_num
  · obtain ⟨read, energy⟩ := word_coordinates (a := -3 / 5) (b := 4 / 5) (by norm_num) g 1 1
    rw [← frame] at read energy
    change ⟪g, wordMap w g - g⟫_ℝ = _ at read
    change 2 * loss w g = _ at energy
    rw [← combination, read, energy,
      ← Real.sqrt_sq (norm_nonneg g), ← real_inner_self_eq_norm_sq]
    simp only [g, inner_add_left, inner_add_right, axis_inner]
    apply root_lt <;> norm_num

private theorem norm_first_frame {a b : ℝ} (unit : a ^ 2 + b ^ 2 = 1) (q : Fin 2 → ℝ) :
    ‖∑ j, q j • chain a b 0 j‖ = Real.sqrt (q 0 ^ 2 + q 1 ^ 2) := by
  rw [← Real.sqrt_sq (norm_nonneg _), norm_combination_sq (chain_orthonormal unit 0),
    Fin.sum_univ_two]

private theorem mem_first_frame (a b c₀ c₁ : ℝ) :
    c₀ • axis 0 + c₁ • axis 1 ∈ Submodule.span ℝ (Set.range (chain a b 0)) := by
  have combination : c₀ • axis 0 + c₁ • axis 1 = ∑ j, ![c₀, c₁] j • chain a b 0 j := by
    simp [chain, Fin.sum_univ_two]
  rw [combination]
  exact Submodule.sum_mem _ fun j _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨j, rfl⟩)

/-- The weights `(4, 1)`, `(1, 1)`, `(1, 1)`, and `(4, 1)` again from index `3` on. -/
noncomputable def forwardWeight : ℕ → Fin 2 → ℝ
  | 1 => ![1, 1]
  | 2 => ![1, 1]
  | _ => ![4, 1]

/-- With `a = 3/5` and `b = 4/5`, the steps have nonnegative entries and satisfy the forward
inequality for `forwardWeight` at every step, `forwardWeight 3 = forwardWeight 0`, and the read
`4 • axis 0 + axis 1` has coefficients `(4, 1)` in the first frame. The backward inequality fails
at step `2`. For the input `axis 0 - axis 1` the absolute signed read exceeds the norm of
`∑ j, p 0 j • φ 0 j` times the root of twice the loss. -/
theorem backward_needed :
    let w := word (3 / 5) (4 / 5) (by norm_num)
    let φ := chain (3 / 5) (4 / 5)
    let A := steps (3 / 5) (4 / 5)
    let p := forwardWeight
    let g := (4 : ℝ) • axis 0 + axis 1
    let x := axis 0 - axis 1
    (∀ k < w.length, ∀ i j, 0 ≤ A k i j) ∧ (∀ k < w.length, A k *ᵥ p k ≤ p (k + 1)) ∧
      p w.length = p 0 ∧ (∀ j, ⟪g, φ 0 j⟫_ℝ = p 0 j) ∧
      x ∈ Submodule.span ℝ (Set.range (φ 0)) ∧ ¬ (A 2)ᵀ *ᵥ p 3 ≤ p 2 ∧
      ‖∑ j, p 0 j • φ 0 j‖ * Real.sqrt (2 * loss w x) < |⟪g, wordMap w x - x⟫_ℝ| := by
  intro w φ A p g x
  obtain ⟨h0, h1, h2⟩ := steps_values (3 / 5 : ℝ) (4 / 5)
  have length : w.length = 3 := rfl
  have frame : x = (1 : ℝ) • axis 0 + (-1 : ℝ) • axis 1 := by
    simp [x, sub_eq_add_neg]
  refine ⟨fun k hk => (weight_certificate (by norm_num) (by norm_num) (by norm_num)).1 k
    (length ▸ hk), fun k hk i => ?_, rfl, fun j => ?_, ?_, fun h => ?_, ?_⟩
  · rw [length] at hk
    interval_cases k <;> fin_cases i <;>
      simp [A, p, forwardWeight, h0, h1, h2, mulVec, dotProduct, Fin.sum_univ_two] <;> norm_num
  · fin_cases j <;> simp [g, p, forwardWeight, φ, chain, inner_add_left, real_inner_smul_left,
      axis_inner]
  · rw [frame]
    exact mem_first_frame _ _ _ _
  · have h' := h 0
    simp [A, p, forwardWeight, h2, mulVec, dotProduct, Fin.sum_univ_two] at h'
    norm_num at h'
  · obtain ⟨read, energy⟩ := word_coordinates (a := 3 / 5) (b := 4 / 5) (by norm_num) g 1 (-1)
    rw [← frame] at read energy
    change ⟪g, wordMap w x - x⟫_ℝ = _ at read
    change 2 * loss w x = _ at energy
    rw [read, energy, norm_first_frame (by norm_num)]
    simp only [g, p, forwardWeight, inner_add_left, real_inner_smul_left, axis_inner]
    apply root_lt <;> norm_num

/-- With `a = 3/5` and `b = 4/5`, the steps have nonnegative entries and satisfy both comparison
inequalities for `weight a b` at every step, and `weight a b 3 = weight a b 0`, which is
`(3/5, 4/5)` by definition. The read `slope a b` has coefficients `weight a b 0`, and every input
in the span of the first frame
has absolute signed read of `slope a b` at most the root of twice the loss. The read `axis 0`
has coefficients `(1, 0)`, which are not a multiple of `weight a b 0`. The norms of `axis 0` and of
`∑ j, weight a b 0 j • chain a b 0 j` are `1`, and for the input `3 • axis 0 - 4 • axis 1` the
absolute signed read of `axis 0` exceeds the norm of that sum times the root of twice the
loss. -/
theorem read_needed :
    let w := word (3 / 5) (4 / 5) (by norm_num)
    let φ := chain (3 / 5) (4 / 5)
    let A := steps (3 / 5) (4 / 5)
    let p := weight (3 / 5) (4 / 5)
    let x := (3 : ℝ) • axis 0 - (4 : ℝ) • axis 1
    (∀ k < w.length, ∀ i j, 0 ≤ A k i j) ∧ (∀ k < w.length, A k *ᵥ p k ≤ p (k + 1)) ∧
      (∀ k < w.length, (A k)ᵀ *ᵥ p (k + 1) ≤ p k) ∧ p w.length = p 0 ∧
      (∀ j, ⟪slope (3 / 5) (4 / 5), φ 0 j⟫_ℝ = p 0 j) ∧
      (∀ y ∈ Submodule.span ℝ (Set.range (φ 0)),
        |⟪slope (3 / 5) (4 / 5), wordMap w y - y⟫_ℝ| ≤ Real.sqrt (2 * loss w y)) ∧
      ¬ (∃ t : ℝ, ∀ j, ⟪axis 0, φ 0 j⟫_ℝ = t * p 0 j) ∧
      x ∈ Submodule.span ℝ (Set.range (φ 0)) ∧ ‖axis 0‖ = 1 ∧ ‖∑ j, p 0 j • φ 0 j‖ = 1 ∧
      ‖∑ j, p 0 j • φ 0 j‖ * Real.sqrt (2 * loss w x) < |⟪axis 0, wordMap w x - x⟫_ℝ| := by
  intro w φ A p x
  obtain ⟨-, orthonormal, closed, transport, -, -⟩ := word_frames (a := 3 / 5) (b := 4 / 5)
    (by norm_num)
  obtain ⟨nonneg, forward, backward, periodic⟩ :=
    weight_certificate (a := 3 / 5) (b := 4 / 5) (by norm_num) (by norm_num) (by norm_num)
  obtain ⟨s0, s1, -, -, -, -, -⟩ := slope_values (3 / 5) (4 / 5) 0 0
  have length : w.length = 3 := rfl
  have read : ∀ j, ⟪slope (3 / 5) (4 / 5), φ 0 j⟫_ℝ = p 0 j := by
    intro j
    fin_cases j <;> simp [φ, p, chain, weight, real_inner_comm, s0, s1]
  have unitNorm : ‖∑ j, p 0 j • φ 0 j‖ = 1 := by
    rw [norm_first_frame (by norm_num)]
    simp [p, weight]
    norm_num
  have frame : x = (3 : ℝ) • axis 0 + (-4 : ℝ) • axis 1 := by
    simp [x, sub_eq_add_neg]
  refine ⟨nonneg, forward, backward, periodic, read, fun y hy => ?_, ?_, ?_, norm_axis 0,
    unitNorm, ?_⟩
  · have bound := closed_read_le_of_order w φ A p (slope (3 / 5) (4 / 5)) y (orthonormal 0) closed
      transport nonneg forward backward periodic read hy
    rwa [unitNorm, one_mul] at bound
  · rintro ⟨t, ht⟩
    have e0 := ht 0
    have e1 := ht 1
    simp [φ, p, chain, weight, axis_inner] at e0 e1
    rw [e1] at e0
    norm_num at e0
  · rw [frame]
    exact mem_first_frame _ _ _ _
  · obtain ⟨read, energy⟩ := word_coordinates (a := 3 / 5) (b := 4 / 5) (by norm_num) (axis 0)
      3 (-4)
    rw [← frame] at read energy
    change ⟪axis 0, wordMap w x - x⟫_ℝ = _ at read
    change 2 * loss w x = _ at energy
    rw [read, energy, unitNorm, ← Real.sqrt_one]
    simp only [axis_inner]
    apply root_lt <;> norm_num

/-- For `0 ≤ a`, `0 ≤ b`, and `a ^ 2 + b ^ 2 = 1`, the steps have nonnegative entries and satisfy
both comparison inequalities for `weight a b` at every step, `weight a b 3 = weight a b 0`, the
read `slope a b` has coefficients `weight a b 0`, the norm of
`∑ j, weight a b 0 j • chain a b 0 j` is `1`, and the product of the steps is
`!![0, a * b; 0, b ^ 2]`. For the input `axis 0`, twice the loss is `1` and the absolute signed
read is `a` times the norm of that comparison field times the root of twice the loss. -/
theorem ratio_family {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (unit : a ^ 2 + b ^ 2 = 1) :
    let w := word a b unit
    let φ := chain a b
    let A := steps a b
    let p := weight a b
    (∀ k < w.length, ∀ i j, 0 ≤ A k i j) ∧ (∀ k < w.length, A k *ᵥ p k ≤ p (k + 1)) ∧
      (∀ k < w.length, (A k)ᵀ *ᵥ p (k + 1) ≤ p k) ∧ p w.length = p 0 ∧
      (∀ j, ⟪slope a b, φ 0 j⟫_ℝ = p 0 j) ∧ ‖∑ j, p 0 j • φ 0 j‖ = 1 ∧
      stepProduct A w.length = !![0, a * b; 0, b ^ 2] ∧ 2 * loss w (axis 0) = 1 ∧
      |⟪slope a b, wordMap w (axis 0) - axis 0⟫_ℝ| =
        a * (‖∑ j, p 0 j • φ 0 j‖ * Real.sqrt (2 * loss w (axis 0))) := by
  intro w φ A p
  obtain ⟨nonneg, forward, backward, periodic⟩ := weight_certificate ha hb unit
  obtain ⟨s0, s1, -, -, -, -, -⟩ := slope_values a b 0 0
  have unitNorm : ‖∑ j, p 0 j • φ 0 j‖ = 1 := by
    rw [norm_first_frame unit]
    simp [p, weight, unit]
  have frame : axis 0 = (1 : ℝ) • axis 0 + (0 : ℝ) • axis 1 := by simp
  obtain ⟨read, energy⟩ := word_coordinates unit (slope a b) 1 0
  rw [← frame] at read energy
  have energy' : 2 * loss w (axis 0) = 1 := by
    change 2 * loss (word a b unit) (axis 0) = 1
    rw [energy]
    ring
  refine ⟨nonneg, forward, backward, periodic, fun j => ?_, unitNorm, product_value a b, energy',
    ?_⟩
  · fin_cases j <;> simp [φ, p, chain, weight, real_inner_comm, s0, s1]
  · change |⟪slope a b, wordMap (word a b unit) (axis 0) - axis 0⟫_ℝ| = _
    rw [read, unitNorm, energy', Real.sqrt_one, real_inner_comm, s0, real_inner_comm, s1]
    simp [abs_of_nonneg ha]

/-- For `a = 1` and `b = 0` the product of the steps is zero, and for the input `axis 0` the
absolute signed read of `slope 1 0` equals the norm of `∑ j, weight 1 0 0 j • chain 1 0 0 j`
times the root of twice the loss. -/
theorem constant_attained :
    let w := word 1 0 (by norm_num)
    stepProduct (steps 1 0) w.length = 0 ∧
      |⟪slope 1 0, wordMap w (axis 0) - axis 0⟫_ℝ| =
        ‖∑ j, weight 1 0 0 j • chain 1 0 0 j‖ * Real.sqrt (2 * loss w (axis 0)) := by
  intro w
  obtain ⟨-, -, -, -, -, -, product, -, ratio⟩ :=
    ratio_family (a := 1) (b := 0) (by norm_num) le_rfl (by norm_num)
  refine ⟨?_, ?_⟩
  · rw [product]
    ext i j
    fin_cases i <;> fin_cases j <;> simp
  · rw [ratio, one_mul]

end Space

section Lines

@[simp] theorem norm_slope {a b : ℝ} (unit : a ^ 2 + b ^ 2 = 1) : ‖slope a b‖ = 1 := by
  have h := norm_slope_sq a b
  rw [unit] at h
  nlinarith [norm_nonneg (slope a b)]

theorem orthonormal_single {v : Space} (hv : ‖v‖ = 1) : Orthonormal ℝ ![v] := by
  rw [orthonormal_iff_ite]
  intro i j
  fin_cases i
  fin_cases j
  simp [hv]

/-- The projector onto the line through a unit vector `v`. -/
noncomputable def line (v : Space) (hv : ‖v‖ = 1) : Projection Space :=
  frameProjection ![v] (orthonormal_single hv)

theorem line_apply (v : Space) (hv : ‖v‖ = 1) (x : Space) : line v hv x = ⟪v, x⟫_ℝ • v := by
  simp [line, frameProjection_apply]

/-- The zero projector on `Space`. -/
noncomputable def vanish : Projection Space where
  toLinearMap := 0
  symmetric := fun _ _ => by simp
  idempotent := fun _ => rfl

/-- For unit vectors `v` and `u`, the static pair certificate from the line through `v` to the
line through `u`, relative to the zero projector, with read `e` and coefficient `c`, holds if
and only if `|⟪e, v⟫_ℝ - ⟪u, v⟫_ℝ * ⟪e, u⟫_ℝ| ≤ c * (1 - ⟪u, v⟫_ℝ ^ 2)`. -/
theorem pairCertificate_line_iff (v u e : Space) (hv : ‖v‖ = 1) (hu : ‖u‖ = 1) (c : ℝ) :
    PairCertificate (line v hv) (line u hu) vanish e c ↔
      |⟪e, v⟫_ℝ - ⟪u, v⟫_ℝ * ⟪e, u⟫_ℝ| ≤ c * (1 - ⟪u, v⟫_ℝ ^ 2) := by
  have vv : ⟪v, v⟫_ℝ = 1 := by rw [real_inner_self_eq_norm_sq, hv, one_pow]
  have uu : ⟪u, u⟫_ℝ = 1 := by rw [real_inner_self_eq_norm_sq, hu, one_pow]
  have residual (t : ℝ) : t • v - line u hu (t • v) = t • (v - ⟪u, v⟫_ℝ • u) := by
    rw [line_apply, real_inner_smul_right, smul_sub, smul_smul]
  have readOf (t : ℝ) : ⟪e, t • (v - ⟪u, v⟫_ℝ • u)⟫_ℝ =
      t * (⟪e, v⟫_ℝ - ⟪u, v⟫_ℝ * ⟪e, u⟫_ℝ) := by
    rw [real_inner_smul_right, inner_sub_right, real_inner_smul_right]
  have normOf (t : ℝ) : ‖t • (v - ⟪u, v⟫_ℝ • u)‖ ^ 2 = t ^ 2 * (1 - ⟪u, v⟫_ℝ ^ 2) := by
    rw [norm_smul, mul_pow, Real.norm_eq_abs, sq_abs, ← real_inner_self_eq_norm_sq,
      inner_sub_left, inner_sub_right, inner_sub_right, real_inner_smul_left,
      real_inner_smul_right, real_inner_smul_left, real_inner_smul_right, vv, uu,
      real_inner_comm v u]
    ring
  constructor
  · intro h
    have fixed : line v hv v = v := by rw [line_apply, vv, one_smul]
    have bound := h v fixed rfl
    have r := residual 1
    have r1 := readOf 1
    have n1 := normOf 1
    simp only [one_smul, one_mul, one_pow] at r r1 n1
    rw [r, r1, n1, hv, mul_one] at bound
    exact bound
  · intro h y hy _
    obtain ⟨t, rfl⟩ : ∃ t : ℝ, y = t • v := ⟨⟪v, y⟫_ℝ, by rw [← line_apply v hv, hy]⟩
    rw [residual, readOf, normOf, norm_smul, hv, mul_one, Real.norm_eq_abs, abs_mul]
    calc
      |t| * |⟪e, v⟫_ℝ - ⟪u, v⟫_ℝ * ⟪e, u⟫_ℝ| * |t| =
          t ^ 2 * |⟪e, v⟫_ℝ - ⟪u, v⟫_ℝ * ⟪e, u⟫_ℝ| := by
        rw [mul_comm, ← mul_assoc, abs_mul_abs_self, sq]
      _ ≤ t ^ 2 * (c * (1 - ⟪u, v⟫_ℝ ^ 2)) := mul_le_mul_of_nonneg_left h (sq_nonneg t)
      _ = c * (t ^ 2 * (1 - ⟪u, v⟫_ℝ ^ 2)) := by ring

/-- The frames `![axis 0]`, `![v₁]`, `![v₂]`, and `![axis 0]` again from index `3` on. -/
noncomputable def lineChain (v₁ v₂ : Space) : ℕ → Fin 1 → Space
  | 1 => ![v₁]
  | 2 => ![v₂]
  | _ => ![axis 0]

/-- The word of the projectors onto the lines through `v₁`, `v₂`, and `axis 0`. -/
noncomputable def lineWord (v₁ v₂ : Space) (h₁ : ‖v₁‖ = 1) (h₂ : ‖v₂‖ = 1) :
    List (Projection Space) :=
  [line v₁ h₁, line v₂ h₂, line (axis 0) (norm_axis 0)]

/-- For unit vectors `v₁` and `v₂` and `t = ⟪v₁, axis 0⟫_ℝ * ⟪v₂, v₁⟫_ℝ * ⟪axis 0, v₂⟫_ℝ`, the
signed read of `axis 0` from the input `axis 0` is `t - 1`, and twice the loss is `1 - t ^ 2`. -/
theorem lineWord_values (v₁ v₂ : Space) (h₁ : ‖v₁‖ = 1) (h₂ : ‖v₂‖ = 1) :
    let t := ⟪v₁, axis 0⟫_ℝ * ⟪v₂, v₁⟫_ℝ * ⟪axis 0, v₂⟫_ℝ
    ⟪axis 0, wordMap (lineWord v₁ v₂ h₁ h₂) (axis 0) - axis 0⟫_ℝ = t - 1 ∧
      2 * loss (lineWord v₁ v₂ h₁ h₂) (axis 0) = 1 - t ^ 2 := by
  intro t
  have image : wordMap (lineWord v₁ v₂ h₁ h₂) (axis 0) = t • axis 0 := by
    change line (axis 0) (norm_axis 0) (line v₂ h₂ (line v₁ h₁ (axis 0))) = _
    simp only [line_apply, real_inner_smul_right]
    rfl
  have a0 : ⟪axis 0, axis 0⟫_ℝ = 1 := by simp
  refine ⟨?_, ?_⟩
  · rw [image, inner_sub_right, real_inner_smul_right, a0]
    ring
  · rw [word_loss, image, norm_smul, norm_axis, Real.norm_eq_abs, mul_one, sq_abs, one_pow]

private theorem chain_three (v₁ v₂ v₃ v₄ : Space) (h₁ : ‖v₁‖ = 1) (h₂ : ‖v₂‖ = 1)
    (h₃ : ‖v₃‖ = 1) (h₄ : ‖v₄‖ = 1) (e : Space) (c : ℝ) :
    [line v₁ h₁, line v₂ h₂, line v₃ h₃, line v₄ h₄].IsChain
        (fun s t => PairCertificate s t vanish e c) ↔
      PairCertificate (line v₁ h₁) (line v₂ h₂) vanish e c ∧
        PairCertificate (line v₂ h₂) (line v₃ h₃) vanish e c ∧
        PairCertificate (line v₃ h₃) (line v₄ h₄) vanish e c := by
  simp only [List.isChain_cons_cons, List.isChain_singleton, and_true]

/-- Let `b = slope (4/5) (3/5)`, `c = slope (3/5) (4/5)`, and let `w` project onto the lines
through `b`, `c`, and `axis 0`. The cross Gram steps of the frames `lineChain b c` have
nonnegative entries and satisfy both comparison inequalities for the unit weight `![1]`, and every
input on the line through `axis 0` has absolute signed read of `axis 0` at most the root of twice
the loss. Only zero is fixed by every target. With the zero projector as common projector and read
`axis 0`, the least coefficient for which every consecutive pair of the line through `axis 0`
followed by `w` has the static pair certificate is `20/7`. -/
theorem order_beats_ledger :
    let b := slope (4 / 5) (3 / 5)
    let c := slope (3 / 5) (4 / 5)
    let w := lineWord b c (norm_slope (by norm_num)) (norm_slope (by norm_num))
    let base := line (axis 0) (norm_axis 0)
    let A := fun k => crossGram (lineChain b c (k + 1)) (lineChain b c k)
    (∀ k < w.length, ∀ i j, 0 ≤ A k i j) ∧ (∀ k < w.length, A k *ᵥ ![1] ≤ ![1]) ∧
      (∀ k < w.length, (A k)ᵀ *ᵥ ![1] ≤ ![1]) ∧
      (∀ x ∈ Submodule.span ℝ (Set.range ![axis 0]),
        |⟪axis 0, wordMap w x - x⟫_ℝ| ≤ Real.sqrt (2 * loss w x)) ∧
      (∀ y, (∀ q ∈ w, q y = y) → y = 0) ∧
      IsLeast {k : ℝ | (base :: w).IsChain (fun s t => PairCertificate s t vanish (axis 0) k)}
        (20 / 7) := by
  intro b c w base A
  obtain ⟨b0, b1, -, b0', -, -, bc⟩ := slope_values (4 / 5) (3 / 5) (3 / 5) (4 / 5)
  obtain ⟨c0, -, -, c0', -, -, -⟩ := slope_values (3 / 5) (4 / 5) 0 0
  have ab : ⟪axis 0, b⟫_ℝ = 4 / 5 := b0
  have ba : ⟪b, axis 0⟫_ℝ = 4 / 5 := b0'
  have a1b : ⟪axis 1, b⟫_ℝ = 3 / 5 := b1
  have ac : ⟪axis 0, c⟫_ℝ = 3 / 5 := c0
  have ca : ⟪c, axis 0⟫_ℝ = 3 / 5 := c0'
  have cb : ⟪c, b⟫_ℝ = 24 / 25 := by rw [real_inner_comm]; simp only [b, c, bc]; norm_num
  have a0 : ⟪axis 0, axis 0⟫_ℝ = 1 := by simp
  have length : w.length = 3 := rfl
  have nonneg : ∀ k < w.length, ∀ i j, 0 ≤ A k i j := fun k hk i j => by
    rw [length] at hk
    interval_cases k <;> fin_cases i <;> fin_cases j <;> simp [A, lineChain, ba, ac, cb] <;>
      norm_num
  have forward : ∀ k < w.length, A k *ᵥ ![1] ≤ ![1] := fun k hk i => by
    rw [length] at hk
    interval_cases k <;> fin_cases i <;> simp [A, lineChain, ba, ac, cb, mulVec, dotProduct] <;>
      norm_num
  have backward : ∀ k < w.length, (A k)ᵀ *ᵥ ![1] ≤ ![1] := fun k hk i => by
    rw [length] at hk
    interval_cases k <;> fin_cases i <;> simp [A, lineChain, ba, ac, cb, mulVec, dotProduct] <;>
      norm_num
  refine ⟨nonneg, forward, backward, fun x hx => ?_, fun y hy => ?_, ⟨?_, fun k hk => ?_⟩⟩
  · have bound := closed_read_le_of_order w (lineChain b c) A (fun _ => ![1]) (axis 0) x
      (orthonormal_single (norm_axis 0)) rfl
      (fun k hk j => by
        rw [length] at hk
        interval_cases k <;> rfl)
      nonneg forward backward rfl (fun j => by fin_cases j; simp [lineChain]) hx
    simpa [lineChain] using bound
  · have fixedA : base y = y := hy _ (by simp [w, lineWord, base])
    have fixedB : line b (norm_slope (by norm_num)) y = y := hy _ (by simp [w, lineWord])
    rw [line_apply] at fixedA
    rw [← fixedA, line_apply, real_inner_smul_right, ba] at fixedB
    have coordinate := congrArg (fun z => ⟪axis 1, z⟫_ℝ) fixedB
    simp only [real_inner_smul_right, a1b, axis_inner] at coordinate
    norm_num at coordinate
    rw [← fixedA, coordinate, zero_smul]
  · change [base, line b _, line c _, line (axis 0) _].IsChain _
    rw [chain_three, pairCertificate_line_iff, pairCertificate_line_iff,
      pairCertificate_line_iff]
    simp only [a0, ab, ba, ac, cb]
    norm_num
  · change [base, line b _, line c _, line (axis 0) _].IsChain _ at hk
    rw [chain_three, pairCertificate_line_iff, pairCertificate_line_iff,
      pairCertificate_line_iff] at hk
    obtain ⟨-, second, -⟩ := hk
    simp only [ab, ac, cb] at second
    norm_num at second
    linarith

/-- Let `b = slope (3/5) (4/5)`, `c = slope (-3/5) (4/5)`, and let `w` project onto the lines
through `b`, `c`, and `axis 0`. With the zero projector as common projector and read `axis 0`,
the least coefficient for which every consecutive pair of the line through `axis 0` followed by
`w` has the static pair certificate is `1`, and every input on the line through `axis 0` has
absolute signed read of `axis 0` at most `2` times the root of twice the loss. For the input
`axis 0` the absolute signed read exceeds the root of twice the loss. No finite index type,
frames `φ`, steps `A`, and weights `p` satisfy the hypotheses of `closed_read_le_of_order` for
`w` with read `axis 0` and with `axis 0` in the span of `φ 0`. -/
theorem ledger_without_order.{u} :
    let b := slope (3 / 5) (4 / 5)
    let c := slope (-3 / 5) (4 / 5)
    let w := lineWord b c (norm_slope (by norm_num)) (norm_slope (by norm_num))
    let base := line (axis 0) (norm_axis 0)
    IsLeast {k : ℝ | (base :: w).IsChain (fun s t => PairCertificate s t vanish (axis 0) k)} 1 ∧
      (∀ v, base v = v → |⟪axis 0, wordMap w v - v⟫_ℝ| ≤ 2 * 1 * Real.sqrt (2 * loss w v)) ∧
      Real.sqrt (2 * loss w (axis 0)) < |⟪axis 0, wordMap w (axis 0) - axis 0⟫_ℝ| ∧
      ∀ (ι : Type u) [Fintype ι] [DecidableEq ι] (φ : ℕ → ι → Space) (A : ℕ → Matrix ι ι ℝ)
        (p : ℕ → ι → ℝ), Orthonormal ℝ (φ 0) → φ w.length = φ 0 →
        (∀ k (hk : k < w.length) j, w[k] (φ k j) = ∑ i, A k i j • φ (k + 1) i) →
        (∀ k < w.length, ∀ i j, 0 ≤ A k i j) → (∀ k < w.length, A k *ᵥ p k ≤ p (k + 1)) →
        (∀ k < w.length, (A k)ᵀ *ᵥ p (k + 1) ≤ p k) → p w.length = p 0 →
        (∀ j, ⟪axis 0, φ 0 j⟫_ℝ = p 0 j) → axis 0 ∈ Submodule.span ℝ (Set.range (φ 0)) →
        False := by
  intro b c w base
  obtain ⟨b0, -, -, b0', -, -, bc⟩ := slope_values (3 / 5) (4 / 5) (-3 / 5) (4 / 5)
  obtain ⟨c0, -, -, c0', -, -, -⟩ := slope_values (-3 / 5) (4 / 5) 0 0
  have ab : ⟪axis 0, b⟫_ℝ = 3 / 5 := b0
  have ba : ⟪b, axis 0⟫_ℝ = 3 / 5 := b0'
  have ac : ⟪axis 0, c⟫_ℝ = -3 / 5 := c0
  have ca : ⟪c, axis 0⟫_ℝ = -3 / 5 := c0'
  have cb : ⟪c, b⟫_ℝ = 7 / 25 := by rw [real_inner_comm]; simp only [b, c, bc]; norm_num
  have a0 : ⟪axis 0, axis 0⟫_ℝ = 1 := by simp
  have pairs : (base :: w).IsChain (fun s t => PairCertificate s t vanish (axis 0) 1) := by
    change [base, line b _, line c _, line (axis 0) _].IsChain _
    rw [chain_three, pairCertificate_line_iff, pairCertificate_line_iff,
      pairCertificate_line_iff]
    simp only [a0, ab, ba, ac, cb]
    norm_num
  obtain ⟨read, energy⟩ := lineWord_values b c (norm_slope (by norm_num))
    (norm_slope (by norm_num))
  simp only [ba, cb, ac] at read energy
  have strict : Real.sqrt (2 * loss w (axis 0)) < |⟪axis 0, wordMap w (axis 0) - axis 0⟫_ℝ| := by
    change Real.sqrt (2 * loss (lineWord b c _ _) (axis 0)) <
      |⟪axis 0, wordMap (lineWord b c _ _) (axis 0) - axis 0⟫_ℝ|
    rw [read, energy, ← one_mul (Real.sqrt _), ← Real.sqrt_one]
    apply root_lt <;> norm_num
  refine ⟨⟨pairs, fun k hk => ?_⟩, fun v hv => ?_, strict, ?_⟩
  · change [base, line b _, line c _, line (axis 0) _].IsChain _ at hk
    rw [chain_three, pairCertificate_line_iff, pairCertificate_line_iff,
      pairCertificate_line_iff] at hk
    obtain ⟨first, -, -⟩ := hk
    simp only [a0, ab, ba] at first
    norm_num at first
    linarith
  · have baseRead : base (axis 0) - 0 = axis 0 := by
      rw [sub_zero, line_apply, a0, one_smul]
    refine closed_read_le_of_pairs base vanish w (axis 0) 0 v 1 zero_le_one hv
      (base.idempotent _) (fun q _ => map_zero _) (fun y => map_zero _)
      (fun q _ y => map_zero _) ?_
    rw [baseRead]
    exact pairs
  · intro ι _ _ φ A p orthonormal closed transport nonneg forward backward periodic readP start
    have bound := closed_read_le_of_order w φ A p (axis 0) (axis 0) orthonormal closed transport
      nonneg forward backward periodic readP start
    have bessel : ‖∑ j, p 0 j • φ 0 j‖ ≤ 1 := by
      have sq : ‖∑ j, p 0 j • φ 0 j‖ ^ 2 ≤ 1 := by
        rw [norm_combination_sq orthonormal]
        have h := orthonormal.sum_inner_products_le (x := axis 0) (s := Finset.univ)
        simp only [norm_axis, one_pow, Real.norm_eq_abs, sq_abs] at h
        refine le_of_eq_of_le (Finset.sum_congr rfl fun j _ => ?_) h
        rw [← readP, real_inner_comm]
      nlinarith [norm_nonneg (∑ j, p 0 j • φ 0 j)]
    have weaker := bound.trans (mul_le_of_le_one_left (Real.sqrt_nonneg _) bessel)
    exact absurd weaker (not_le.mpr strict)

/-- With `a = 3/5` and `b = 4/5`, only zero is fixed by every target of `word a b`. For every
real `k`, the pair of the projector onto the span of `chain a b 0` and the first target of
`word a b` does not have the static pair certificate relative to the zero projector with read
`slope a b` and coefficient `k`. -/
theorem no_static_coefficient :
    let w := word (3 / 5) (4 / 5) (by norm_num)
    (∀ y, (∀ q ∈ w, q y = y) → y = 0) ∧
      ∀ k : ℝ, ¬ PairCertificate (frameProjection (chain (3 / 5) (4 / 5) 0)
        (chain_orthonormal (by norm_num) 0)) (frameProjection (chain (3 / 5) (4 / 5) 1)
        (chain_orthonormal (by norm_num) 1)) vanish (slope (3 / 5) (4 / 5)) k := by
  intro w
  obtain ⟨s0, s1, s2, t0, t1, t2, -⟩ := slope_values (3 / 5) (4 / 5) 0 0
  have project (k : ℕ) (y : Space) :
      frameProjection (chain (3 / 5) (4 / 5) k) (chain_orthonormal (by norm_num) k) y =
        ⟪chain (3 / 5) (4 / 5) k 0, y⟫_ℝ • chain (3 / 5) (4 / 5) k 0 +
          ⟪chain (3 / 5) (4 / 5) k 1, y⟫_ℝ • chain (3 / 5) (4 / 5) k 1 := by
    rw [frameProjection_apply, Fin.sum_univ_two]
  refine ⟨fun y hy => ?_, fun k certificate => ?_⟩
  · have fixed0 := hy _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))
    have fixed1 := hy _ List.mem_cons_self
    have fixed2 := hy _ (List.mem_cons_of_mem _ List.mem_cons_self)
    change frameProjection (chain (3 / 5) (4 / 5) 3) _ y = y at fixed0
    change frameProjection (chain (3 / 5) (4 / 5) 1) _ y = y at fixed1
    change frameProjection (chain (3 / 5) (4 / 5) 2) _ y = y at fixed2
    rw [project] at fixed0 fixed1 fixed2
    simp only [chain, Matrix.cons_val_zero, Matrix.cons_val_one] at fixed0 fixed1 fixed2
    have y0 : ⟪axis 0, y⟫_ℝ = 0 := by
      have h := congrArg (fun z => ⟪axis 0, z⟫_ℝ) fixed1
      simp [inner_add_right, real_inner_smul_right, axis_inner] at h
      linarith
    have y2 : ⟪axis 2, y⟫_ℝ = 0 := by
      have h := congrArg (fun z => ⟪axis 2, z⟫_ℝ) fixed0
      simp [inner_add_right, real_inner_smul_right, axis_inner] at h
      linarith
    have slopeRead : ⟪slope (3 / 5) (4 / 5), y⟫_ℝ = 4 / 5 * ⟪axis 1, y⟫_ℝ := by
      rw [slope, inner_add_left, real_inner_smul_left, real_inner_smul_left, y0]
      ring
    have y1 : ⟪axis 1, y⟫_ℝ = 0 := by
      have h := congrArg (fun z => ⟪axis 0, z⟫_ℝ) fixed2
      simp [real_inner_smul_right, s0, y2, slopeRead] at h
      linarith
    rw [← fixed0, y0, y1, zero_smul, zero_smul, add_zero]
  · obtain ⟨ε, ε0, small⟩ : ∃ ε : ℝ, 0 < ε ∧ k * ε ≤ 1 / 2 := by
      rcases le_or_gt k 0 with hk | hk
      · exact ⟨1, one_pos, by linarith⟩
      · exact ⟨1 / (2 * k), by positivity, by field_simp; norm_num⟩
    set y : Space := ε • axis 0 + axis 1 with hy
    have source : frameProjection (chain (3 / 5) (4 / 5) 0) (chain_orthonormal (by norm_num) 0)
        y = y := by
      rw [project, hy]
      simp [chain, inner_add_right, real_inner_smul_right, axis_inner]
    have residual : y - frameProjection (chain (3 / 5) (4 / 5) 1)
        (chain_orthonormal (by norm_num) 1) y = ε • axis 0 := by
      rw [project, hy]
      simp [chain, inner_add_right, real_inner_smul_right, axis_inner]
    have bound := certificate y source rfl
    rw [residual, real_inner_smul_right, t0, norm_smul, norm_axis, mul_one,
      Real.norm_eq_abs, abs_of_pos ε0] at bound
    have large : 1 ≤ ‖y‖ := by
      have square : ‖y‖ ^ 2 = ε ^ 2 + 1 := by
        rw [hy, norm_add_sq_real, norm_smul, norm_axis, real_inner_smul_left, axis_inner,
          norm_axis, Real.norm_eq_abs, abs_of_pos ε0]
        norm_num
      nlinarith [norm_nonneg y]
    rw [abs_of_pos (by positivity)] at bound
    nlinarith [mul_le_mul_of_nonneg_left small ε0.le]

end Lines

end Max.RemeshingProjectionOrderControls

/-- info: 'Max.RemeshingProjectionOrderControls.weights_or_contraction_needed' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.RemeshingProjectionOrderControls.weights_or_contraction_needed

/-- info: 'Max.RemeshingProjectionOrderControls.nonneg_needed' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.RemeshingProjectionOrderControls.nonneg_needed

/-- info: 'Max.RemeshingProjectionOrderControls.backward_needed' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.RemeshingProjectionOrderControls.backward_needed

/-- info: 'Max.RemeshingProjectionOrderControls.read_needed' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.RemeshingProjectionOrderControls.read_needed

/-- info: 'Max.RemeshingProjectionOrderControls.ratio_family' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.RemeshingProjectionOrderControls.ratio_family

/-- info: 'Max.RemeshingProjectionOrderControls.constant_attained' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.RemeshingProjectionOrderControls.constant_attained

/-- info: 'Max.RemeshingProjectionOrderControls.order_beats_ledger' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.RemeshingProjectionOrderControls.order_beats_ledger

/-- info: 'Max.RemeshingProjectionOrderControls.no_static_coefficient' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.RemeshingProjectionOrderControls.no_static_coefficient

/-- info: 'Max.RemeshingProjectionOrderControls.ledger_without_order' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.RemeshingProjectionOrderControls.ledger_without_order

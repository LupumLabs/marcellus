import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Order.Interval.Finset.Nat
import Navier.PairedSecant.Window

/-!
# Variation created by one ideal secant

On the uniform mesh let the two incoming densities alternate with amplitudes
`2/5` and `3/5`. Their cellwise mean deviation alternates between `±1/2`.
Both states have mass one at even widths and satisfy the density-tube bounds.
For a full window `s = h` and `λ = 1/20`, each interior secant row therefore
has equal off-diagonal entries. For every `N = 32k` with `k > 0`, the uniform
terminal hat row has variation `3h/32` on `[1/8, 1/4]`. After multiplication
by the actual window matrix its variation on that band is at least `1/20480`.

The construction concerns locally admitted incoming states. Reachability of
these states from the benchmark initial polynomial is a separate condition.
-/

namespace Navier.PairedSecant.AdjointRoughness

set_option autoImplicit false
set_option warningAsError true

open FluxSecant (shape)
open Matrix
open scoped BigOperators

noncomputable section

/-- Uniform cell width and full-window duration. -/
def width (N : ℕ) : ℝ := 1 / (N : ℝ)

/-- Position of node `i` of the uniform mesh. -/
def node (N i : ℕ) : ℝ := i * width N

private theorem width_pos {N : ℕ} (hN : 0 < N) : 0 < width N := by
  unfold width
  positivity

private theorem node_nonneg (N i : ℕ) : 0 ≤ node N i := by
  unfold node width
  positivity

private theorem node_le_one {N i : ℕ} (hN : 0 < N) (hi : i ≤ N) : node N i ≤ 1 := by
  unfold node width
  rw [← div_eq_mul_one_div]
  exact (div_le_one (by exact_mod_cast hN)).2 (by exact_mod_cast hi)

/-- A cell density with mean one on each consecutive even/odd pair. -/
def density (amplitude : ℝ) (j : ℕ) : ℝ :=
  1 + if j % 2 = 0 then amplitude else -amplitude

/-- Mean of the two incoming density deviations used in the ideal secant. -/
def meanDeviation (j : ℕ) : ℝ :=
  ((density (2 / 5) j - 1) + (density (3 / 5) j - 1)) / 2

theorem meanDeviation_eq (j : ℕ) :
    meanDeviation j = if j % 2 = 0 then 1 / 2 else -(1 / 2) := by
  by_cases hj : j % 2 = 0 <;> norm_num [meanDeviation, density, hj]

theorem density_admitted (j : ℕ) :
    0 < density (2 / 5) j ∧ 0 < density (3 / 5) j ∧
      |density (2 / 5) j - 1| ≤ 24 / 25 ∧ |density (3 / 5) j - 1| ≤ 24 / 25 ∧
      density (2 / 5) j ≠ density (3 / 5) j := by
  by_cases hj : j % 2 = 0 <;> norm_num [density, hj]

private theorem density_sum_pairs (a : ℝ) (k : ℕ) :
    ∑ j ∈ Finset.range (2 * k), density a j = 2 * (k : ℝ) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Nat.mul_succ, Finset.sum_range_succ, Finset.sum_range_succ, ih]
    have even : (2 * k) % 2 = 0 := by omega
    have odd : (2 * k + 1) % 2 ≠ 0 := by omega
    simp only [density, even, odd, if_true, if_false, Nat.cast_succ]
    ring

theorem density_mass_one (a : ℝ) {k : ℕ} (hk : 0 < k) :
    width (2 * k) * ∑ j ∈ Finset.range (2 * k), density a j = 1 := by
  rw [density_sum_pairs]
  unfold width
  push_cast
  have hk' : (k : ℝ) ≠ 0 := by positivity
  field_simp

/-- The two local states can be supplied as nodal primitives of their cell masses. -/
def primitive (a : ℝ) (N i : ℕ) : ℝ :=
  width N * ∑ j ∈ Finset.range i, density a j

theorem primitive_endpoints (a : ℝ) {k : ℕ} (hk : 0 < k) :
    primitive a (2 * k) 0 = 0 ∧ primitive a (2 * k) (2 * k) = 1 :=
  ⟨by simp [primitive], density_mass_one a hk⟩

theorem primitive_density (a : ℝ) {N : ℕ} (hN : 0 < N) (j : ℕ) :
    (primitive a N (j + 1) - primitive a N j) / width N = density a j := by
  apply (div_eq_iff (width_pos hN).ne').2
  simp only [primitive, Finset.sum_range_succ]
  ring

/-- Common interior off-diagonal entry, evaluated from the right cell. At
either endpoint it vanishes, giving the identity row. -/
def offDiagonal (N i : ℕ) : ℝ :=
  if 0 < i ∧ i < N then (1 / 20) * (1 / 4 - shape (node N i) * meanDeviation i) else 0

/-- These are the left and right secants of the report, with `s = dL = dR = h`. -/
theorem offDiagonal_secants {N i : ℕ} (hi : 0 < i) (hiN : i < N) :
    offDiagonal N i =
        (width N / width N) * (1 / 20) * (1 / 4 + shape (node N i) * meanDeviation (i - 1)) ∧
      offDiagonal N i =
        (width N / width N) * (1 / 20) * (1 / 4 - shape (node N i) * meanDeviation i) := by
  have hw := (width_pos (hi.trans hiN)).ne'
  have opposite : meanDeviation (i - 1) = -meanDeviation i := by
    rw [meanDeviation_eq, meanDeviation_eq]
    by_cases he : i % 2 = 0
    · have ho : (i - 1) % 2 ≠ 0 := by omega
      simp [he, ho]
    · have hprev : (i - 1) % 2 = 0 := by omega
      simp [he, hprev]
  simp [offDiagonal, hi, hiN, hw, opposite, sub_eq_add_neg]

/-- A registered uniform interior face. -/
def uniformFace {N i : ℕ} (hi : 0 < i) (hiN : i < N) : FluxSecant.Face where
  position := node N i
  leftWidth := width N
  rightWidth := width N
  position_nonneg := node_nonneg N i
  position_le_one := node_le_one (hi.trans hiN) hiN.le
  leftWidth_pos := width_pos (hi.trans hiN)
  rightWidth_pos := width_pos (hi.trans hiN)

/-- The three adjacent values of the same cumulative-mass primitive. -/
def incomingStencil (a : ℝ) (N i : ℕ) : FluxSecant.Stencil :=
  ⟨primitive a N (i - 1), primitive a N i, primitive a N (i + 1)⟩

private theorem stencil_left_density (a : ℝ) {N i : ℕ} (hi : 0 < i) (hiN : i < N) :
    FluxSecant.leftDensity (uniformFace hi hiN) (incomingStencil a N i) = density a (i - 1) := by
  obtain ⟨j, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hi.ne'
  exact primitive_density a (hi.trans hiN) j

private theorem stencil_right_density (a : ℝ) {N i : ℕ} (hi : 0 < i) (hiN : i < N) :
    FluxSecant.rightDensity (uniformFace hi hiN) (incomingStencil a N i) = density a i :=
  primitive_density a (hi.trans hiN) i

theorem stencils_in_tube {N i : ℕ} (hi : 0 < i) (hiN : i < N) :
    FluxSecant.InTube (uniformFace hi hiN) (incomingStencil (2 / 5) N i) ∧
      FluxSecant.InTube (uniformFace hi hiN) (incomingStencil (3 / 5) N i) := by
  have admitted (a : ℝ) (tube : ∀ j, |density a j - 1| ≤ 24 / 25) :
      FluxSecant.InTube (uniformFace hi hiN) (incomingStencil a N i) := by
    rw [FluxSecant.InTube, stencil_left_density, stencil_right_density]
    exact ⟨(tube _).trans (by norm_num), (tube _).trans (by norm_num)⟩
  exact ⟨admitted _ (fun j => (density_admitted j).2.2.1),
    admitted _ (fun j => (density_admitted j).2.2.2.1)⟩

/-- The ideal-flux secant weights of the actual two primitive stencils agree
with the two equal entries used throughout the counterexample. -/
theorem ideal_weights {N i : ℕ} (hi : 0 < i) (hiN : i < N) :
    FluxSecant.leftWeight (uniformFace hi hiN) (1 / 20) (width N)
        (incomingStencil (2 / 5) N i) (incomingStencil (3 / 5) N i) = offDiagonal N i ∧
      FluxSecant.rightWeight (uniformFace hi hiN) (1 / 20) (width N)
        (incomingStencil (2 / 5) N i) (incomingStencil (3 / 5) N i) = offDiagonal N i := by
  obtain ⟨left, right⟩ := offDiagonal_secants hi hiN
  constructor
  · unfold FluxSecant.leftWeight
    rw [stencil_left_density, stencil_left_density]
    exact left.symm
  · unfold FluxSecant.rightWeight
    rw [stencil_right_density, stencil_right_density]
    exact right.symm

theorem offDiagonal_bounds (N i : ℕ) :
    0 ≤ offDiagonal N i ∧ 2 * offDiagonal N i ≤ 1 / 32 := by
  unfold offDiagonal
  split_ifs with h
  · have hq : 0 ≤ shape (node N i) := FluxSecant.shape_nonneg (uniformFace h.1 h.2)
    have hq' := FluxSecant.shape_le (node N i)
    rw [meanDeviation_eq]
    split_ifs <;> constructor <;> linarith
  · norm_num

/-- An evolution row on the nodes indexed by `range (N + 1)`. -/
def secant (N i j : ℕ) : ℝ :=
  (if i + 1 = j then offDiagonal N i else 0) +
  (if i = j then 1 - 2 * offDiagonal N i else 0) +
  (if j + 1 = i then offDiagonal N i else 0)

theorem secant_endpoints (N j : ℕ) :
    secant N 0 j = (if 0 = j then 1 else 0) ∧
      secant N N j = (if N = j then 1 else 0) := by
  simp [secant, offDiagonal]

theorem secant_nonnegative (N i j : ℕ) : 0 ≤ secant N i j := by
  obtain ⟨hoff, hcenter⟩ := offDiagonal_bounds N i
  unfold secant
  split_ifs <;> linarith

theorem secant_support {N i j : ℕ} (far : i + 1 < j ∨ j + 1 < i) : secant N i j = 0 := by
  have h₁ : i + 1 ≠ j := by omega
  have h₂ : i ≠ j := by omega
  have h₃ : j + 1 ≠ i := by omega
  simp [secant, h₁, h₂, h₃]

theorem secant_row_sum {N i : ℕ} (hi : i ≤ N) :
    ∑ j ∈ Finset.range (N + 1), secant N i j = 1 := by
  by_cases hzero : i = 0
  · subst i
    simp [(secant_endpoints N _).1]
  by_cases hlast : i = N
  · subst i
    simp [(secant_endpoints N _).2]
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hzero
  have hk : k < N + 1 := by omega
  have hk₁ : k + 1 < N + 1 := by omega
  have hk₂ : k + 2 < N + 1 := by omega
  simp [secant, Finset.sum_add_distrib, Nat.succ_eq_add_one, Finset.mem_range, hk, hk₁, hk₂]
  ring

private theorem secant_row_action {N i : ℕ} (hi : i + 2 ≤ N) (f : ℕ → ℝ) :
    ∑ j ∈ Finset.range (N + 1), secant N (i + 1) j * f j =
      offDiagonal N (i + 1) * f (i + 2) + (1 - 2 * offDiagonal N (i + 1)) * f (i + 1) +
        offDiagonal N (i + 1) * f i := by
  have h₀ : i < N + 1 := by omega
  have h₁ : i + 1 < N + 1 := by omega
  have h₂ : i + 2 < N + 1 := by omega
  simp [secant, add_mul, ite_mul, Finset.sum_add_distrib, Finset.mem_range, h₀, h₁, h₂]

/-- The backward one-row displacement has zero mean and second moment at most
`h²/32`. Both moments use the same finite matrix as the variation lower bound. -/
theorem secant_row_moments {N i : ℕ} (hi : i ≤ N) :
    (∑ j ∈ Finset.range (N + 1), secant N i j * (node N j - node N i)) = 0 ∧
      (∑ j ∈ Finset.range (N + 1), secant N i j * (node N j - node N i) ^ 2) ≤ width N ^ 2 / 32 := by
  by_cases hzero : i = 0
  · subst i
    simp [(secant_endpoints N _).1, ite_mul]
    positivity
  by_cases hlast : i = N
  · subst i
    simp [(secant_endpoints N _).2, ite_mul]
    positivity
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hzero
  have hnext : k + 2 ≤ N := by omega
  rw [secant_row_action hnext, secant_row_action hnext]
  have hright : node N (k + 2) - node N (k + 1) = width N := by
    unfold node
    push_cast
    ring
  have hleft : node N k - node N (k + 1) = -width N := by
    unfold node
    push_cast
    ring
  simp only [hright, hleft, sub_self, mul_zero, add_zero, ne_eq, OfNat.ofNat_ne_zero,
    not_false_eq_true, zero_pow, neg_sq]
  constructor
  · ring
  · linarith only [mul_le_mul_of_nonneg_right (offDiagonal_bounds N (k + 1)).2 (sq_nonneg (width N))]

private def indexedFace {N : ℕ} (i : Fin (N + 1)) (hi : 0 < i.val ∧ i.val < N) :
    Window.InteriorFace (Fin (N + 1)) where
  geometry := uniformFace hi.1 hi.2
  left := ⟨i.val - 1, by omega⟩
  right := ⟨i.val + 1, by omega⟩

/-- The actual grid passed to the frozen-window constructor. -/
def uniformMesh (N : ℕ) (i : Fin (N + 1)) : Option (Window.InteriorFace (Fin (N + 1))) :=
  if hi : 0 < i.val ∧ i.val < N then some (indexedFace i hi) else none

/-- The full-window ideal secant at `λ = 1/20`, built from the two primitives. -/
def windowMatrix (N : ℕ) : Matrix (Fin (N + 1)) (Fin (N + 1)) ℝ :=
  Window.secantMatrix (uniformMesh N) (1 / 20) (width N)
    (fun i => primitive (2 / 5) N i.val) (fun i => primitive (3 / 5) N i.val)

theorem windowMatrix_eq (N : ℕ) (i j : Fin (N + 1)) :
    windowMatrix N i j = secant N i.val j.val := by
  have same : j = i ↔ i.val = j.val := by rw [Fin.ext_iff]; exact eq_comm
  by_cases inside : 0 < i.val ∧ i.val < N
  · let face := indexedFace i inside
    have mesh : uniformMesh N i = some face := dif_pos inside
    let left := FluxSecant.leftWeight face.geometry (1 / 20) (width N)
      (incomingStencil (2 / 5) N i.val) (incomingStencil (3 / 5) N i.val)
    let right := FluxSecant.rightWeight face.geometry (1 / 20) (width N)
      (incomingStencil (2 / 5) N i.val) (incomingStencil (3 / 5) N i.val)
    have weights : left = offDiagonal N i.val ∧ right = offDiagonal N i.val :=
      ideal_weights inside.1 inside.2
    have prev : j = face.left ↔ j.val + 1 = i.val := by
      rw [Fin.ext_iff]
      change j.val = i.val - 1 ↔ _
      omega
    have next : j = face.right ↔ i.val + 1 = j.val := by
      rw [Fin.ext_iff]
      exact eq_comm
    rw [windowMatrix, Window.secantMatrix, mesh]
    change (if j = face.left then left else 0) + (if j = i then 1 - left - right else 0) +
      (if j = face.right then right else 0) = _
    rw [weights.1, weights.2]
    simp only [secant, prev, same, next]
    have center : 1 - offDiagonal N i.val - offDiagonal N i.val =
        1 - 2 * offDiagonal N i.val := by ring
    rw [center]
    ac_rfl
  · have mesh : uniformMesh N i = none := dif_neg inside
    rw [windowMatrix, Window.secantMatrix, mesh]
    change (if j = i then 1 else 0) = _
    simp only [same]
    have endpoint : i.val = 0 ∨ i.val = N := by omega
    obtain h | h := endpoint
    · rw [h, (secant_endpoints N j.val).1]
    · rw [h, (secant_endpoints N j.val).2]

theorem windowMatrix_stochastic (N : ℕ) : Transport.RowStochastic (windowMatrix N) := by
  constructor
  · intro i j
    rw [windowMatrix_eq]
    exact secant_nonnegative N i.val j.val
  · intro i
    simp only [windowMatrix_eq]
    rw [Fin.sum_univ_eq_sum_range]
    exact secant_row_sum (Nat.le_of_lt_succ i.isLt)

/-- Signed test function, including the observation factor `1/16`. -/
def profile (x : ℝ) : ℝ := (12 * x - 6) / 16

/-- Uniform terminal hat integral, including the two one-sided endpoint hats. -/
def terminalHat (N i : ℕ) : ℝ :=
  if i = 0 then (2 * width N ^ 2 - 3 * width N) / 16
  else if i = N then (3 * width N - 2 * width N ^ 2) / 16
  else width N * profile (node N i)

/-- The finite terminal row times the actual window secant, extended by zero
outside the grid so that adjacent natural indices can be used in the band sum. -/
def adjoint (N j : ℕ) : ℝ :=
  if hj : j ≤ N then
    ((fun i : Fin (N + 1) => terminalHat N i.val) ᵥ* windowMatrix N) ⟨j, Nat.lt_succ_of_le hj⟩
  else 0

/-- The same row is the transport pullback through the full uniform window
for every residual array supplied to that window. -/
theorem adjoint_eq_window (N : ℕ) (j : Fin (N + 1)) (residual : Fin (N + 1) → ℝ) :
    adjoint N j.val = Transport.adjoint
      [Window.evolution (uniformMesh N) (1 / 20) (width N)
        (fun i => primitive (2 / 5) N i.val) (fun i => primitive (3 / 5) N i.val) residual]
      (fun i => terminalHat N i.val) j := by
  rw [adjoint, dif_pos (Nat.le_of_lt_succ j.isLt)]
  rfl

theorem adjoint_sum {N j : ℕ} (hj : j ≤ N) :
    adjoint N j = ∑ i ∈ Finset.range (N + 1), terminalHat N i * secant N i j := by
  simp only [adjoint, dif_pos hj, Matrix.vecMul, dotProduct, windowMatrix_eq]
  exact Fin.sum_univ_eq_sum_range (fun i => terminalHat N i * secant N i j) (N + 1)

theorem adjoint_three {N j : ℕ} (hj : j + 2 ≤ N) :
    adjoint N (j + 1) = terminalHat N j * offDiagonal N j +
      terminalHat N (j + 1) * (1 - 2 * offDiagonal N (j + 1)) +
      terminalHat N (j + 2) * offDiagonal N (j + 2) := by
  have hj₀ : j < N + 1 := by omega
  have hj₁ : j + 1 < N + 1 := by omega
  have hj₂ : j + 2 < N + 1 := by omega
  rw [adjoint_sum (by omega)]
  simp [secant, mul_add, mul_ite, Finset.sum_add_distrib, Finset.mem_range,
    hj₀, hj₁, hj₂]

private theorem terminalHat_interior {N i : ℕ} (hi : 0 < i) (hiN : i < N) :
    terminalHat N i = width N * profile (node N i) := by
  simp [terminalHat, hi.ne', hiN.ne]

private def forcing (x : ℝ) : ℝ := shape x * (-profile x)

/-- For an even left edge, the new jump contains a positive combination of
four values of `q * (-profile)` in addition to the original affine jump. -/
private theorem adjoint_even_jump {N j : ℕ} (hj : 0 < j) (hjN : j + 3 < N)
    (odd : j % 2 = 1) :
    adjoint N (j + 2) - adjoint N (j + 1) =
      width N * (3 * width N / 4 +
        (forcing (node N j) + 3 * forcing (node N (j + 1)) +
          3 * forcing (node N (j + 2)) + forcing (node N (j + 3))) / 40) := by
  rw [adjoint_three (j := j + 1) (by omega), adjoint_three (j := j) (by omega)]
  have hj₁ : 0 < j + 1 ∧ j + 1 < N := by omega
  have hj₂ : 0 < j + 2 ∧ j + 2 < N := by omega
  have hj₃ : 0 < j + 3 ∧ j + 3 < N := by omega
  have hj₀ : 0 < j ∧ j < N := by omega
  have parity₀ : j % 2 ≠ 0 := by omega
  have parity₁ : (j + 1) % 2 = 0 := by omega
  have parity₂ : (j + 2) % 2 ≠ 0 := by omega
  have parity₃ : (j + 3) % 2 = 0 := by omega
  simp only [terminalHat_interior hj₀.1 hj₀.2, terminalHat_interior hj₁.1 hj₁.2,
    terminalHat_interior hj₂.1 hj₂.2, terminalHat_interior hj₃.1 hj₃.2,
    offDiagonal, if_pos hj₀, if_pos hj₁, if_pos hj₂, if_pos hj₃, meanDeviation_eq,
    if_neg parity₀, if_pos parity₁, if_neg parity₂, if_pos parity₃, forcing, profile, node]
  push_cast
  ring_nf

private theorem forcing_lower {x : ℝ} (hx : 1 / 8 ≤ x) (hx' : x ≤ 1 / 4) :
    1 / 128 ≤ forcing x := by
  have hq : 3 / 64 ≤ shape x := by
    unfold shape
    nlinarith [mul_le_mul_of_nonneg_left (show (3 : ℝ) / 4 ≤ 1 - x by linarith)
      (show 0 ≤ x by linarith)]
  have hp : 3 / 16 ≤ -profile x := by unfold profile; linarith
  unfold forcing
  have prod := mul_le_mul hq hp (by norm_num : (0 : ℝ) ≤ 3 / 16) (by linarith : 0 ≤ shape x)
  linarith

private theorem node_in_band {k i : ℕ} (hk : 0 < k) (lo : 4 * k ≤ i) (hi : i ≤ 8 * k) :
    1 / 8 ≤ node (32 * k) i ∧ node (32 * k) i ≤ 1 / 4 := by
  have hk' : (0 : ℝ) < k := by exact_mod_cast hk
  have lo' : (4 : ℝ) * k ≤ i := by exact_mod_cast lo
  have hi' : (i : ℝ) ≤ 8 * k := by exact_mod_cast hi
  unfold node width
  rw [← div_eq_mul_one_div]
  push_cast
  constructor
  · apply (le_div_iff₀ (by positivity)).2
    linarith
  · apply (div_le_iff₀ (by positivity)).2
    linarith

/-- There are `k` disjoint even edges with this mesh-independent jump after
dividing by `h`. All four nodes used for each jump lie in `[1/8,1/4]`. -/
theorem selected_edge_jump {k r : ℕ} (hk : 0 < k) (hr : r < k) :
    width (32 * k) / 640 ≤
      adjoint (32 * k) (4 * k + 2 * r + 3) - adjoint (32 * k) (4 * k + 2 * r + 2) := by
  let j := 4 * k + 2 * r + 1
  change width (32 * k) / 640 ≤ adjoint (32 * k) (j + 2) - adjoint (32 * k) (j + 1)
  rw [adjoint_even_jump (by dsimp [j]; omega) (by dsimp [j]; omega) (by dsimp [j]; omega)]
  have hf (t : ℕ) (ht : t ≤ 3) : 1 / 128 ≤ forcing (node (32 * k) (j + t)) := by
    obtain ⟨h₁, h₂⟩ := node_in_band (i := j + t) hk (by dsimp [j]; omega) (by dsimp [j]; omega)
    exact forcing_lower h₁ h₂
  have hw := width_pos (N := 32 * k) (by omega)
  have inner : 1 / 640 ≤ 3 * width (32 * k) / 4 +
      (forcing (node (32 * k) j) + 3 * forcing (node (32 * k) (j + 1)) +
        3 * forcing (node (32 * k) (j + 2)) + forcing (node (32 * k) (j + 3))) / 40 := by
    linarith [hf 0 (by decide), hf 1 (by decide), hf 2 (by decide), hf 3 (by decide)]
  rw [div_eq_mul_one_div (width (32 * k)) 640]
  exact mul_le_mul_of_nonneg_left inner hw.le

/-- Total adjacent variation between the nodes at `1/8` and `1/4` on a
`32*k` mesh. Both endpoint nodes of the band are included. -/
def bandVariation (k : ℕ) (weights : ℕ → ℝ) : ℝ :=
  ∑ i ∈ Finset.Ico (4 * k) (8 * k), |weights (i + 1) - weights i|

/-- The variation of the untransported benchmark row on the same band. -/
theorem terminal_band_variation {k : ℕ} (hk : 0 < k) :
    bandVariation k (terminalHat (32 * k)) = 3 / 32 * width (32 * k) := by
  have edge (i : ℕ) (hi : i ∈ Finset.Ico (4 * k) (8 * k)) :
      |terminalHat (32 * k) (i + 1) - terminalHat (32 * k) i| = 3 / 4 * width (32 * k) ^ 2 := by
    obtain ⟨lo, upper⟩ := Finset.mem_Ico.mp hi
    rw [terminalHat_interior (i := i + 1) (by omega) (by omega),
      terminalHat_interior (i := i) (by omega) (by omega)]
    have eqn : width (32 * k) * profile (node (32 * k) (i + 1)) -
        width (32 * k) * profile (node (32 * k) i) = 3 / 4 * width (32 * k) ^ 2 := by
      unfold profile node
      push_cast
      ring
    rw [eqn, abs_of_nonneg (by positivity)]
  unfold bandVariation
  rw [Finset.sum_congr rfl edge]
  simp [show 8 * k - 4 * k = 4 * k by omega, nsmul_eq_mul, width]
  have hk' : (k : ℝ) ≠ 0 := by positivity
  field_simp

/-- A mesh-independent lower bound for the benchmark row after one secant. -/
theorem adjoint_band_variation_lower {k : ℕ} (hk : 0 < k) :
    1 / 20480 ≤ bandVariation k (adjoint (32 * k)) := by
  let edge (r : ℕ) := 4 * k + 2 * r + 2
  let gap (i : ℕ) := |adjoint (32 * k) (i + 1) - adjoint (32 * k) i|
  have contained : (Finset.range k).image edge ⊆ Finset.Ico (4 * k) (8 * k) := by
    intro i hi
    obtain ⟨r, hr, rfl⟩ := Finset.mem_image.mp hi
    have hr' := Finset.mem_range.mp hr
    exact Finset.mem_Ico.mpr (by dsimp [edge]; omega)
  calc
    (1 / 20480 : ℝ) = ∑ _r ∈ Finset.range k, width (32 * k) / 640 := by
      simp [nsmul_eq_mul, width]
      have hk' : (k : ℝ) ≠ 0 := by positivity
      field_simp
      ring
    _ ≤ ∑ r ∈ Finset.range k, gap (edge r) := by
      exact Finset.sum_le_sum (fun r hr =>
        (selected_edge_jump hk (Finset.mem_range.mp hr)).trans (le_abs_self _))
    _ = ∑ i ∈ (Finset.range k).image edge, gap i := by
      rw [Finset.sum_image]
      intro a _ b _ hab
      dsimp [edge] at hab
      omega
    _ ≤ bandVariation k (adjoint (32 * k)) :=
      Finset.sum_le_sum_of_subset_of_nonneg contained (fun _ _ _ => abs_nonneg _)

/-- At arbitrarily large admitted widths, the one-step variation exceeds
`C h` for every prescribed `C`. The exact terminal variation is `3h/32`. -/
theorem no_uniform_scaled_variation (C : ℝ) (cutoff : ℕ) :
    ∃ k : ℕ, 0 < k ∧ cutoff ≤ 32 * k ∧
      C * width (32 * k) < bandVariation k (adjoint (32 * k)) := by
  obtain ⟨k, hk⟩ := exists_nat_gt (max (cutoff : ℝ) (640 * C))
  have bound := lt_of_le_of_lt (le_max_right (cutoff : ℝ) (640 * C)) hk
  have large := lt_of_le_of_lt (le_max_left (cutoff : ℝ) (640 * C)) hk
  have hcut : cutoff < k := by exact_mod_cast large
  have hkpos : 0 < k := by omega
  refine ⟨k, hkpos, by omega, lt_of_lt_of_le ?_ (adjoint_band_variation_lower hkpos)⟩
  unfold width
  rw [← div_eq_mul_one_div]
  apply (div_lt_iff₀ (by positivity)).2
  push_cast
  linarith

end
end Navier.PairedSecant.AdjointRoughness

/-- info: 'Navier.PairedSecant.AdjointRoughness.no_uniform_scaled_variation' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.PairedSecant.AdjointRoughness.no_uniform_scaled_variation

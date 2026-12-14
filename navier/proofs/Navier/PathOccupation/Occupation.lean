import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Data.Matrix.Mul
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Interior occupation bounds for the two actual overlaps. Endpoint atoms of
the full reference product are absorbing, so they never feed an interior row. -/

noncomputable section

namespace Navier.PathOccupation.Occupation

open scoped BigOperators Matrix

abbrev Interior (n : ℕ) := Fin (n + 2)

inductive Mesh where
  | uniform
  | shifted

/-- Interior labels start at zero. The first uniform label carries weight
\(8/9\) because the reverse overlap has the exceptional coefficient \(3/4\). -/
def weight {n : ℕ} (mesh : Mesh) (i : Interior n) : ℝ :=
  match mesh with
  | .uniform => if i.val = 0 then 8 / 9 else 1
  | .shifted => 1

theorem weight_nonneg {n : ℕ} (mesh : Mesh) (i : Interior n) : 0 ≤ weight mesh i := by
  cases mesh with
  | uniform => unfold weight; split_ifs <;> norm_num
  | shifted => simp [weight]

theorem weight_le_one {n : ℕ} (mesh : Mesh) (i : Interior n) : weight mesh i ≤ 1 := by
  cases mesh with
  | uniform => unfold weight; split_ifs <;> norm_num
  | shifted => simp [weight]

/-- Forward overlap from uniform columns to shifted columns. A row walks
through it from the shifted mesh back to the uniform mesh. -/
def forward (n : ℕ) : Matrix (Interior n) (Interior n) ℝ :=
  fun i j => (if i = j then 2 / 3 else 0) + if i.val + 1 = j.val then 1 / 3 else 0

/-- Reverse overlap. The omitted first-row endpoint entry has weight \(1/4\). -/
def backward (n : ℕ) : Matrix (Interior n) (Interior n) ℝ :=
  fun i j => (if i = j then (if i.val = 0 then 3 / 4 else 2 / 3) else 0) +
    if j.val + 1 = i.val then 1 / 3 else 0

theorem forward_nonneg {n : ℕ} (i j : Interior n) : 0 ≤ forward n i j := by
  simp only [forward]
  split_ifs <;> norm_num

theorem backward_nonneg {n : ℕ} (i j : Interior n) : 0 ≤ backward n i j := by
  simp only [backward]
  split_ifs <;> norm_num

/-- The two restricted overlaps are weighted transposes. -/
theorem overlap_transpose {n : ℕ} (i j : Interior n) :
    forward n i j = backward n j i * weight .uniform j := by
  by_cases same : i = j
  · subst j
    simp only [forward, backward, weight, if_neg (by omega : i.val + 1 ≠ i.val),
      add_zero]
    split_ifs <;> norm_num
  · have reverse : j ≠ i := Ne.symm same
    simp only [forward, backward, weight, if_neg same, if_neg reverse, zero_add]
    by_cases next : i.val + 1 = j.val
    · have nonzero : j.val ≠ 0 := by omega
      simp [next, nonzero]
    · simp [next]

private theorem indicator_sum_le {n : ℕ} (f : Interior n → ℕ) (inj : Function.Injective f)
    (v : ℕ) : (∑ i, if f i = v then (1 / 3 : ℝ) else 0) ≤ 1 / 3 := by
  classical
  by_cases existsIndex : ∃ i, f i = v
  · obtain ⟨k, hk⟩ := existsIndex
    rw [Finset.sum_eq_single_of_mem k (Finset.mem_univ k)]
    · simp [hk]
    · intro i _ different
      exact if_neg fun eq => different (inj (eq.trans hk.symm))
  · simp only [not_exists] at existsIndex
    simp only [if_neg (existsIndex _), Finset.sum_const_zero]
    norm_num

private theorem forward_row_sum {n : ℕ} (i : Interior n) :
    ∑ j, forward n i j ≤ 1 := by
  classical
  unfold forward
  rw [Finset.sum_add_distrib]
  have diag : (∑ j : Interior n, if i = j then (2 / 3 : ℝ) else 0) = 2 / 3 := by simp
  rw [diag]
  have neighbor : (∑ j : Interior n, if i.val + 1 = j.val then (1 / 3 : ℝ) else 0) ≤ 1 / 3 := by
    simpa only [eq_comm] using
      indicator_sum_le (fun j : Interior n => j.val) Fin.val_injective (i.val + 1)
  linarith

/-- Carrying the constant shifted weight through the forward overlap fits
within the anisotropic uniform weight, including the exceptional column. -/
theorem forward_occupation {n : ℕ} (j : Interior n) :
    ((weight .shifted : Interior n → ℝ) ᵥ* forward n) j ≤ weight .uniform j := by
  classical
  unfold Matrix.vecMul dotProduct
  simp only [weight, one_mul, forward, Finset.sum_add_distrib]
  have diag : (∑ i : Interior n, if i = j then (2 / 3 : ℝ) else 0) = 2 / 3 := by simp
  rw [diag]
  by_cases first : j.val = 0
  · have none (i : Interior n) : i.val + 1 ≠ j.val := by omega
    have flat : (∑ i : Interior n, if i.val + 1 = j.val then (1 / 3 : ℝ) else 0) = 0 :=
      Finset.sum_eq_zero fun i _ => if_neg (none i)
    norm_num [first, flat]
  · rw [if_neg first]
    have inj : Function.Injective (fun i : Interior n => i.val + 1) := by
      intro a b eq
      exact Fin.val_injective (Nat.add_right_cancel eq)
    linarith [indicator_sum_le (fun i : Interior n => i.val + 1) inj j.val]

/-- The exact reverse overlap carries the uniform weight to a row bounded
by the constant shifted weight. -/
theorem backward_occupation {n : ℕ} (j : Interior n) :
    ((weight .uniform : Interior n → ℝ) ᵥ* backward n) j ≤ weight .shifted j := by
  have eq : ((weight .uniform : Interior n → ℝ) ᵥ* backward n) j = ∑ i, forward n j i := by
    unfold Matrix.vecMul dotProduct
    apply Finset.sum_congr rfl
    intro i _
    rw [overlap_transpose]
    exact mul_comm _ _
  rw [eq]
  exact forward_row_sum j

/-- A single checked reference step in backward order. Its elapsed
duration is zero for a remap and nonnegative for an evolution. -/
structure Step (n : ℕ) (later earlier : Mesh) where
  kernel : Matrix (Interior n) (Interior n) ℝ
  elapsed : ℝ
  elapsed_nonneg : 0 ≤ elapsed
  nonnegative : ∀ i j, 0 ≤ kernel i j
  occupation : ∀ j, (weight later ᵥ* kernel) j ≤ (1 + elapsed / 4) * weight earlier j

def forwardStep (n : ℕ) : Step n .shifted .uniform where
  kernel := forward n
  elapsed := 0
  elapsed_nonneg := le_rfl
  nonnegative := forward_nonneg
  occupation := by simpa using forward_occupation (n := n)

def backwardStep (n : ℕ) : Step n .uniform .shifted where
  kernel := backward n
  elapsed := 0
  elapsed_nonneg := le_rfl
  nonnegative := backward_nonneg
  occupation := by simpa using backward_occupation (n := n)

/-- Carry a weighted absolute row envelope through any nonnegative kernel
with the supplied local gain. -/
theorem weighted_carry_le {n : ℕ} {later earlier : Mesh}
    {kernel : Matrix (Interior n) (Interior n) ℝ} {gain : ℝ}
    (kernel_nonneg : ∀ i j, 0 ≤ kernel i j)
    (column_le : ∀ j, (weight later ᵥ* kernel) j ≤ gain * weight earlier j)
    (p : Interior n → ℝ) {C : ℝ} (nonnegative : 0 ≤ C)
    (start : ∀ i, |p i| ≤ C * weight later i) (j : Interior n) :
    |(p ᵥ* kernel) j| ≤ (C * gain) * weight earlier j := by
  calc
    |(p ᵥ* kernel) j| ≤ ∑ i, |p i * kernel i j| := by
      simpa only [Matrix.vecMul, dotProduct] using
        Finset.abs_sum_le_sum_abs (fun i : Interior n => p i * kernel i j) Finset.univ
    _ = ∑ i, |p i| * kernel i j := by
      apply Finset.sum_congr rfl
      intro i _
      rw [abs_mul, abs_of_nonneg (kernel_nonneg i j)]
    _ ≤ ∑ i, (C * weight later i) * kernel i j := by
      exact Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_right (start i) (kernel_nonneg i j)
    _ = C * (weight later ᵥ* kernel) j := by
      unfold Matrix.vecMul dotProduct
      simp only [Finset.mul_sum, mul_assoc]
    _ ≤ C * (gain * weight earlier j) := mul_le_mul_of_nonneg_left (column_le j) nonnegative
    _ = _ := (mul_assoc _ _ _).symm

theorem Step.carry_le {n : ℕ} {later earlier : Mesh} (step : Step n later earlier)
    (p : Interior n → ℝ) {C : ℝ} (nonnegative : 0 ≤ C)
    (start : ∀ i, |p i| ≤ C * weight later i) (j : Interior n) :
    |(p ᵥ* step.kernel) j| ≤ (C * (1 + step.elapsed / 4)) * weight earlier j :=
  weighted_carry_le step.nonnegative step.occupation p nonnegative start j

/-- The phantom mesh labels enforce the intermediate mesh at each seam.
The first stage carried is the one closest to the query. -/
inductive Path (n : ℕ) : Mesh → Mesh → Type where
  | nil (mesh : Mesh) : Path n mesh mesh
  | cons {later middle earlier : Mesh} :
      Step n later middle → Path n middle earlier → Path n later earlier

def Path.elapsed {n : ℕ} : {later earlier : Mesh} → Path n later earlier → ℝ
  | _, _, .nil _ => 0
  | _, _, .cons step tail => step.elapsed + tail.elapsed

def Path.carry {n : ℕ} :
    {later earlier : Mesh} → Path n later earlier → (Interior n → ℝ) → (Interior n → ℝ)
  | _, _, .nil _, p => p
  | _, _, .cons step tail, p => tail.carry (p ᵥ* step.kernel)

theorem Path.carry_le {n : ℕ} {later earlier : Mesh} (path : Path n later earlier)
    (p : Interior n → ℝ) {C : ℝ} (nonnegative : 0 ≤ C)
    (start : ∀ i, |p i| ≤ C * weight later i) (j : Interior n) :
    |path.carry p j| ≤ (C * Real.exp (path.elapsed / 4)) * weight earlier j := by
  induction path generalizing p C with
  | nil mesh =>
      simpa only [Path.carry, Path.elapsed, zero_div, Real.exp_zero, mul_one] using start j
  | @cons later middle earlier step tail ih =>
      have time := step.elapsed_nonneg
      have factor_nonneg : 0 ≤ 1 + step.elapsed / 4 := by positivity
      have next := step.carry_le p nonnegative start
      have bound := ih (p ᵥ* step.kernel) (mul_nonneg nonnegative factor_nonneg) next
      refine bound.trans ?_
      simp only [Path.elapsed]
      rw [add_div, Real.exp_add]
      have gain := mul_le_mul_of_nonneg_left (Real.add_one_le_exp (step.elapsed / 4)) nonnegative
      have gainTail := mul_le_mul_of_nonneg_right gain (Real.exp_nonneg (tail.elapsed / 4))
      have gainWeight := mul_le_mul_of_nonneg_right gainTail (weight_nonneg earlier j)
      simpa only [add_comm 1 (step.elapsed / 4), mul_assoc] using gainWeight

/-- The report's occupation cap once the initial hat and per-evolution
column bounds are supplied. Both overlaps are exact zero-duration steps. -/
theorem bracket_cap {n : ℕ} {later earlier : Mesh} (path : Path n later earlier)
    (p : Interior n → ℝ) {h : ℝ} (width : 0 ≤ h) (duration : path.elapsed ≤ 3 / 8)
    (hats : ∀ i, |p i| ≤ (7 * h / 16) * weight later i) (j : Interior n) :
    |path.carry p j| ≤ ((7 / 16) * Real.exp (3 / 32)) * h := by
  have scale : 0 ≤ 7 * h / 16 := by positivity
  have initial := path.carry_le p scale hats j
  have ex : Real.exp (path.elapsed / 4) ≤ Real.exp (3 / 32) := by
    apply Real.exp_le_exp.mpr
    linarith
  calc
    _ ≤ _ := initial
    _ ≤ (7 * h / 16) * Real.exp (path.elapsed / 4) := by
      simpa only [mul_one] using
        mul_le_mul_of_nonneg_left (weight_le_one earlier j) (by positivity : 0 ≤
          (7 * h / 16) * Real.exp (path.elapsed / 4))
    _ ≤ (7 * h / 16) * Real.exp (3 / 32) := mul_le_mul_of_nonneg_left ex scale
    _ = _ := by ring

/-- The unweighted reverse first column already exceeds one. There are two
interior nodes in this control, the smallest shape with both contributors. -/
theorem unweighted_reverse_first :
    (((fun _ : Interior 0 => (1 : ℝ)) ᵥ* backward 0) 0) = 13 / 12 := by
  change (∑ i : Fin 2, (1 : ℝ) * backward 0 i 0) = _
  rw [Fin.sum_univ_two]
  norm_num [backward]

end Navier.PathOccupation.Occupation

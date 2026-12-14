import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Zify

/-! # Piece capacity on natural numbers

`d₀ = 3n - 3` (`stopDegree`), `C = f (2 d₀ + 1)` face components for `f` charged faces (the
per-face count is the report's; `slab_pieces` takes the face-piece bound as a hypothesis), and
`M = d₀ (15 d₀ + 6n + 2p - 20)` marks per direction for `n ≥ 2` and `p` clipping lines, `M = 0`
for `n ≤ 1` (`markBudget`). Both are written without subtraction, by recursion on `n`, so the
kernel evaluates them. `capacity n f p = 4C + 3 + 4M`.

Slab accounting (`slab_pieces`): at most `C` face pieces, at most `C + 1` gaps, `3 + 2 mᵍ`
pieces in a gap with `mᵍ` marks and at most `2M` marks in all give at most `4C + 3 + 4M` pieces.
Table (`decide`): three cells on the square `2307`, the weak first slab at three cells `2407`, two
cells on the weak first slab with four marks `39`, one cell `3`. Monotone in each argument
(`capacity_mono`), at most `612 n² + 24 n p + 24 n f + 4 f + 3` (`capacity_le_quadratic`).

Branch arithmetic: `U_d = d (2(d - 1) + 3n + 4d - 7 + p)` regular cuts, `d(d - 1)` polar points,
`d + 3 d (d - 1) + 2 U_d = d (15 d + 6n + 2p - 20)` (`branch_identity`, over `ℤ`; `budget_eq`, on
`ℕ` for `d, n ≥ 1`). For `n ≥ 1` the per-factor budget is superadditive and monotone, so factors
of total degree at most `d₀` cost at most the budget at `d₀` (`budget_sum_le`), and it dominates
the vertical-factor budget `d` (`le_budget`). `markBudget n p` is the budget at `d₀`
(`markBudget_eq_budget`).
-/

namespace Navier.HangingFaceFluxSource.RT0Episode.ActionLedger.JunctionCount

/-- `d₀ = 3n - 3` without subtraction. -/
def stopDegree : ℕ → ℕ
  | 0 => 0
  | k + 1 => 3 * k

/-- Face components per charged face, `2 d₀ + 1`: for a nonzero face residual of degree at most
`d₀`, at most `d₀` roots and `d₀ + 1` sign intervals, one component each. An identically zero
residual gives at most one component (report, by the comparison argument on the face; not
formalized here), within the same budget. -/
def faceComponents (n : ℕ) : ℕ := 2 * stopDegree n + 1

/-- Marks per direction: `0` for `n ≤ 1`; for `n = k + 2`, `d₀ (15 d₀ + 6n + 2p - 20)` equals
`3 (k + 1) (51 k + 37 + 2p)`. -/
def markBudget : ℕ → ℕ → ℕ
  | 0, _ => 0
  | 1, _ => 0
  | k + 2, p => 3 * (k + 1) * (51 * k + 37 + 2 * p)

/-- Pieces from at most `C` face components and `marks` marks in all: `4C + 3 + 2 marks`. -/
def slabBound (C marks : ℕ) : ℕ := 4 * C + 3 + 2 * marks

/-- Capacity for `n` cells, `f` charged faces and `p` clipping lines: `4C + 3 + 4M`. -/
def capacity (n f p : ℕ) : ℕ := slabBound (f * faceComponents n) (2 * markBudget n p)

theorem stopDegree_eq {n : ℕ} (hn : 1 ≤ n) : (stopDegree n : ℤ) = 3 * n - 3 := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hn
  simp only [stopDegree]
  push_cast
  ring

theorem markBudget_eq {n p : ℕ} (hn : 2 ≤ n) :
    (markBudget n p : ℤ) = (3 * n - 3) * (15 * (3 * n - 3) + 6 * n + 2 * p - 20) := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hn
  simp only [markBudget]
  push_cast
  ring

/-- **N7.** The capacity is `4C + 3 + 4M` with `C = f (2(3n - 3) + 1)` and
`M = (3n - 3)(15 (3n - 3) + 6n + 2p - 20)` for `n ≥ 2`. -/
theorem capacity_eq {n f p : ℕ} (hn : 2 ≤ n) :
    (capacity n f p : ℤ) = 4 * (f * (2 * (3 * n - 3) + 1)) + 3 +
      4 * ((3 * n - 3) * (15 * (3 * n - 3) + 6 * n + 2 * p - 20)) := by
  have h1 := stopDegree_eq (n := n) (by omega)
  have h2 := markBudget_eq (n := n) (p := p) hn
  simp only [capacity, slabBound, faceComponents]
  push_cast
  rw [h1, h2]
  ring

/-- **N7.** One cell: `M = 0`, and without charged faces the capacity is `3`. -/
theorem capacity_one_cell (p : ℕ) : capacity 1 0 p = 3 := by
  simp [capacity, slabBound, faceComponents, markBudget]

/-- **N7.** Three cells on the square: four clipping lines, no charged face. -/
theorem capacity_three_square : capacity 3 0 4 = 2307 := by decide

/-- **N7.** Weak first slab at three cells: five clipping lines, one charged face (`C = 13`). -/
theorem capacity_three_weak : 1 * faceComponents 3 = 13 ∧ capacity 3 1 5 = 2407 := by decide

/-- **N7.** Two cells on the weak first slab: one charged face (`C = 7`), four marks in all. -/
theorem two_cell_weak : 1 * faceComponents 2 = 7 ∧ slabBound (1 * faceComponents 2) 4 = 39 := by
  decide

/-- **N7.** Slab accounting. At most `C` face pieces, at most `C + 1` gaps, at most `3 + 2 mᵍ`
pieces in gap `g` and at most `2M` marks in all give at most `4C + 3 + 4M` pieces. -/
theorem slab_pieces {ι : Type*} (gaps : Finset ι) (marks gapPieces : ι → ℕ)
    {facePieces C M : ℕ} (hface : facePieces ≤ C) (hgaps : gaps.card ≤ C + 1)
    (hgap : ∀ g ∈ gaps, gapPieces g ≤ 3 + 2 * marks g) (hmarks : ∑ g ∈ gaps, marks g ≤ 2 * M) :
    facePieces + ∑ g ∈ gaps, gapPieces g ≤ 4 * C + 3 + 4 * M := by
  have h1 : ∑ g ∈ gaps, gapPieces g ≤ ∑ g ∈ gaps, (3 + 2 * marks g) := Finset.sum_le_sum hgap
  have h2 : ∑ g ∈ gaps, (3 + 2 * marks g) = 3 * gaps.card + 2 * ∑ g ∈ gaps, marks g := by
    simp only [Finset.sum_add_distrib, Finset.sum_const, ← Finset.mul_sum, nsmul_eq_mul,
      Nat.cast_id]
    ring
  omega

theorem stopDegree_mono {n n' : ℕ} (h : n ≤ n') : stopDegree n ≤ stopDegree n' := by
  rcases n with _ | k
  · exact Nat.zero_le _
  rcases n' with _ | k'
  · omega
  simp only [stopDegree]
  omega

theorem markBudget_mono_right (n : ℕ) {p p' : ℕ} (h : p ≤ p') :
    markBudget n p ≤ markBudget n p' := by
  match n with
  | 0 => exact le_rfl
  | 1 => exact le_rfl
  | k + 2 =>
    simp only [markBudget]
    exact Nat.mul_le_mul_left _ (by omega)

theorem markBudget_le_succ (n p : ℕ) : markBudget n p ≤ markBudget (n + 1) p := by
  match n with
  | 0 => exact Nat.zero_le _
  | 1 => exact Nat.zero_le _
  | k + 2 =>
    simp only [markBudget]
    exact Nat.mul_le_mul (by omega) (by omega)

theorem markBudget_mono_left {n n' : ℕ} (p : ℕ) (h : n ≤ n') :
    markBudget n p ≤ markBudget n' p := by
  induction h with
  | refl => exact le_rfl
  | step _ ih => exact ih.trans (markBudget_le_succ _ p)

/-- **N7.** The capacity is monotone in the cells, the charged faces and the clipping lines. -/
theorem capacity_mono {n n' f f' p p' : ℕ} (hn : n ≤ n') (hf : f ≤ f') (hp : p ≤ p') :
    capacity n f p ≤ capacity n' f' p' := by
  have h1 : f * faceComponents n ≤ f' * faceComponents n' :=
    Nat.mul_le_mul hf (by simp only [faceComponents]; have := stopDegree_mono hn; omega)
  have h2 : markBudget n p ≤ markBudget n' p' :=
    (markBudget_mono_left p hn).trans (markBudget_mono_right n' hp)
  simp only [capacity, slabBound]
  omega

/-- **N7.** An explicit quadratic bound. -/
theorem capacity_le_quadratic (n f p : ℕ) :
    capacity n f p ≤ 612 * n ^ 2 + 24 * n * p + 24 * n * f + 4 * f + 3 := by
  match n with
  | 0 => simp [capacity, slabBound, faceComponents, stopDegree, markBudget]
  | 1 =>
    simp only [capacity, slabBound, faceComponents, stopDegree, markBudget]
    nlinarith
  | k + 2 =>
    simp only [capacity, slabBound, faceComponents, stopDegree, markBudget]
    nlinarith

/-- **N10.** Two cells on the square: the general capacity is `543`, against the refined bound
`11`. -/
theorem capacity_two_square : capacity 2 0 4 = 543 ∧ 11 < capacity 2 0 4 := by decide

/-- **N10.** From two cells on, the general capacity exceeds the oblique-class bound `4n - 1`
(and `11`) for any face and line counts. -/
theorem capacity_gt_oblique {n : ℕ} (hn : 2 ≤ n) (f p : ℕ) :
    4 * n - 1 < capacity n f p ∧ 11 < capacity n f p := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hn
  have hbig : 444 * (k + 1) + 3 ≤ capacity (k + 2) f p := by
    simp only [capacity, slabBound, faceComponents, stopDegree, markBudget]
    nlinarith
  constructor <;> omega

section Branch

/-- Regular cuts of one nonvertical factor of degree `d`: `d (2(d - 1) + 3n + 4d - 7 + p)`. -/
def regularCuts (n p d : ℕ) : ℕ := d * (2 * (d - 1) + 3 * n + 4 * d - 7 + p)

/-- Polar points of a factor of degree `d`: the Bezout product `d (d - 1)`. -/
def polarPoints (d : ℕ) : ℕ := d * (d - 1)

/-- Marks of one factor of degree `d`: `d (15 d + 6n + 2p - 20)`. -/
def budget (n p d : ℕ) : ℕ := d * (15 * d + 6 * n + 2 * p - 20)

/-- **N8.** `d + 3 d (d - 1) + 2 U_d = d (15 d + 6n + 2p - 20)`, over `ℤ`. -/
theorem branch_identity (n p d : ℤ) :
    d + 3 * d * (d - 1) + 2 * (d * (2 * (d - 1) + 3 * n + 4 * d - 7 + p)) =
      d * (15 * d + 6 * n + 2 * p - 20) := by
  ring

/-- **N8.** The same on `ℕ` for `d ≥ 1` and `n ≥ 1`, where no subtraction truncates: arcs
`d + 2 P_c + U_d` and cut points `P_c + U_d` give `budget n p d`. -/
theorem budget_eq {n p d : ℕ} (hd : 1 ≤ d) (hn : 1 ≤ n) :
    (d + 2 * polarPoints d + regularCuts n p d) + (polarPoints d + regularCuts n p d) =
      budget n p d := by
  obtain ⟨d', rfl⟩ := Nat.exists_eq_add_of_le' hd
  obtain ⟨n', rfl⟩ := Nat.exists_eq_add_of_le' hn
  simp only [polarPoints, regularCuts, budget, Nat.add_sub_cancel]
  have e1 : 2 * d' + 3 * (n' + 1) + 4 * (d' + 1) - 7 + p = 6 * d' + 3 * n' + p := by omega
  have e2 : 15 * (d' + 1) + 6 * (n' + 1) + 2 * p - 20 = 15 * d' + 6 * n' + 2 * p + 1 := by omega
  rw [e1, e2]
  ring

/-- For `n ≥ 1` the budget is `d (15 d + 6n + 2p - 20)` over `ℤ` for every `d`. -/
theorem budget_cast {n p : ℕ} (hn : 1 ≤ n) (d : ℕ) :
    (budget n p d : ℤ) = d * (15 * d + 6 * n + 2 * p - 20) := by
  rcases Nat.eq_zero_or_pos d with rfl | hd
  · simp [budget]
  · simp only [budget]
    push_cast [show 20 ≤ 15 * d + 6 * n + 2 * p by omega]
    ring

/-- **N8.** For `n ≥ 1` the integer budget `d (15 d + 6n + 2p - 20)` is nonnegative. -/
theorem budget_int_nonneg {n p : ℕ} (hn : 1 ≤ n) (d : ℕ) :
    (0 : ℤ) ≤ d * (15 * d + 6 * n + 2 * p - 20) := by
  rw [← budget_cast hn]
  exact Nat.cast_nonneg _

/-- **N8.** For `n ≥ 1` the budget is superadditive. -/
theorem budget_add_le {n p : ℕ} (hn : 1 ≤ n) (x y : ℕ) :
    budget n p x + budget n p y ≤ budget n p (x + y) := by
  zify
  rw [budget_cast hn, budget_cast hn, budget_cast hn]
  push_cast
  nlinarith [Nat.zero_le x, Nat.zero_le y, mul_nonneg (Nat.cast_nonneg (α := ℤ) x)
    (Nat.cast_nonneg (α := ℤ) y)]

/-- **N8.** For `n ≥ 1` the budget is monotone. -/
theorem budget_mono {n p : ℕ} (hn : 1 ≤ n) {x y : ℕ} (h : x ≤ y) :
    budget n p x ≤ budget n p y := by
  zify
  rw [budget_cast hn, budget_cast hn]
  rcases Nat.eq_or_lt_of_le h with rfl | hlt
  · exact le_rfl
  have hx : (0 : ℤ) ≤ x := Nat.cast_nonneg x
  have hxy : (x : ℤ) < y := by exact_mod_cast hlt
  have hn' : (1 : ℤ) ≤ n := by exact_mod_cast hn
  have hp : (0 : ℤ) ≤ p := Nat.cast_nonneg p
  have key : (y : ℤ) * (15 * y + 6 * n + 2 * p - 20) - x * (15 * x + 6 * n + 2 * p - 20) =
      (y - x) * (15 * (x + y) + 6 * n + 2 * p - 20) := by ring
  nlinarith [mul_nonneg (sub_nonneg.2 hxy.le)
    (show (0 : ℤ) ≤ 15 * (x + y) + 6 * n + 2 * p - 20 by linarith)]

/-- For `n ≥ 1` the budgets of factors are at most the budget of their total degree. -/
theorem budget_sum {n p : ℕ} (hn : 1 ≤ n) {ι : Type*} (s : Finset ι) (deg : ι → ℕ) :
    ∑ i ∈ s, budget n p (deg i) ≤ budget n p (∑ i ∈ s, deg i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [budget]
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    exact (Nat.add_le_add_left ih _).trans (budget_add_le hn _ _)

/-- **N8.** Superadditivity: factors of degrees `dᵢ` with `Σ dᵢ ≤ d₀` cost at most the budget at
`d₀`, for `n ≥ 1`. -/
theorem budget_sum_le {n p : ℕ} (hn : 1 ≤ n) {ι : Type*} (s : Finset ι) (deg : ι → ℕ)
    {d₀ : ℕ} (h : ∑ i ∈ s, deg i ≤ d₀) : ∑ i ∈ s, budget n p (deg i) ≤ budget n p d₀ :=
  (budget_sum hn s deg).trans (budget_mono hn h)

/-- **N8.** For `n ≥ 1` the budget of a factor dominates the vertical-factor budget `d`. -/
theorem le_budget {n p : ℕ} (hn : 1 ≤ n) (d : ℕ) : d ≤ budget n p d := by
  zify
  rw [budget_cast hn]
  have hd : (0 : ℤ) ≤ d := Nat.cast_nonneg d
  have hn' : (1 : ℤ) ≤ n := by exact_mod_cast hn
  have hp : (0 : ℤ) ≤ p := Nat.cast_nonneg p
  rcases Nat.eq_zero_or_pos d with h0 | h0
  · simp [h0]
  · have : (1 : ℤ) ≤ d := by exact_mod_cast h0
    nlinarith

/-- **N8.** `markBudget n p` is the budget at `d₀ = stopDegree n`, for `n ≥ 1`. -/
theorem markBudget_eq_budget {n : ℕ} (hn : 1 ≤ n) (p : ℕ) :
    markBudget n p = budget n p (stopDegree n) := by
  match n, hn with
  | 1, _ => simp [markBudget, budget, stopDegree]
  | k + 2, _ =>
    simp only [markBudget, budget, stopDegree]
    have e : 15 * (3 * (k + 1)) + 6 * (k + 2) + 2 * p - 20 = 51 * k + 37 + 2 * p := by omega
    rw [e]

end Branch

end Navier.HangingFaceFluxSource.RT0Episode.ActionLedger.JunctionCount

import Navier.HangingFaceFluxSource.RT0Episode.ActionLedger.JunctionCount.Capacity
import Navier.Semantics.PlaneElimination.Cuts

/-! # Cut points within the capacity budget

The cut-point half of the branch arithmetic of `Capacity`, with no imported intersection
theory. For an irreducible factor `Q` of positive `Y`-degree and total degree at most `d` over a
field of characteristic zero, and retained tests none of which `Q` divides:

* `cut_points_le`: test degrees summing to at most `2 (d - 1) + 3n + 4d - 7 + p`. The polar
  points and the test points on `Q = 0`, in any field extension, number at most
  `polarPoints d + regularCuts n p d`.
* `interior_cut_points_le`: test degrees summing to at most `2 (d - 1) + (e + 4 (d - 1))`, the
  two slope tests and a branch test of degree `e + 4 (d - 1)` without clipping lines. At most
  `cutBudget e d = d (e + 7 (d - 1))` points.

Both count points, without multiplicity.

The natural-number budget `factorBudget e p d =
d + 2 cutBudget e d + ⌊d p / 2⌋` is superadditive in `d` (`factorBudget_add_le`), and at
`e = stopDegree n` with `1 ≤ n` and `1 ≤ d` it is at most the landed `budget n p d`
(`factorBudget_le_budget`; false at `n = 0`, `p = 0`, `d = 1`). For every `n`, `f`, `p`,
`sharpCapacity n f p ≤ capacity n f p` (`sharpCapacity_le`), with the table `447`, `2043`,
`2107`, `4791` against `543`, `2307`, `2407`, `5295`.

The budget comparison is arithmetic. `slab_pieces` takes an aggregate mark bound as a
hypothesis. Deriving it for the sharper budget calls for a separate estimate of at most
`cutBudget e d + d + ⌊d p / 2⌋` retained branches per factor, which remains unformalized.
-/

open Polynomial
open scoped Polynomial.Bivariate

namespace Navier.HangingFaceFluxSource.RT0Episode.ActionLedger.JunctionCount

open Navier.Semantics.PlaneElimination

/-- **N8, cut points.** Polar points and retained test points of one irreducible factor number
at most `polarPoints d + regularCuts n p d`. -/
theorem cut_points_le {K A : Type*} [Field K] [CharZero K] [Field A] [Algebra K A]
    {Q : K[X][Y]} {d n p : ℕ} (hQ : Irreducible Q) (hdeg : Q.natDegree ≠ 0)
    (hd : TotalDegLE Q d) {ι : Type*} (s : Finset ι) (T : ι → K[X][Y]) (e : ι → ℕ)
    (hT : ∀ i ∈ s, ¬Q ∣ T i) (he : ∀ i ∈ s, TotalDegLE (T i) (e i))
    (hsum : ∑ i ∈ s, e i ≤ 2 * (d - 1) + 3 * n + 4 * d - 7 + p) :
    (commonZeros Q (derivative Q) A ∪ ⋃ i ∈ s, commonZeros Q (T i) A).encard ≤
      (polarPoints d + regularCuts n p d : ℕ) := by
  refine (Set.encard_union_le _ _).trans ?_
  rw [Nat.cast_add]
  refine add_le_add (polar_encard_le hQ hdeg hd) ((tests_encard_le s T e hQ hd hT he).trans ?_)
  exact_mod_cast Nat.mul_le_mul_left d hsum

/-- Interior cut budget of one factor: `d (e + 7 (d - 1))`, the degree products of the polar
test, the two slope tests (degree `d - 1` each) and a branch test of degree `e + 4 (d - 1)`. -/
def cutBudget (e d : ℕ) : ℕ := d * (e + 7 * (d - 1))

/-- **Interior cut points.** Polar points and retained test points of one irreducible factor,
for tests within the degree budget of the slope tests and the branch test, number at most
`cutBudget e d`. No clipping line enters. -/
theorem interior_cut_points_le {K A : Type*} [Field K] [CharZero K] [Field A] [Algebra K A]
    {Q : K[X][Y]} {d e : ℕ} (hQ : Irreducible Q) (hdeg : Q.natDegree ≠ 0)
    (hd : TotalDegLE Q d) {ι : Type*} (s : Finset ι) (T : ι → K[X][Y]) (deg : ι → ℕ)
    (hT : ∀ i ∈ s, ¬Q ∣ T i) (he : ∀ i ∈ s, TotalDegLE (T i) (deg i))
    (hsum : ∑ i ∈ s, deg i ≤ 2 * (d - 1) + (e + 4 * (d - 1))) :
    (commonZeros Q (derivative Q) A ∪ ⋃ i ∈ s, commonZeros Q (T i) A).encard ≤
      (cutBudget e d : ℕ) := by
  refine (Set.encard_union_le _ _).trans ?_
  have hb : cutBudget e d = d * (d - 1) + d * (2 * (d - 1) + (e + 4 * (d - 1))) := by
    rw [cutBudget]
    ring
  rw [hb, Nat.cast_add]
  refine add_le_add (polar_encard_le hQ hdeg hd) ((tests_encard_le s T deg hQ hd hT he).trans ?_)
  exact_mod_cast Nat.mul_le_mul_left d hsum

/-- Mark budget for one factor. Allow `d` for a vertical factor or the initial
fibre, `cutBudget e d` cut points, `cutBudget e d + ⌊d p / 2⌋` further branches. Arithmetic
only: the branch count behind it is not formalized. -/
def factorBudget (e p d : ℕ) : ℕ := d + 2 * cutBudget e d + d * p / 2

theorem cutBudget_add_le (e x y : ℕ) : cutBudget e x + cutBudget e y ≤ cutBudget e (x + y) := by
  rcases Nat.eq_zero_or_pos x with rfl | hx
  · simp [cutBudget]
  rcases Nat.eq_zero_or_pos y with rfl | hy
  · simp [cutBudget]
  obtain ⟨x', rfl⟩ := Nat.exists_eq_add_of_le' hx
  obtain ⟨y', rfl⟩ := Nat.exists_eq_add_of_le' hy
  simp only [cutBudget, Nat.add_sub_cancel]
  have : x' + 1 + (y' + 1) - 1 = x' + y' + 1 := by omega
  rw [this]
  nlinarith [Nat.zero_le (x' * y'), Nat.zero_le x', Nat.zero_le y']

/-- The factor budget is superadditive in the degree: factors of total degree at most `d₀`
cost at most the budget at `d₀` once it is monotone (`factorBudget_mono`). -/
theorem factorBudget_add_le (e p x y : ℕ) :
    factorBudget e p x + factorBudget e p y ≤ factorBudget e p (x + y) := by
  have h1 := cutBudget_add_le e x y
  have h2 : x * p / 2 + y * p / 2 ≤ (x + y) * p / 2 := by
    rw [Nat.add_mul]
    omega
  simp only [factorBudget]
  omega

theorem factorBudget_mono (e p : ℕ) {x y : ℕ} (h : x ≤ y) :
    factorBudget e p x ≤ factorBudget e p y := by
  obtain ⟨z, rfl⟩ := Nat.exists_eq_add_of_le h
  exact (Nat.le_add_right _ _).trans (factorBudget_add_le e p x z)

/-- At `e = stopDegree n`, for `1 ≤ n` and `1 ≤ d`, the factor budget is at most the landed
`budget n p d`. -/
theorem factorBudget_le_budget {n p d : ℕ} (hn : 1 ≤ n) (hd : 1 ≤ d) :
    factorBudget (stopDegree n) p d ≤ budget n p d := by
  obtain ⟨n', rfl⟩ := Nat.exists_eq_add_of_le' hn
  obtain ⟨d', rfl⟩ := Nat.exists_eq_add_of_le' hd
  simp only [factorBudget, cutBudget, stopDegree, budget, Nat.add_sub_cancel]
  have e1 : 15 * (d' + 1) + 6 * (n' + 1) + 2 * p - 20 = 15 * d' + 6 * n' + 2 * p + 1 := by omega
  rw [e1]
  have h2 : (d' + 1) * p / 2 ≤ (d' + 1) * p := Nat.div_le_self _ _
  nlinarith [Nat.zero_le (d' * d'), Nat.zero_le (d' * p), Nat.zero_le p, Nat.zero_le d']

/-- Marks per direction under `factorBudget`. -/
def sharpMarkBudget (n p : ℕ) : ℕ := factorBudget (stopDegree n) p (stopDegree n)

/-- The capacity with `sharpMarkBudget` in place of `markBudget`. -/
def sharpCapacity (n f p : ℕ) : ℕ := slabBound (f * faceComponents n) (2 * sharpMarkBudget n p)

theorem sharpMarkBudget_le (n p : ℕ) : sharpMarkBudget n p ≤ markBudget n p := by
  rcases n with _ | _ | k
  · simp [sharpMarkBudget, factorBudget, cutBudget, stopDegree, markBudget]
  · simp [sharpMarkBudget, factorBudget, cutBudget, stopDegree, markBudget]
  · rw [markBudget_eq_budget (by omega)]
    exact factorBudget_le_budget (by omega) (by simp only [stopDegree]; omega)

/-- `sharpCapacity n f p ≤ capacity n f p` for every `n`, `f`, `p`. -/
theorem sharpCapacity_le (n f p : ℕ) : sharpCapacity n f p ≤ capacity n f p := by
  have := sharpMarkBudget_le n p
  simp only [sharpCapacity, capacity, slabBound]
  omega

/-- Table: two and three cells on the square, the weak first slab at three cells, four cells on
the square. -/
theorem sharpCapacity_table :
    sharpCapacity 2 0 4 = 447 ∧ sharpCapacity 3 0 4 = 2043 ∧ sharpCapacity 3 1 5 = 2107 ∧
      sharpCapacity 4 0 4 = 4791 ∧ capacity 4 0 4 = 5295 := by decide

end Navier.HangingFaceFluxSource.RT0Episode.ActionLedger.JunctionCount

import Navier.FreeSurfaceResponseCurl.ReciprocalGraph.FiniteRows
import Navier.FreeSurfaceResponseCurl.GraphFlux.SpectrumExact

/-! Denotations of the 160-bit outward operations and the positive-pivot
residual audit for dense symmetric rows. -/

namespace Navier.FreeSurfaceResponseCurl.WetVolume

open ReciprocalGraph
open ContinuousLinearMap (adjoint_inner_right)
open scoped BigOperators RealInnerProductSpace

set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 3000000

noncomputable section

namespace Interval

private def scale : ℝ := 2 ^ (160 : ℕ)

private theorem scale_pos : 0 < scale := by unfold scale; positivity

def grid (b : Bounds) : Bounds :=
  ⟨(⌊b.lower * scale⌋ : ℝ) / scale, (⌈b.upper * scale⌉ : ℝ) / scale⟩

theorem grid_contains {b : Bounds} {x : ℝ} (h : b.Contains x) : (grid b).Contains x :=
  ⟨(div_le_iff₀ scale_pos).2 ((Int.floor_le _).trans (mul_le_mul_of_nonneg_right h.1 scale_pos.le)),
   (le_div_iff₀ scale_pos).2 ((mul_le_mul_of_nonneg_right h.2 scale_pos.le).trans (Int.le_ceil _))⟩

def exact (x : ℝ) : Bounds := grid (Bounds.exact x)

theorem exact_contains (x : ℝ) : (exact x).Contains x := grid_contains (Bounds.contains_exact x)

def add (a b : Bounds) : Bounds := ⟨a.lower + b.lower, a.upper + b.upper⟩

theorem add_contains {a b : Bounds} {x y : ℝ} (hx : a.Contains x) (hy : b.Contains y) :
    (add a b).Contains (x + y) :=
  ⟨add_le_add hx.1 hy.1, add_le_add hx.2 hy.2⟩

def mul (a b : Bounds) : Bounds := grid (a.product b)

theorem mul_contains {a b : Bounds} {x y : ℝ} (hx : a.Contains x) (hy : b.Contains y) :
    (mul a b).Contains (x * y) := grid_contains (Bounds.product_contains hx hy)

def square (a : Bounds) : Bounds :=
  grid ⟨if 0 ≤ a.lower then a.lower ^ 2 else if a.upper ≤ 0 then a.upper ^ 2 else 0, a.squareUpper⟩

theorem square_contains {a : Bounds} {x : ℝ} (hx : a.Contains x) : (square a).Contains (x ^ 2) := by
  apply grid_contains
  refine ⟨?_, Bounds.square_le_upper hx⟩
  dsimp only
  split_ifs with lo hi
  · exact pow_le_pow_left₀ lo hx.1 _
  · simpa only [neg_sq] using pow_le_pow_left₀ (neg_nonneg.mpr hi) (neg_le_neg hx.2) 2
  · exact sq_nonneg _

def dividePositive (a b : Bounds) : Bounds := grid
  ⟨a.lower / (if a.lower < 0 then b.lower else b.upper),
   a.upper / (if a.upper < 0 then b.upper else b.lower)⟩

theorem dividePositive_contains {a b : Bounds} {x y : ℝ} (hx : a.Contains x) (hy : b.Contains y)
    (positive : 0 < b.lower) : (dividePositive a b).Contains (x / y) := by
  have yp := positive.trans_le hy.1
  have up := yp.trans_le hy.2
  apply grid_contains
  constructor
  · dsimp only
    split_ifs with lo
    · exact (div_le_div_iff₀ positive yp).2 <|
        (mul_le_mul_of_nonpos_left hy.1 lo.le).trans (mul_le_mul_of_nonneg_right hx.1 positive.le)
    · exact (div_le_div_iff₀ up yp).2 <|
        (mul_le_mul_of_nonneg_left hy.2 (le_of_not_gt lo)).trans (mul_le_mul_of_nonneg_right hx.1 up.le)
  · dsimp only
    split_ifs with hi
    · exact (div_le_div_iff₀ yp up).2 <|
        (mul_le_mul_of_nonneg_right hx.2 up.le).trans (mul_le_mul_of_nonpos_left hy.2 hi.le)
    · exact (div_le_div_iff₀ yp positive).2 <|
        (mul_le_mul_of_nonneg_right hx.2 positive.le).trans
          (mul_le_mul_of_nonneg_left hy.1 (le_of_not_gt hi))

def sqrt (a : Bounds) : Bounds := grid ⟨Real.sqrt a.lower, Real.sqrt a.upper⟩

theorem sqrt_contains {a : Bounds} {x : ℝ} (hx : a.Contains x) : (sqrt a).Contains (Real.sqrt x) :=
  grid_contains ⟨Real.sqrt_le_sqrt hx.1, Real.sqrt_le_sqrt hx.2⟩

def embed (rootTwo : Bounds) (z : GraphFlux.Radical) : Bounds :=
  add (exact z.re) (mul (exact z.im) rootTwo)

theorem embed_contains (rootTwo : Bounds) (root : rootTwo.Contains (Real.sqrt 2)) (z : GraphFlux.Radical) :
    (embed rootTwo z).Contains (GraphFlux.ExactSpectrum.realRadical z) := by
  rw [GraphFlux.ExactSpectrum.realRadical_apply]
  exact add_contains (exact_contains _) (mul_contains (exact_contains _) root)

def dot {ι : Type} (is : Finset ι) (a b : ι → Bounds) : Bounds :=
  Bounds.sum is (fun i => mul (a i) (b i))

theorem dot_contains {ι : Type} (is : Finset ι) {a b : ι → Bounds} {x y : ι → ℝ}
    (hx : ∀ i ∈ is, (a i).Contains (x i)) (hy : ∀ i ∈ is, (b i).Contains (y i)) :
    (dot is a b).Contains (∑ i ∈ is, x i * y i) :=
  Bounds.sum_contains fun i hi => mul_contains (hx i hi) (hy i hi)

end Interval

section Factor

variable {ν : Type} [Fintype ν] [LinearOrder ν]

private def earlier (i : ν) : Finset ν := Finset.univ.filter (· < i)

private theorem lower_row (L : Matrix ν ν ℝ) (unit : ∀ i, L i i = 1)
    (triangular : ∀ i j, i < j → L i j = 0) (x : Coordinates ν) (i : ν) :
    rowMap L x i = (∑ j ∈ earlier i, L i j * x j) + x i := by
  rw [rowMap_apply, earlier, Finset.sum_filter,
    ← show (∑ j, if j = i then x j else 0) = x i by simp, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro j _
  rcases lt_trichotomy j i with prior | same | after
  · simp [prior, ne_of_lt prior]
  · subst j
    simp [unit]
  · simp [triangular i j after, not_lt_of_ge after.le, ne_of_gt after]

/-- The exact factors and their reported lower/pivot intervals must refer
to the same matrix. `entries` is the algebraic factorization match. -/
structure Ldl (A : Matrix ν ν ℝ) where
  lower : Matrix ν ν ℝ
  pivot : ν → ℝ
  unit : ∀ i, lower i i = 1
  triangular : ∀ i j, i < j → lower i j = 0
  entries : ∀ i j, A i j = ∑ k, lower i k * pivot k * lower j k
  lowerIntervals : ν → ν → Bounds
  pivotIntervals : ν → Bounds
  lowerMatch : ∀ i j, j < i → (lowerIntervals i j).Contains (lower i j)
  pivotMatch : ∀ i, (pivotIntervals i).Contains (pivot i)
  positive : ∀ i, 0 < (pivotIntervals i).lower

namespace Ldl

variable {A : Matrix ν ν ℝ} (f : Ldl A)

theorem pivot_pos (i : ν) : 0 < f.pivot i := (f.positive i).trans_le (f.pivotMatch i).1

private theorem lower_injective [WellFoundedLT ν] : Function.Injective (rowMap f.lower) := by
  apply (injective_iff_map_eq_zero _).2
  intro x zero
  apply PiLp.ext
  intro i
  apply wellFounded_lt.induction i
  intro i prior
  have row := congrArg (fun v : Coordinates ν => v i) zero
  rw [lower_row f.lower f.unit f.triangular] at row
  have terms : (∑ j ∈ earlier i, f.lower i j * x j) = 0 := by
    apply Finset.sum_eq_zero
    intro j hj
    rw [prior j (Finset.mem_filter.mp hj).2]
    simp
  simpa only [terms, zero_add] using row

private theorem upper_injective [WellFoundedLT ν] : Function.Injective (rowMap f.lower).adjoint := by
  apply (injective_iff_map_eq_zero _).2
  intro x zero
  apply ext_inner_left ℝ
  intro y
  obtain ⟨u, hu⟩ := LinearMap.injective_iff_surjective.1 (f.lower_injective) y
  rw [← hu, ContinuousLinearMap.coe_coe, ← adjoint_inner_right (rowMap f.lower) u x, zero]
  simp only [inner_zero_right]

def upper [WellFoundedLT ν] : Coordinates ν ≃L[ℝ] Coordinates ν :=
  (LinearEquiv.ofInjectiveEndo (rowMap f.lower).adjoint.toLinearMap
    f.upper_injective).toContinuousLinearEquiv

private theorem upper_map [WellFoundedLT ν] : f.upper.toContinuousLinearMap = (rowMap f.lower).adjoint := by
  ext1 x
  rfl

private theorem lower_map [WellFoundedLT ν] : f.upper.toContinuousLinearMap.adjoint = rowMap f.lower := by
  rw [f.upper_map, ContinuousLinearMap.adjoint_adjoint]

theorem action [WellFoundedLT ν] (x : Coordinates ν) :
    rowMap A x = f.upper.toContinuousLinearMap.adjoint (WithLp.toLp 2 (fun i => f.pivot i * f.upper x i)) := by
  apply PiLp.ext
  intro i
  rw [f.lower_map, rowMap_apply, rowMap_apply]
  have upper_row (k : ν) : f.upper x k = ∑ j, f.lower j k * x j := by
    change f.upper.toContinuousLinearMap x k = _
    rw [f.upper_map, rowMap_adjoint]
  change (∑ j, A i j * x j) = ∑ k, f.lower i k * (f.pivot k * f.upper x k)
  simp only [upper_row, f.entries]
  simp_rw [Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm (s := (Finset.univ : Finset ν)) (t := (Finset.univ : Finset ν))]
  exact Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun j _ => by ring

theorem nonnegative [WellFoundedLT ν] (f : Ldl A) (x : Coordinates ν) : 0 ≤ inner ℝ x (rowMap A x) :=
  viscous_factor_nonnegative f.upper.toContinuousLinearMap (rowMap A) f.pivot
    (fun i => (f.pivot_pos i).le) f.action x

variable {κ : Type} [Fintype κ] [WellFoundedLT ν]

def metric (c : κ → ℝ) (positive : ∀ i, 0 < c i) : Metric (Coordinates ν) (Coordinates κ) :=
  finiteMetric f.upper f.pivot c f.pivot_pos positive

theorem mass_eq (c : κ → ℝ) (positive : ∀ i, 0 < c i) : (f.metric c positive).mass = rowMap A := by
  ext1 x
  apply ext_inner_left ℝ
  intro y
  rw [metric, finiteMetric_mass, f.action, adjoint_inner_right]
  rfl

theorem inverse_mass_apply (c : κ → ℝ) (positive : ∀ i, 0 < c i) (r : Coordinates ν) :
    rowMap A ((f.metric c positive).massInverse r) = r := by
  let s := f.metric c positive
  rw [← f.mass_eq c positive]
  change s.mass (s.massInverse r) = r
  apply ext_inner_left ℝ
  intro v
  rw [Metric.mass, ContinuousLinearMap.comp_apply, adjoint_inner_right, Metric.massInverse,
    ContinuousLinearMap.comp_apply]
  change inner ℝ (s.velocity v) (s.velocity (s.velocity.symm (s.dual r))) = _
  rw [ContinuousLinearEquiv.apply_symm_apply, Metric.dual, adjoint_inner_right]
  change inner ℝ (s.velocity.symm (s.velocity v)) r = _
  rw [ContinuousLinearEquiv.symm_apply_apply]

def forwardRow (rhs result : ν → Bounds) (i : ν) : Bounds :=
  (rhs i).sub (Interval.dot (earlier i) (f.lowerIntervals i) result)

def forward (rhs result : ν → Bounds) : Prop := ∀ i, result i = f.forwardRow rhs result i

theorem forward_contains (r y : Coordinates ν) (solves : rowMap f.lower y = r) (rhs result : ν → Bounds)
    (base : ∀ i, (rhs i).Contains (r i)) (checked : f.forward rhs result) :
    ∀ i, (result i).Contains (y i) := by
  intro i
  apply wellFounded_lt.induction i
  intro i prior
  have row := congrArg (fun x : Coordinates ν => x i) solves
  rw [lower_row f.lower f.unit f.triangular] at row
  have part := Interval.dot_contains (earlier i)
    (fun j hj => f.lowerMatch i j (Finset.mem_filter.mp hj).2)
    (fun j hj => prior j (Finset.mem_filter.mp hj).2)
  rw [checked i, forwardRow, show y i = r i - ∑ j ∈ earlier i, f.lower i j * y j by linarith only [row]]
  exact Bounds.sub_contains (base i) part

def dualSquare (result : ν → Bounds) : Bounds :=
  Bounds.sum Finset.univ (fun i => Interval.dividePositive (Interval.square (result i)) (f.pivotIntervals i))

/-- This is the actual forward interval sum for `rᵀ M⁻¹ r`. Positivity
comes from the lower interval endpoints, which also bound the divisors. -/
theorem dualSquare_contains (c : κ → ℝ) (positive : ∀ i, 0 < c i) (r : Coordinates ν)
    (rhs result : ν → Bounds) (base : ∀ i, (rhs i).Contains (r i)) (checked : f.forward rhs result) :
    (f.dualSquare result).Contains (‖(f.metric c positive).dual r‖ ^ 2) := by
  let y := f.upper.symm.toContinuousLinearMap.adjoint r
  have solve : f.upper.toContinuousLinearMap.adjoint y = r := by
    apply ext_inner_left ℝ
    intro v
    rw [adjoint_inner_right]
    change inner ℝ (f.upper v) (f.upper.symm.toContinuousLinearMap.adjoint r) = _
    simp [adjoint_inner_right]
  have bounds := f.forward_contains r y (f.lower_map ▸ solve) rhs result base checked
  rw [metric, finiteMetric_dual _ _ _ _ _ _ y solve]
  exact Bounds.sum_contains fun i _ => Interval.dividePositive_contains (Interval.square_contains (bounds i))
    (f.pivotMatch i) (f.positive i)

theorem dualQuadratic_contains (c : κ → ℝ) (positive : ∀ i, 0 < c i) (r : Coordinates ν)
    (rhs result : ν → Bounds) (base : ∀ i, (rhs i).Contains (r i)) (checked : f.forward rhs result) :
    (f.dualSquare result).Contains (inner ℝ r ((f.metric c positive).massInverse r)) := by
  let s := f.metric c positive
  have quadratic : inner ℝ r (s.massInverse r) = ‖s.dual r‖ ^ 2 := by
    rw [Metric.massInverse, ContinuousLinearMap.comp_apply, ← ContinuousLinearMap.adjoint_inner_left]
    change inner ℝ (s.dual r) (s.dual r) = _
    exact real_inner_self_eq_norm_sq _
  rw [quadratic]
  exact f.dualSquare_contains c positive r rhs result base checked

end Ldl
end Factor

section Elimination

variable {n : ℕ}

/-- The uneliminated lower triangle after the first `k` rank-one updates.
Only entries with `k ≤ j ≤ i` are read in the check. -/
private def schur {α : Type} (update : α → α → α → α → α) (A : Matrix (Fin n) (Fin n) α) :
    ℕ → Matrix (Fin n) (Fin n) α
  | 0 => A
  | k + 1 => fun i j =>
    if hk : k < n then
      let t : Fin n := ⟨k, hk⟩
      let rows := schur update A k
      update (rows i j) (rows i t) (rows t t) (rows j t)
    else schur update A k i j

private theorem schur_next {α : Type} (update : α → α → α → α → α) (A : Matrix (Fin n) (Fin n) α)
    (t i j : Fin n) :
    schur update A (t.val + 1) i j = update (schur update A t.val i j) (schur update A t.val i t)
      (schur update A t.val t t) (schur update A t.val j t) := by
  simp [schur, t.isLt]

private def eliminate (entry column pivot other : ℝ) : ℝ := entry - column / pivot * other

private def eliminateInterval (entry column pivot other : Bounds) : Bounds :=
  entry.sub (Interval.mul (Interval.dividePositive column pivot) other)

namespace Ldl

def schurPivotIntervals (input : Matrix (Fin n) (Fin n) Bounds) (i : Fin n) : Bounds :=
  schur eliminateInterval input i.val i i

private def schurPivot (A : Matrix (Fin n) (Fin n) ℝ) (i : Fin n) : ℝ :=
  schur eliminate A i.val i i

def schurLowerIntervals (input : Matrix (Fin n) (Fin n) Bounds) (i j : Fin n) : Bounds :=
  Interval.dividePositive (schur eliminateInterval input j.val i j) (schurPivotIntervals input j)

private def schurLower (A : Matrix (Fin n) (Fin n) ℝ) (i j : Fin n) : ℝ :=
  if j < i then schur eliminate A j.val i j / schurPivot A j else if i = j then 1 else 0

private theorem schurLower_lt (A : Matrix (Fin n) (Fin n) ℝ) {i j : Fin n} (before : j < i) :
    schurLower A i j = schur eliminate A j.val i j / schurPivot A j := by simp [schurLower, before]

private theorem schurLower_unit (A : Matrix (Fin n) (Fin n) ℝ) (i : Fin n) : schurLower A i i = 1 := by
  simp [schurLower]

private theorem schurLower_above (A : Matrix (Fin n) (Fin n) ℝ) {i j : Fin n} (above : i < j) :
    schurLower A i j = 0 := by simp [schurLower, not_lt_of_ge above.le, ne_of_lt above]

private theorem schur_contains (A : Matrix (Fin n) (Fin n) ℝ) (input : Matrix (Fin n) (Fin n) Bounds)
    (matched : ∀ i j, j ≤ i → (input i j).Contains (A i j))
    (positive : ∀ i, 0 < (schurPivotIntervals input i).lower)
    (k : ℕ) {i j : Fin n} (next : k ≤ j.val) (below : j ≤ i) :
    (schur eliminateInterval input k i j).Contains (schur eliminate A k i j) := by
  induction k generalizing i j with
  | zero => exact matched i j below
  | succ k ih =>
    let t : Fin n := ⟨k, lt_of_lt_of_le (Nat.lt_of_succ_le next) j.isLt.le⟩
    have tj : t < j := Nat.lt_of_succ_le next
    rw [show k + 1 = t.val + 1 from rfl, schur_next, schur_next]
    exact Bounds.sub_contains (ih (Nat.le_of_succ_le next) below)
      (Interval.mul_contains (Interval.dividePositive_contains (ih le_rfl (tj.le.trans below))
        (ih le_rfl le_rfl) (positive t)) (ih le_rfl tj.le))

private def previousColumns (n k : ℕ) : Finset (Fin n) := Finset.univ.filter (fun j => j.val < k)

private theorem previousColumns_succ (t : Fin n) : previousColumns n (t.val + 1) = insert t (previousColumns n t.val) := by
  ext j
  simp only [previousColumns, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Fin.ext_iff]
  omega

private theorem schur_sum (A : Matrix (Fin n) (Fin n) ℝ) (positive : ∀ i, 0 < schurPivot A i)
    (k : ℕ) {i j : Fin n} (next : k ≤ j.val) (below : j ≤ i) :
    A i j = (∑ t ∈ previousColumns n k, schurLower A i t * schurPivot A t * schurLower A j t) + schur eliminate A k i j := by
  induction k with
  | zero => simp [previousColumns, schur]
  | succ k ih =>
    let t : Fin n := ⟨k, lt_of_lt_of_le (Nat.lt_of_succ_le next) j.isLt.le⟩
    have tj : t < j := Nat.lt_of_succ_le next
    have entry := ih (Nat.le_of_succ_le next)
    have term : schurLower A i t * schurPivot A t * schurLower A j t =
        schur eliminate A k i t / schurPivot A t * schur eliminate A k j t := by
      rw [schurLower_lt A (tj.trans_le below), schurLower_lt A tj, mul_assoc,
        mul_div_cancel₀ _ (positive t).ne']
    rw [show k + 1 = t.val + 1 from rfl, previousColumns_succ, Finset.sum_insert (by simp [previousColumns]),
      schur_next, eliminate, term, entry]
    have pivot : schur eliminate A k t t = schurPivot A t := rfl
    rw [pivot]
    ring

private theorem schur_entries_le (A : Matrix (Fin n) (Fin n) ℝ) (positive : ∀ i, 0 < schurPivot A i)
    {i j : Fin n} (below : j ≤ i) : A i j = ∑ t, schurLower A i t * schurPivot A t * schurLower A j t := by
  rw [schur_sum A positive j.val le_rfl below, previousColumns, Finset.sum_filter,
    ← show (∑ t, if t = j then schur eliminate A j.val i j else 0) = schur eliminate A j.val i j by simp,
    ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro t _
  rcases lt_trichotomy t j with before | same | after
  · simp [show t.val < j.val from before, ne_of_lt before]
  · subst t
    simp only [lt_self_iff_false, if_false, if_true, zero_add, schurLower_unit, mul_one]
    rcases lt_or_eq_of_le below with before | same
    · rw [schurLower_lt A before, div_mul_cancel₀ _ (positive j).ne']
    · subst j
      rw [schurLower_unit, one_mul]
      rfl
  · simp [show ¬t.val < j.val from not_lt_of_ge after.le, ne_of_gt after, schurLower_above A after]

/-- Every accepted interval pivot and previously checked Schur row yields
the exact `L D Lᵀ` identity and the interval coefficients used by forward
substitution. Symmetry and entry enclosure are checked on input. -/
def ofSchur (A : Matrix (Fin n) (Fin n) ℝ) (input : Matrix (Fin n) (Fin n) Bounds)
    (matched : ∀ i j, j ≤ i → (input i j).Contains (A i j))
    (symmetric : ∀ i j, A i j = A j i) (positive : ∀ i, 0 < (schurPivotIntervals input i).lower) : Ldl A where
  lower := schurLower A
  pivot := schurPivot A
  unit := schurLower_unit A
  triangular := fun _ _ => schurLower_above A
  entries := by
    have pos (i : Fin n) : 0 < schurPivot A i :=
      (positive i).trans_le (schur_contains A input matched positive i.val le_rfl le_rfl).1
    intro i j
    rcases le_total j i with below | above
    · exact schur_entries_le A pos below
    · rw [symmetric i j, schur_entries_le A pos above]
      exact Finset.sum_congr rfl fun _ _ => by ring
  lowerIntervals := schurLowerIntervals input
  pivotIntervals := schurPivotIntervals input
  lowerMatch := by
    intro i j before
    rw [schurLower_lt A before]
    exact Interval.dividePositive_contains (schur_contains A input matched positive j.val le_rfl before.le)
      (schur_contains A input matched positive j.val le_rfl le_rfl) (positive j)
  pivotMatch := fun i => schur_contains A input matched positive i.val le_rfl le_rfl
  positive := positive

end Ldl
end Elimination
end
end Navier.FreeSurfaceResponseCurl.WetVolume

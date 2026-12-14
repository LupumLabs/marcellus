import Max.BackwardEuler.BackwardEulerMomentAnchors
import Mathlib.Data.Int.Interval
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Data.Rat.Lemmas

/-! # Singleton power boxes for exact fitted Euler anchors

With nonnegative mixing the width of a mixed coordinate is the weighted
sum of the physical widths. Full row use therefore identifies every power
box that must collapse. The reduced denominator characterizes exactly when
the mathematical directed binary powering operation has a singleton result.
-/

namespace Max.BackwardEulerMomentEnclosure

open scoped BigOperators

set_option autoImplicit false

variable {p : ℕ}

/-- A rational whose reduced denominator divides the grid size has an
integer grid numerator. -/
theorem scaled_integer_of_den_dvd {x : ℚ} (h : x.den ∣ 2 ^ p) :
    ∃ z : ℤ, (gridSize p : ℚ) * x = z := by
  obtain ⟨k, hk⟩ := h
  have hg : (gridSize p : ℚ) = (x.den : ℚ) * k := by
    simpa [gridSize] using (congrArg (fun t : ℕ => (t : ℚ)) hk)
  refine ⟨(k : ℤ) * x.num, ?_⟩
  have num : x * x.den = x.num :=
    ((div_eq_iff (Nat.cast_ne_zero.mpr x.den_nz)).mp (Rat.num_div_den x)).symm
  rw [hg, Int.cast_mul, Int.cast_natCast]
  calc
    _ = (k : ℚ) * (x * x.den) := by ring
    _ = _ := by rw [num]

private theorem exact_of_rounds {A : DyadicInterval p} {x : ℚ}
    (lo : A.lo = ⌊(gridSize p : ℚ) * x⌋) (hi : A.hi = ⌈(gridSize p : ℚ) * x⌉)
    (onGrid : x.den ∣ 2 ^ p) : A.lower = x ∧ A.upper = x := by
  obtain ⟨z, hz⟩ := scaled_integer_of_den_dvd onGrid
  rw [hz, Int.floor_intCast] at lo
  rw [hz, Int.ceil_intCast] at hi
  have gridPos : (0 : ℚ) < gridSize p := Int.cast_pos.mpr (gridSize_pos p)
  have hx : (z : ℚ) / gridSize p = x :=
    (div_eq_iff gridPos.ne').mpr (by simpa only [mul_comm] using hz.symm)
  simpa only [DyadicInterval.lower, DyadicInterval.upper, lo, hi] using And.intro hx hx

private theorem mul_exact {A B : DyadicInterval p} {x y : ℚ}
    (hx : A.lower = x ∧ A.upper = x) (hy : B.lower = y ∧ B.upper = y)
    (onGrid : (x * y).den ∣ 2 ^ p) :
    (A.mul B).lower = x * y ∧ (A.mul B).upper = x * y := by
  apply exact_of_rounds _ _ onGrid
  · simpa only [hx.1, hy.1] using A.mul_lo B
  · simpa only [hx.2, hy.2] using A.mul_hi B

private theorem powWithCount_exact (A : DyadicInterval p) {x : ℚ}
    (base : A.lower = x ∧ A.upper = x) (d : ℕ)
    (onGrid : ∀ e ≤ d, (x ^ e).den ∣ 2 ^ p) :
    (A.powWithCount d).1.lower = x ^ d ∧ (A.powWithCount d).1.upper = x ^ d := by
  induction d using Nat.strong_induction_on with
  | h d ih =>
    by_cases zero : d = 0
    · simp [zero]
    by_cases one : d = 1
    · simpa [one] using base
    let half := (A.powWithCount (d / 2)).1
    have hhalf : half.lower = x ^ (d / 2) ∧ half.upper = x ^ (d / 2) :=
      ih _ (by omega) (fun e he => onGrid e (by omega))
    have hsquare : (half.mul half).lower = x ^ (d / 2 + d / 2) ∧
        (half.mul half).upper = x ^ (d / 2 + d / 2) := by
      rw [pow_add]
      exact mul_exact hhalf hhalf (by rw [← pow_add]; exact onGrid _ (by omega))
    by_cases even : d % 2 = 0
    · have result : (A.powWithCount d).1 = half.mul half := by
        rw [DyadicInterval.powWithCount, if_neg zero, if_neg one, if_pos even]
      rw [result]
      simpa only [show d / 2 + d / 2 = d by omega] using hsquare
    · have result : (A.powWithCount d).1 = (half.mul half).mul A := by
        rw [DyadicInterval.powWithCount, if_neg zero, if_neg one, if_neg even]
      have hd : d / 2 + d / 2 + 1 = d := by omega
      rw [result]
      have last := mul_exact hsquare base (by rw [← pow_succ, hd]; exact onGrid d le_rfl)
      simpa only [← pow_succ, hd] using last

/-- Every singleton enclosure on a grid restricts the denominator of its
contained rational, regardless of the order that produced the enclosure. -/
theorem DyadicInterval.den_dvd_of_width_eq_zero (A : DyadicInterval p) {x : ℚ}
    (contained : A.Contains x) (zero : A.width = 0) : x.den ∣ 2 ^ p := by
  have equal : A.upper = A.lower := sub_eq_zero.mp zero
  have hx : x = A.lower := le_antisymm (contained.2.trans_eq equal) contained.1
  change x = (A.lo : ℚ) / gridSize p at hx
  rw [← Rat.divInt_eq_div] at hx
  have divides := Rat.den_dvd A.lo (gridSize p)
  rw [← hx] at divides
  exact Int.natCast_dvd_natCast.mp (by simpa [gridSize] using divides)

/-- The reduced denominator of the exact power completely determines singleton
powering on the uniform grid, including degree zero and the endpoint nodes. -/
theorem power_width_eq_zero_iff (p : ℕ) (x : ℚ) (hx₀ : 0 ≤ x) (hx₁ : x ≤ 1) (d : ℕ) :
    (power p x hx₀ hx₁ d).width = 0 ↔ x.den ^ d ∣ 2 ^ p := by
  constructor
  · intro zero
    simpa only [Rat.den_pow] using
      DyadicInterval.den_dvd_of_width_eq_zero _ (power_contains p x hx₀ hx₁ d) zero
  · intro divides
    by_cases zero : d = 0
    · simp [zero]
    by_cases left : x = 0
    · simp [power, powerWithCount, zero, left]
    by_cases right : x = 1
    · simp [power, powerWithCount, zero, right]
    have onGrid (e : ℕ) (he : e ≤ d) : (x ^ e).den ∣ 2 ^ p := by
      rw [Rat.den_pow]
      exact (pow_dvd_pow x.den he).trans divides
    have base := exact_of_rounds (DyadicInterval.ofRat_lo p x hx₀ hx₁)
      (DyadicInterval.ofRat_hi p x hx₀ hx₁) ((dvd_pow_self x.den zero).trans divides)
    have exact := powWithCount_exact _ base d onGrid
    simp only [power, powerWithCount, if_neg zero, if_neg left, if_neg right,
      DyadicInterval.width, exact.1, exact.2, sub_self]

/-- At positive degree the reduced base denominator is dyadic and its exponent
times the requested degree must fit inside the precision. -/
theorem power_width_eq_zero_iff_den_eq_two_pow (p : ℕ) (x : ℚ) (hx₀ : 0 ≤ x)
    (hx₁ : x ≤ 1) {d : ℕ} (positive : 0 < d) :
    (power p x hx₀ hx₁ d).width = 0 ↔ ∃ h : ℕ, x.den = 2 ^ h ∧ h * d ≤ p := by
  rw [power_width_eq_zero_iff]
  constructor
  · intro hd
    obtain ⟨h, _, hh⟩ := (Nat.dvd_prime_pow Nat.prime_two).mp
      ((dvd_pow_self x.den positive.ne').trans hd)
    refine ⟨h, hh, ?_⟩
    rwa [hh, ← pow_mul, Nat.pow_dvd_pow_iff_le_right (by decide : 1 < 2)] at hd
  · rintro ⟨h, hh, bound⟩
    rw [hh, ← pow_mul]
    exact pow_dvd_pow 2 bound

/-- The full list of eligible rational nodes is the coarser dyadic grid
with exponent `p / d`, intersected with the submitted support window. -/
theorem power_width_eq_zero_iff_den_dvd_grid (p : ℕ) (x : ℚ) (hx₀ : 0 ≤ x)
    (hx₁ : x ≤ 1) {d : ℕ} (positive : 0 < d) :
    (power p x hx₀ hx₁ d).width = 0 ↔ x.den ∣ 2 ^ (p / d) := by
  rw [power_width_eq_zero_iff_den_eq_two_pow p x hx₀ hx₁ positive, Nat.dvd_prime_pow Nat.prime_two]
  constructor
  · rintro ⟨h, hh, bound⟩
    exact ⟨h, (Nat.le_div_iff_mul_le positive).mpr bound, hh⟩
  · rintro ⟨h, bound, hh⟩
    exact ⟨h, hh, (Nat.le_div_iff_mul_le positive).mp bound⟩

/-- Above the grid exponent, every strictly interior node has positive width. -/
theorem power_width_pos_of_precision_lt_degree (p : ℕ) (x : ℚ) (hx₀ : 0 < x)
    (hx₁ : x < 1) {d : ℕ} (high : p < d) : 0 < (power p x hx₀.le hx₁.le d).width := by
  apply lt_of_le_of_ne (sub_nonneg.mpr (power p x hx₀.le hx₁.le d).lower_le_upper)
  intro equal
  have divides := (power_width_eq_zero_iff_den_dvd_grid p x hx₀.le hx₁.le
    (Nat.zero_le p |>.trans_lt high)).mp equal.symm
  rw [Nat.div_eq_of_lt high, pow_zero, Nat.dvd_one] at divides
  have hx := (Rat.den_eq_one_iff x).mp divides
  have pos : (0 : ℤ) < x.num := by exact_mod_cast hx.trans_gt hx₀
  have lt : x.num < (1 : ℤ) := by exact_mod_cast hx.trans_lt hx₁
  omega

/-- Widths add under nonnegative mixing, so an exact mixed box has exact
endpoints at each physical node of positive weight, and conversely. -/
theorem weightedBounds_eq_iff {ι : Type*} [Fintype ι] (w : ι → ℚ) (A : ι → DyadicInterval p)
    (nonneg : ∀ k, 0 ≤ w k) :
    (weightedBounds w A).1 = (weightedBounds w A).2 ↔ ∀ k, 0 < w k → (A k).width = 0 := by
  have width : (weightedBounds w A).2 - (weightedBounds w A).1 = ∑ k, w k * (A k).width := by
    simp only [weightedBounds, DyadicInterval.width, mul_sub, Finset.sum_sub_distrib]
  have nonnegative (k : ι) : 0 ≤ w k * (A k).width :=
    mul_nonneg (nonneg k) (sub_nonneg.mpr (A k).lower_le_upper)
  constructor
  · intro equal k positive
    have zero : ∑ k, w k * (A k).width = 0 := by rw [← width, equal, sub_self]
    exact (mul_eq_zero.mp ((Finset.sum_eq_zero_iff_of_nonneg (fun k _ => nonnegative k)).mp
      zero k (Finset.mem_univ k))).resolve_left positive.ne'
  · intro collapsed
    apply Eq.symm
    apply sub_eq_zero.mp
    rw [width]
    refine Finset.sum_eq_zero fun k _ => ?_
    rcases (nonneg k).eq_or_lt with h | h
    · rw [← h, zero_mul]
    · rw [collapsed k h, mul_zero]

end Max.BackwardEulerMomentEnclosure

namespace Max.BackwardEulerMomentAnchors.Certificate

open Max.BackwardEulerMomentEnclosure
open Matrix
open scoped BigOperators

set_option autoImplicit false

variable {m n : ℕ} {b : ℚ}

/-- A single fitted coordinate has zero error exactly when it equals the true
moment and each positively weighted physical power box has zero width. -/
theorem coordinateError_eq_zero_iff (c : Certificate n m) (t : NodeTable n b)
    (d : Fin m → ℕ) (j : Fin (m + 1)) (i : Fin m) (nonneg : ∀ k, 0 ≤ c.mix k j) :
    c.coordinateError t d j i = 0 ↔ c.fitted i.succ j = c.trueAnchors t d i.succ j ∧
      ∀ k, 0 < c.mix k j → (power c.precision (t.node k) (t.node_nonneg k)
        (t.node_le_one k) (d i)).width = 0 := by
  let A k := power c.precision (t.node k) (t.node_nonneg k) (t.node_le_one k) (d i)
  let bounds := weightedBounds (fun k => c.mix k j) A
  have moment : (∑ k, c.mix k j * t.node k ^ d i) = c.trueAnchors t d i.succ j := by
    simp only [trueAnchors, Matrix.mul_apply, powerMatrix, Fin.cases_succ, mul_comm]
  obtain ⟨lo, hi⟩ := weightedBounds_contains (fun k => c.mix k j) (fun k => t.node k ^ d i)
    A nonneg (fun k => power_contains _ _ _ _ _)
  rw [moment] at lo hi
  change bounds.1 ≤ c.trueAnchors t d i.succ j at lo
  change c.trueAnchors t d i.succ j ≤ bounds.2 at hi
  change max (c.fitted i.succ j - bounds.1) (bounds.2 - c.fitted i.succ j) = 0 ↔ _
  constructor
  · intro zero
    have le := (max_le_iff.mp zero.le)
    have fit : c.fitted i.succ j = c.trueAnchors t d i.succ j := by linarith only [le.1, le.2, lo, hi]
    have equal : bounds.1 = bounds.2 := by linarith only [le.1, le.2, lo, hi]
    exact ⟨fit, (weightedBounds_eq_iff _ A nonneg).mp equal⟩
  · rintro ⟨fit, widths⟩
    have equal : bounds.1 = bounds.2 := (weightedBounds_eq_iff _ A nonneg).mpr widths
    have exact : c.trueAnchors t d i.succ j = bounds.1 := le_antisymm (hi.trans_eq equal.symm) lo
    rw [fit, exact, equal, sub_self, max_self]

/-- Full row use recovers the physical singleton boxes from the fitted
coordinate checks without a normalization or inverse hypothesis. -/
theorem node_power_width_eq_zero_of_zero_errors (c : Certificate n m) (t : NodeTable n b)
    (d : Fin m → ℕ) (nonneg : ∀ k j, 0 ≤ c.mix k j) (used : ∀ k, 0 < ∑ j, c.mix k j)
    (zero : ∀ j i, c.coordinateError t d j i = 0) (k : Fin n) (i : Fin m) :
    (power c.precision (t.node k) (t.node_nonneg k) (t.node_le_one k) (d i)).width = 0 := by
  obtain ⟨j, _, pos⟩ := (Finset.sum_pos_iff_of_nonneg (fun j _ => nonneg k j)).mp (used k)
  exact ((c.coordinateError_eq_zero_iff t d j i (fun l => nonneg l j)).mp (zero j i)).2 k pos

/-- With stochastic columns and full node use, the fit and the support
completely determine zero error. Each positive degree restricts every node. -/
theorem zero_errors_iff_fitted_eq_and_den_dvd (c : Certificate n m) (t : NodeTable n b)
    (d : Fin m → ℕ) (nonneg : ∀ k j, 0 ≤ c.mix k j) (stochastic : ∀ j, ∑ k, c.mix k j = 1)
    (used : ∀ k, 0 < ∑ j, c.mix k j) (first : ∀ j, c.fitted 0 j = 1) :
    (∀ j i, c.coordinateError t d j i = 0) ↔
      c.fitted = c.trueAnchors t d ∧ ∀ k i, (t.node k).den ^ d i ∣ 2 ^ c.precision := by
  constructor
  · intro zero
    have coords (j i) := (c.coordinateError_eq_zero_iff t d j i (fun k => nonneg k j)).mp (zero j i)
    constructor
    · ext i j
      induction i using Fin.cases with
      | zero => simpa only [trueAnchors, Matrix.mul_apply, powerMatrix, Fin.cases_zero, one_mul,
          first] using (stochastic j).symm
      | succ i => exact (coords j i).1
    · intro k i
      exact (power_width_eq_zero_iff _ _ _ _ _).mp
        (c.node_power_width_eq_zero_of_zero_errors t d nonneg used zero k i)
  · rintro ⟨fit, grid⟩ j i
    apply (c.coordinateError_eq_zero_iff t d j i (fun k => nonneg k j)).mpr
    exact ⟨congrFun (congrFun fit i.succ) j, fun k _ => (power_width_eq_zero_iff _ _ _ _ _).mpr
      (grid k i)⟩

/-- At a positive cutoff and with two or more distinct nodes, a single degree
above the grid exponent excludes an exact fit for both pure and mixed records. -/
theorem degree_le_precision_of_zero_errors (c : Certificate n m) (t : NodeTable n b)
    (d : Fin m → ℕ) (positive : 0 < b) (two : 1 < n) (nonneg : ∀ k j, 0 ≤ c.mix k j)
    (used : ∀ k, 0 < ∑ j, c.mix k j) (zero : ∀ j i, c.coordinateError t d j i = 0) (i : Fin m) :
    d i ≤ c.precision := by
  let k : Fin n := ⟨0, by omega⟩
  let k' : Fin n := ⟨1, two⟩
  have left : 0 < t.node k := positive.trans_le (t.support k).1
  have right : t.node k < 1 := (t.ordered (show k < k' from Nat.zero_lt_one)).trans_le (t.node_le_one k')
  have single := c.node_power_width_eq_zero_of_zero_errors t d nonneg used zero k i
  exact le_of_not_gt fun high =>
    (power_width_pos_of_precision_lt_degree c.precision (t.node k) left right high).ne' single

/-- At each positive degree, the cutoff and precision bound the cardinality
of every fully used exact node table by the number of eligible grid points
in the closed support window. -/
theorem node_count_le_of_zero_errors (c : Certificate n m) (t : NodeTable n b) (d : Fin m → ℕ)
    (nonneg : ∀ k j, 0 ≤ c.mix k j) (used : ∀ k, 0 < ∑ j, c.mix k j)
    (zero : ∀ j i, c.coordinateError t d j i = 0) (i : Fin m) (positive : 0 < d i) :
    let Q := gridSize (c.precision / d i)
    n ≤ (Q + 1 - ⌈(Q : ℚ) * b⌉).toNat := by
  let Q := gridSize (c.precision / d i)
  have hQ : (0 : ℚ) < Q := Int.cast_pos.mpr (gridSize_pos _)
  have ticks (k : Fin n) : ∃ z : ℤ, (Q : ℚ) * t.node k = z :=
    scaled_integer_of_den_dvd ((power_width_eq_zero_iff_den_dvd_grid _ _ _ _ positive).mp
      (c.node_power_width_eq_zero_of_zero_errors t d nonneg used zero k i))
  choose z hz using ticks
  have fits (k : Fin n) : z k ∈ Finset.Icc ⌈(Q : ℚ) * b⌉ Q := by
    rw [Finset.mem_Icc, Int.ceil_le]
    constructor
    · rw [← hz]
      exact mul_le_mul_of_nonneg_left (t.support k).1 hQ.le
    · exact_mod_cast (hz k).symm.trans_le (mul_le_of_le_one_right hQ.le (t.node_le_one k))
  have inj : Function.Injective z := by
    intro j k equal
    apply t.ordered.injective
    apply mul_left_cancel₀ hQ.ne'
    rw [hz, hz, equal]
  have count := Finset.card_le_card_of_injOn (s := Finset.univ) z (fun k _ => fits k) inj.injOn
  simpa only [Finset.card_univ, Fintype.card_fin, Int.card_Icc] using count

/-- Turn a square mixing table into a pure exact fit on the same ordered
nodes. Multiplying the submitted mixing and inverse matrices gives the
pure inverse, using rational arithmetic. -/
def pureOnSameNodes (c : Certificate (m + 1) m) (t : NodeTable (m + 1) b) (d : Fin m → ℕ) :
    Certificate (m + 1) m where
  mix := 1
  fitted := powerMatrix t d
  inverse := c.mix * c.inverse
  radius := 0
  precision := c.precision

/-- With as many physical nodes as anchor columns, a strict mixed singleton
fit gives a strict pure singleton fit at the very same precision and nodes.
The new barycentric weights are the old physical masses. The statement
uses unbounded rationals for the product defining the pure inverse. -/
theorem pure_on_same_nodes_of_zero_errors (c : Certificate (m + 1) m) (t : NodeTable (m + 1) b)
    (d : Fin m → ℕ) (a : Fin m → ℚ) (nonneg : ∀ k j, 0 ≤ c.mix k j)
    (stochastic : ∀ j, ∑ k, c.mix k j = 1) (used : ∀ k, 0 < ∑ j, c.mix k j)
    (first : ∀ j, c.fitted 0 j = 1) (inv : c.fitted * c.inverse = 1)
    (pos : ∀ j, 0 < c.fittedMass a j) (zero : ∀ j i, c.coordinateError t d j i = 0) :
    let q := c.pureOnSameNodes t d
    q.fitted * q.inverse = 1 ∧ q.fittedMass a = c.mass t d a ∧
      (∀ j, 0 < q.fittedMass a j) ∧ (∀ j i, q.coordinateError t d j i = 0) ∧ q.ExactLaw t d a := by
  let q := c.pureOnSameNodes t d
  obtain ⟨fit, grid⟩ := (c.zero_errors_iff_fitted_eq_and_den_dvd t d nonneg stochastic used first).mp zero
  have trueInv : c.trueAnchors t d * c.inverse = 1 := fit ▸ inv
  have inverse : q.fitted * q.inverse = 1 := by
    change powerMatrix t d * (c.mix * c.inverse) = 1
    rw [← Matrix.mul_assoc]
    exact trueInv
  have weights : q.fittedMass a = c.mass t d a := by
    change (c.mix * c.inverse) *ᵥ targetVector a = c.mix *ᵥ ((c.trueAnchors t d)⁻¹ *ᵥ targetVector a)
    rw [Matrix.inv_eq_right_inv trueInv, Matrix.mulVec_mulVec]
  have original := c.exact_law_of_zero_error t d a nonneg stochastic used first inv pos zero
  have positive (j) : 0 < q.fittedMass a j := weights ▸ original.mass_pos j
  have nn (k j) : 0 ≤ q.mix k j := by
    change 0 ≤ (1 : Matrix _ _ ℚ) k j
    simp only [Matrix.one_apply]
    split <;> norm_num
  have columns (j) : ∑ k, q.mix k j = 1 := by simp [q, pureOnSameNodes, Matrix.one_apply]
  have rows (k) : 0 < ∑ j, q.mix k j := by simp [q, pureOnSameNodes, Matrix.one_apply]
  have top (j) : q.fitted 0 j = 1 := rfl
  have exact := (q.zero_errors_iff_fitted_eq_and_den_dvd t d nn columns rows top).mpr
    ⟨by simp [q, pureOnSameNodes, trueAnchors], grid⟩
  exact ⟨inverse, weights, positive, exact,
    q.exact_law_of_zero_error t d a nn columns rows top inverse positive exact⟩

/-- info: 'Max.BackwardEulerMomentAnchors.Certificate.zero_errors_iff_fitted_eq_and_den_dvd' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms zero_errors_iff_fitted_eq_and_den_dvd

/-- info: 'Max.BackwardEulerMomentAnchors.Certificate.degree_le_precision_of_zero_errors' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms degree_le_precision_of_zero_errors

/-- info: 'Max.BackwardEulerMomentAnchors.Certificate.pure_on_same_nodes_of_zero_errors' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms pure_on_same_nodes_of_zero_errors

end Max.BackwardEulerMomentAnchors.Certificate

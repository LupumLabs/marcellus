import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.Field.Basic
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! The exact signed observation increment across a frozen evolution window. -/

namespace Navier.FrozenTraceReplay

open scoped BigOperators

set_option autoImplicit false
set_option warningAsError true

variable {K : Type*} [Field K]

private def windowAlpha (d q m : ℕ → K) (lam h : K) (r : ℕ) : K :=
  h / d (r - 1) * lam * (1 / 4 + q r * m (r - 1))

private def windowBeta (d q m : ℕ → K) (lam h : K) (r : ℕ) : K :=
  h / d r * lam * (1 / 4 - q r * m r)

/-- The prescribed matrix on nodes 0 through N. Its endpoint rows are identities. -/
def frozenWindowEntry (N : ℕ) (d q m : ℕ → K) (lam h : K) (r i : ℕ) : K :=
  (if r = i then 1 else 0) +
    if 0 < r ∧ r < N then
      (if r = i + 1 then windowAlpha d q m lam h r else 0) +
      (if r + 1 = i then windowBeta d q m lam h r else 0) -
      (if r = i then windowAlpha d q m lam h r + windowBeta d q m lam h r else 0)
    else 0

theorem frozenWindowEntry_eq_identity_of_endpoint {N r : ℕ} (endpoint : r = 0 ∨ r = N)
    (d q m : ℕ → K) (lam h : K) (i : ℕ) :
    frozenWindowEntry N d q m lam h r i = (if r = i then 1 else 0) := by
  rcases endpoint with rfl | rfl <;> simp [frozenWindowEntry]

/-- The row ℓ(P(h)-I) computed from the full observation, including its endpoint weights. -/
def windowRowIncrement (N : ℕ) (d q m ℓ : ℕ → K) (lam h : K) (i : ℕ) : K :=
  ∑ r ∈ Finset.range (N + 1), ℓ r *
    (frozenWindowEntry N d q m lam h r i - if r = i then 1 else 0)

/-- The interior observation extended by zero for the flux bookkeeping. -/
def interiorObservation (N : ℕ) (ℓ : ℕ → K) (i : ℕ) : K :=
  if 0 < i ∧ i < N then ℓ i else 0

def windowSlope (d p : ℕ → K) (i : ℕ) : K := (p (i + 1) - p i) / d i

def windowWeightedSum (d q p : ℕ → K) (i : ℕ) : K :=
  (q (i + 1) * p (i + 1) + q i * p i) / d i

def windowFlux (d q m p : ℕ → K) (lam h : K) (i : ℕ) : K :=
  lam * h * (windowSlope d p i / 4 + windowWeightedSum d q p i * m i)

private theorem windowFlux_eq_transfer (d q m p : ℕ → K) (lam h : K) (i : ℕ) :
    windowFlux d q m p lam h i =
      p (i + 1) * windowAlpha d q m lam h (i + 1) - p i * windowBeta d q m lam h i := by
  simp only [windowFlux, windowSlope, windowWeightedSum, windowAlpha, windowBeta,
    Nat.add_sub_cancel, div_eq_mul_inv]
  ring

/-- T3. The signed increment in each interior column is the right cell transfer
minus the left cell transfer, including the columns adjacent to pinned endpoints. -/
theorem windowRowIncrement_eq {N i : ℕ} (positive : 0 < i) (interior : i < N)
    (d q m ℓ : ℕ → K) (lam h : K) :
    windowRowIncrement N d q m ℓ lam h i =
      windowFlux d q m (interiorObservation N ℓ) lam h i -
        windowFlux d q m (interiorObservation N ℓ) lam h (i - 1) := by
  let p := interiorObservation N ℓ
  let α := windowAlpha d q m lam h
  let β := windowBeta d q m lam h
  have rightIndex (r : ℕ) : r + 1 = i ↔ r = i - 1 := by omega
  have leftIn : i - 1 ∈ Finset.range (N + 1) := Finset.mem_range.mpr (by omega)
  have centerIn : i ∈ Finset.range (N + 1) := Finset.mem_range.mpr (by omega)
  have rightIn : i + 1 ∈ Finset.range (N + 1) := Finset.mem_range.mpr (by omega)
  calc
    _ = ∑ r ∈ Finset.range (N + 1),
          ((if r = i + 1 then p r * α r else 0) +
           (if r = i - 1 then p r * β r else 0) -
           (if r = i then p r * (α r + β r) else 0)) := by
        apply Finset.sum_congr rfl
        intro r _
        simp only [frozenWindowEntry, add_sub_cancel_left, rightIndex, p, interiorObservation]
        by_cases rowInterior : 0 < r ∧ r < N
        · simp only [if_pos rowInterior, α, β, mul_sub, mul_add, mul_ite_zero]
        · simp only [if_neg rowInterior, mul_zero, zero_mul, ite_self, add_zero, sub_zero]
    _ = p (i + 1) * α (i + 1) + p (i - 1) * β (i - 1) -
          p i * (α i + β i) := by
        rw [Finset.sum_sub_distrib, Finset.sum_add_distrib]
        simp [leftIn, centerIn, rightIn]
    _ = _ := by
        have previous : i - 1 + 1 = i := by omega
        simp only [windowFlux_eq_transfer, previous, p, α, β]
        ring

variable [LinearOrder K] [IsStrictOrderedRing K]

/-- Variation of a cell array on cells 0, …, N-1. -/
def cellVariation (N : ℕ) (a : ℕ → K) : K :=
  ∑ i ∈ Finset.Ico 1 N, |a i - a (i - 1)|

/-- T4. The interior row one-norm is controlled by adjacent cell variation. Bmax
and mmax may be any upper bounds on the absolute cell values. -/
theorem windowRowIncrement_l1_le (N : ℕ) (d q m ℓ : ℕ → K) (lam h Bmax mmax : K)
    (scaleNonneg : 0 ≤ lam * h)
    (boundB : ∀ i < N, |windowWeightedSum d q (interiorObservation N ℓ) i| ≤ Bmax)
    (boundM : ∀ i < N, |m i| ≤ mmax) :
    (∑ i ∈ Finset.Ico 1 N, |windowRowIncrement N d q m ℓ lam h i|) ≤
      lam * h * (cellVariation N (windowSlope d (interiorObservation N ℓ)) / 4 +
        Bmax * cellVariation N m +
        mmax * cellVariation N (windowWeightedSum d q (interiorObservation N ℓ))) := by
  let A := windowSlope d (interiorObservation N ℓ)
  let B := windowWeightedSum d q (interiorObservation N ℓ)
  calc
    _ ≤ ∑ i ∈ Finset.Ico 1 N, lam * h *
          (|A i - A (i - 1)| / 4 + Bmax * |m i - m (i - 1)| +
            mmax * |B i - B (i - 1)|) := by
        refine Finset.sum_le_sum fun i membership => ?_
        obtain ⟨oneLe, beforeEnd⟩ := Finset.mem_Ico.mp membership
        have positive : 0 < i := oneLe
        have previousBeforeEnd : i - 1 < N := by omega
        have split :
            windowRowIncrement N d q m ℓ lam h i = lam * h *
              ((A i - A (i - 1)) / 4 + B i * (m i - m (i - 1)) +
                (B i - B (i - 1)) * m (i - 1)) := by
          rw [windowRowIncrement_eq positive beforeEnd, windowFlux, windowFlux]
          change lam * h * (A i / 4 + B i * m i) -
            lam * h * (A (i - 1) / 4 + B (i - 1) * m (i - 1)) = _
          ring
        rw [split, abs_mul, abs_of_nonneg scaleNonneg]
        apply mul_le_mul_of_nonneg_left _ scaleNonneg
        calc
          _ ≤ |(A i - A (i - 1)) / 4| + |B i * (m i - m (i - 1))| +
                |(B i - B (i - 1)) * m (i - 1)| :=
            (abs_add_le _ _).trans (add_le_add (abs_add_le _ _) le_rfl)
          _ ≤ _ := by
            rw [abs_div, abs_of_nonneg (by norm_num : (0 : K) ≤ 4), abs_mul, abs_mul]
            exact add_le_add (add_le_add le_rfl
              (mul_le_mul_of_nonneg_right (boundB i beforeEnd) (abs_nonneg _)))
              (by
                rw [mul_comm mmax]
                exact mul_le_mul_of_nonneg_left (boundM (i - 1) previousBeforeEnd) (abs_nonneg _))
    _ = _ := by
        rw [← Finset.mul_sum]
        congr 1
        simp only [cellVariation, A, B, Finset.sum_add_distrib, div_eq_mul_inv,
          ← Finset.sum_mul, ← Finset.mul_sum]

end Navier.FrozenTraceReplay

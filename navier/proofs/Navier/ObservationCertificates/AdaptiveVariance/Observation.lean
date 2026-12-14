import Navier.ObservationCertificates.AdaptiveVariance.Moments
import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-! # Routed tables for a finite hidden source

The action uses the old public state. One hidden arrival is drawn at the chosen gap,
then its readout earns the chosen signed weight and its symbol updates public memory.
-/

namespace Navier.ObservationCertificates.AdaptiveVariance

open scoped BigOperators

variable {S C Y : Type*} [Fintype S] [DecidableEq S]

private def stateColumn (entry : S → ℚ) : Multiset (S × ℚ) :=
  (Finset.univ : Finset S).val.map fun s => (s, entry s)

private def columnSum (weight : S → ℚ) (column : Multiset (S × ℚ)) : ℚ :=
  (column.map fun row => weight row.1 * row.2).sum

omit [DecidableEq S] in
private theorem columnSum_stateColumn (weight entry : S → ℚ) :
    columnSum weight (stateColumn entry) = ∑ v, weight v * entry v := by
  unfold columnSum stateColumn
  rw [Multiset.map_map]
  rfl

private def columnAt (s : S) (column : Multiset (S × ℚ)) : ℚ :=
  columnSum (fun v => if v = s then 1 else 0) column

private theorem columnAt_stateColumn (entry : S → ℚ) (s : S) :
    columnAt s (stateColumn entry) = entry s := by
  rw [columnAt, columnSum_stateColumn]
  simp [ite_mul]

private def powerColumn (kernel : S → S → ℚ) (r : S) (g : ℕ) : Multiset (S × ℚ) :=
  Nat.rec (stateColumn fun s => if s = r then 1 else 0)
    (fun _ previous => stateColumn fun s => columnSum (kernel s) previous) g

private theorem powerColumn_repack (kernel : S → S → ℚ) (r : S) (g : ℕ) :
    stateColumn (fun s => columnAt s (powerColumn kernel r g)) = powerColumn kernel r g := by
  have stable (entry : S → ℚ) : stateColumn (fun s => columnAt s (stateColumn entry)) =
      stateColumn entry := by simp only [columnAt_stateColumn]
  cases g <;> exact stable _

/-- Exact gap probabilities. Each gap step materializes one column of the power
for the requested arrival state, reusing it for all predecessor states. -/
def transitionPower (kernel : S → S → ℚ) : ℕ → S → S → ℚ
  | 0, s, r => if s = r then 1 else 0
  | g + 1, s, r => columnAt s (powerColumn kernel r (g + 1))

private theorem transitionPower_eq_column (kernel : S → S → ℚ) (g : ℕ) (s r : S) :
    transitionPower kernel g s r = columnAt s (powerColumn kernel r g) := by
  cases g with
  | zero => exact (columnAt_stateColumn (fun v => if v = r then 1 else 0) s).symm
  | succ => rfl

theorem transitionPower_zero (kernel : S → S → ℚ) (s r : S) :
    transitionPower kernel 0 s r = if s = r then 1 else 0 := rfl

theorem transitionPower_succ (kernel : S → S → ℚ) (g : ℕ) (s r : S) :
    transitionPower kernel (g + 1) s r = ∑ v, kernel s v * transitionPower kernel g v r := by
  calc
    _ = columnSum (kernel s) (powerColumn kernel r g) := columnAt_stateColumn _ s
    _ = columnSum (kernel s) (stateColumn fun v => columnAt v (powerColumn kernel r g)) :=
      congrArg (columnSum (kernel s)) (powerColumn_repack kernel r g).symm
    _ = _ := by simp only [columnSum_stateColumn, transitionPower_eq_column]

theorem transitionPower_nonneg {kernel : S → S → ℚ} (nonneg : ∀ s r, 0 ≤ kernel s r)
    (g : ℕ) (s r : S) : 0 ≤ transitionPower kernel g s r := by
  induction g generalizing s with
  | zero => by_cases h : s = r <;> simp [transitionPower_zero, h]
  | succ g ih =>
    rw [transitionPower_succ]
    exact Finset.sum_nonneg fun v _ => mul_nonneg (nonneg s v) (ih v)

theorem transitionPower_row_sum {kernel : S → S → ℚ} (row_sum : ∀ s, ∑ r, kernel s r = 1)
    (g : ℕ) (s : S) : ∑ r, transitionPower kernel g s r = 1 := by
  induction g generalizing s with
  | zero => simp [transitionPower_zero]
  | succ g ih =>
    simp only [transitionPower_succ]
    rw [Finset.sum_comm]
    simpa only [← Finset.mul_sum, ih, mul_one] using row_sum s

/-- Compile one public action and arrival route into a whole joint table. -/
def observationTable (kernel : S → S → ℚ) (readout : S → ℚ) (symbol : S → Y)
    (action : C → ℕ × ℚ) (route : C → Y → C) : RoutedTable (S × C) S where
  probability i r := transitionPower kernel (action i.2).1 i.1 r
  route i r := (r, route i.2 (symbol r))
  gain i r := (action i.2).2 * readout r

theorem observationTable_stochastic (kernel : S → S → ℚ) (readout : S → ℚ) (symbol : S → Y)
    (action : C → ℕ × ℚ) (route : C → Y → C)
    (nonneg : ∀ s r, 0 ≤ kernel s r) (row_sum : ∀ s, ∑ r, kernel s r = 1) :
    (observationTable kernel readout symbol action route).Stochastic where
  nonneg i r := transitionPower_nonneg nonneg (action i.2).1 i.1 r
  row_sum i := transitionPower_row_sum row_sum (action i.2).1 i.1

/-- Algebraic initial paths with the supplied state weights, symbol and payoff multiplier. -/
def initialObservation (start readout : S → ℚ) (symbol : S → Y) (initialMemory : Y → C)
    (initialWeight : ℚ) : WeightedPaths (S × C) S where
  state s := (s, initialMemory (symbol s))
  payoff s := initialWeight * readout s
  weight := start

/-- Start an observation from a checked nonnegative finite sublaw. -/
def initialPathSublaw (start readout : S → ℚ) (symbol : S → Y) (initialMemory : Y → C)
    (initialWeight : ℚ) (nonnegative : ∀ s, 0 ≤ start s) (bound : (∑ s, start s) ≤ 1) :
    PathSublaw (S × C) S :=
  ⟨initialObservation start readout symbol initialMemory initialWeight, nonnegative, bound⟩

end Navier.ObservationCertificates.AdaptiveVariance

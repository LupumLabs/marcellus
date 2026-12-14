import Mhd.Helicity.HelicityRestriction
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Option
import Mathlib.Tactic.Linarith

/-!
# Finite checkpoint capacity for an admitted query family

A separating query may depend on the pair of starts. It must distinguish
both starts under the same contract. The sparse support bound uses the
physical energy of the original data.
-/

namespace Mhd.HallSwitchPrecision

open scoped BigOperators

/-- A deterministic record with `bits` fixed-width bits needs at least one
code for every mutually separated physical start. -/
theorem packing_capacity {State Query : Type*} (starts : Finset State) (bits : ℕ)
    (reading : Query → State → ℝ) (encode : State → Fin (2 ^ bits))
    (decode : Query → Fin (2 ^ bits) → ℝ) (tolerance : ℝ)
    (accurate : ∀ x ∈ starts, ∀ query, |reading query x - decode query (encode x)| ≤ tolerance)
    (separated : ∀ x ∈ starts, ∀ y ∈ starts, x ≠ y →
      ∃ query, 2 * tolerance < |reading query x - reading query y|) :
    starts.card ≤ 2 ^ bits := by
  classical
  have injective : Set.InjOn encode (starts : Set State) := by
    intro x hx y hy same
    by_contra distinct
    obtain ⟨query, gap⟩ := separated x hx y hy distinct
    have half := Mhd.HelicityRestriction.decoder_lower_bound encode (reading query) (decode query) same
    have upper := half.trans (max_le (accurate x hx query) (accurate y hy query))
    linarith
  calc
    _ = (starts.image encode).card :=
      (Finset.card_image_of_injOn (fun _ hx _ hy same ↦ injective hx hy same)).symm
    _ ≤ Fintype.card (Fin (2 ^ bits)) := Finset.card_le_univ _
    _ = _ := Fintype.card_fin _

/-- Cover radius and replay arithmetic contribute separately to the same
query error. -/
theorem cover_replay {State Query Record : Type*} (reading : Query → State → ℝ)
    (encode : State → Record) (representative : Record → State) (decode : Query → Record → ℝ)
    {encodingRadius arithmeticRadius : ℝ}
    (cover : ∀ x query, |reading query x - reading query (representative (encode x))| ≤ encodingRadius)
    (arithmetic : ∀ r query, |reading query (representative r) - decode query r| ≤ arithmeticRadius) :
    ∀ x query, |reading query x - decode query (encode x)| ≤ encodingRadius + arithmeticRadius := by
  intro x query
  exact (abs_sub_le (reading query x) (reading query (representative (encode x)))
    (decode query (encode x))).trans (add_le_add (cover x query) (arithmetic (encode x) query))

/-- Each retained component costs at least the squared threshold in physical
energy coordinates. The global energy bound therefore limits support size. -/
theorem sparse_support_bound {Coordinate : Type*} [Fintype Coordinate]
    (support : Finset Coordinate) (energy : Coordinate → ℝ) {threshold budget : ℝ}
    (hthreshold : 0 < threshold) (nonnegative : ∀ i, 0 ≤ energy i)
    (retained : ∀ i ∈ support, threshold ^ 2 ≤ energy i)
    (total : (∑ i, energy i) ≤ budget) :
    (support.card : ℝ) ≤ budget / threshold ^ 2 := by
  apply (le_div_iff₀ (pow_pos hthreshold 2)).2
  calc
    _ = ∑ _i ∈ support, threshold ^ 2 := by simp
    _ ≤ ∑ i ∈ support, energy i := Finset.sum_le_sum retained
    _ ≤ ∑ i, energy i := Finset.sum_le_sum_of_subset_of_nonneg
      (Finset.subset_univ _) (fun i _ _ ↦ nonnegative i)
    _ ≤ _ := total

/-- A padded sparse record has one empty code or an index and two quantized
components in each slot. This count includes duplicate and unordered
representations, so it also bounds an admitted canonical subset. -/
theorem padded_record_capacity (slots coordinates levels : ℕ) :
    Fintype.card (Fin slots → Option (Fin coordinates × Fin levels × Fin levels)) =
      (1 + coordinates * levels ^ 2) ^ slots := by
  simp [pow_two, add_comm]

/-- info: 'Mhd.HallSwitchPrecision.packing_capacity' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms packing_capacity

/-- info: 'Mhd.HallSwitchPrecision.sparse_support_bound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms sparse_support_bound

end Mhd.HallSwitchPrecision

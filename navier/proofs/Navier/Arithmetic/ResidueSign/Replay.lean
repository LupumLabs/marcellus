import Navier.Arithmetic.ResidueSign.Coverage
import Navier.Arithmetic.ResidueSign.FractionalEnclosure
import Navier.Arithmetic.ResidueSign.OrientedDoubling

/-! Replayed fractional rounds use one admitted modulus schedule and the
original residue words. The rational source adapter supplies those words. -/

namespace Navier.Arithmetic.ResidueSign

open RationalCancellation

set_option autoImplicit false

/-- An inverse is checked against the product of the other moduli. -/
structure Schedule (k : ℕ) where
  moduli : Fin k → ℕ
  inverses : Fin k → ℕ
  nonempty : 0 < k
  admitted : ∀ i, 2 ≤ moduli i
  inverse_spec : ∀ i, (inverses i : ZMod (moduli i)) * (cofactor moduli i : ZMod (moduli i)) = 1

variable {k : ℕ} (schedule : Schedule k)

theorem Schedule.pairwise : (List.ofFn schedule.moduli).Pairwise Nat.Coprime := by
  apply List.pairwise_ofFn.mpr
  intro i j lt
  have unit : IsUnit (cofactor schedule.moduli j : ZMod (schedule.moduli j)) :=
    IsUnit.of_mul_eq_one_right _ (schedule.inverse_spec j)
  have dvd : schedule.moduli i ∣ cofactor schedule.moduli j :=
    Finset.dvd_prod_of_mem schedule.moduli (Finset.mem_erase.mpr ⟨lt.ne, Finset.mem_univ _⟩)
  exact ((ZMod.isUnit_iff_coprime _ _).mp unit).coprime_dvd_left dvd

private theorem modulus_pos (i : Fin k) : 0 < schedule.moduli i :=
  lt_of_lt_of_le (by decide : 0 < 2) (schedule.admitted i)

private theorem product_pos : 0 < modulusProduct schedule.moduli :=
  Finset.prod_pos fun i _ => modulus_pos schedule i

def Schedule.roundBudget : ℕ := upperBits (List.ofFn schedule.moduli) + 2

private def precision (k : ℕ) : ℕ := Nat.clog 2 (8 * k)

private def doubledResidues (residues : Fin k → ℕ) (round : ℕ) (i : Fin k) : ℕ :=
  (((2 : ZMod (schedule.moduli i)) ^ round) * (residues i : ZMod (schedule.moduli i))).val

private def anchor (residues : Fin k → ℕ) (round : ℕ) : ℤ :=
  roundAnchor schedule.moduli (doubledResidues schedule residues round) schedule.inverses (precision k)

private theorem anchors_cover (residues : Fin k → ℕ) (value : ℤ)
    (boundSource : ∀ i, (residues i : ZMod (schedule.moduli i)) = (value : ZMod (schedule.moduli i)))
    (round : ℕ) : 0 ≤ anchor schedule residues round ∧ anchor schedule residues round < (2 : ℤ) ^ precision k ∧
    Covers (modulusProduct schedule.moduli) (2 ^ precision k) (anchor schedule residues round) k
      ((2 : ℤ) ^ round * value) := by
  have congruent (i : Fin k) :
      (doubledResidues schedule residues round i : ZMod (schedule.moduli i)) =
        (((2 : ℤ) ^ round * value : ℤ) : ZMod (schedule.moduli i)) := by
    letI : NeZero (schedule.moduli i) := ⟨(modulus_pos schedule i).ne'⟩
    simp [doubledResidues, boundSource i]
  refine ⟨Int.natCast_nonneg _, ?_, ?_⟩
  · unfold anchor
    exact_mod_cast roundAnchor_lt schedule.moduli (doubledResidues schedule residues round)
      schedule.inverses (precision k)
  · exact round_lifted_bounds schedule.nonempty (modulus_pos schedule) (precision k) schedule.pairwise
      congruent schedule.inverse_spec

/-- Validate the entire residue vector before the zero shortcut or the
first round. Each nonzero sign round consumes one unit of fuel. -/
def Schedule.replay (residues : Fin k → ℕ) (fuel : ℕ) : Option ℤ :=
  if ∀ i, residues i < schedule.moduli i then
    if ∀ i, residues i = 0 then some 0
    else signLoop (2 ^ precision k) k (anchor schedule residues) 0 fuel 1
  else none

private theorem zero_iff (residues : Fin k → ℕ) (value : ℤ) {U : ℕ}
    (canonical : ∀ i, residues i < schedule.moduli i)
    (boundSource : ∀ i, (residues i : ZMod (schedule.moduli i)) = (value : ZMod (schedule.moduli i)))
    (bound : value.natAbs ≤ U) (coverage : 2 * U < modulusProduct schedule.moduli) :
    (∀ i, residues i = 0) ↔ value = 0 := by
  constructor
  · intro all_zero
    apply zero_of_product schedule.pairwise
    · intro m hm
      obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hm
      apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp
      rw [← boundSource i, all_zero i, Nat.cast_zero]
    · rw [List.prod_ofFn]
      change value.natAbs < modulusProduct schedule.moduli
      omega
  · intro zero i
    have h := congrArg ZMod.val (boundSource i)
    simpa [ZMod.val_natCast_of_lt (canonical i), zero] using h

private theorem centered_of_bound {value : ℤ} {U : ℕ} (nonzero : value ≠ 0)
    (bound : value.natAbs ≤ U) (coverage : 2 * U < modulusProduct schedule.moduli) :
    Centered (modulusProduct schedule.moduli) value := by
  have range : 2 * value.natAbs < modulusProduct schedule.moduli := by omega
  refine ⟨nonzero, ?_⟩
  rw [Int.abs_eq_natAbs]
  exact_mod_cast range

private theorem grid_width : (8 : ℤ) * k ≤ 2 ^ precision k := by
  exact_mod_cast Nat.le_pow_clog (by decide : 1 < 2) (8 * k)

theorem Schedule.replay_sound {residues : Fin k → ℕ} {value sign : ℤ} {U fuel : ℕ}
    (boundSource : ∀ i, (residues i : ZMod (schedule.moduli i)) = (value : ZMod (schedule.moduli i)))
    (bound : value.natAbs ≤ U) (coverage : 2 * U < modulusProduct schedule.moduli)
    (accepted : schedule.replay residues fuel = some sign) : sign = Int.sign value := by
  by_cases canonical : ∀ i, residues i < schedule.moduli i
  · rw [Schedule.replay, if_pos canonical] at accepted
    split at accepted
    · have zero := (zero_iff schedule residues value canonical boundSource bound coverage).mp ‹_›
      simpa [zero] using accepted.symm
    · have nonzero := mt (zero_iff schedule residues value canonical boundSource bound coverage).mpr ‹_›
      have h := signLoop_spec (M := modulusProduct schedule.moduli) (anchor := anchor schedule residues)
        (round := 0) (fuel := fuel) (orientation := 1) (by exact_mod_cast product_pos schedule)
        (by positivity) grid_width (centered_of_bound schedule nonzero bound coverage)
        (fun offset _ => by simpa only [Nat.zero_add] using anchors_cover schedule residues value boundSource offset)
      rw [accepted] at h
      simpa only [one_mul, Option.some.injEq, reduceCtorEq, false_and, or_false] using h
  · simp [Schedule.replay, canonical] at accepted

theorem Schedule.replay_complete {residues : Fin k → ℕ} {value : ℤ} {U : ℕ}
    (canonical : ∀ i, residues i < schedule.moduli i)
    (boundSource : ∀ i, (residues i : ZMod (schedule.moduli i)) = (value : ZMod (schedule.moduli i)))
    (bound : value.natAbs ≤ U) (coverage : 2 * U < modulusProduct schedule.moduli) :
    schedule.replay residues schedule.roundBudget = some (Int.sign value) := by
  rw [Schedule.replay, if_pos canonical]
  split
  · have zero := (zero_iff schedule residues value canonical boundSource bound coverage).mp ‹_›
    simp [zero]
  · have nonzero := mt (zero_iff schedule residues value canonical boundSource bound coverage).mpr ‹_›
    apply signLoop_complete (M := modulusProduct schedule.moduli) _
      (by exact_mod_cast product_pos schedule) (by positivity) grid_width
      (centered_of_bound schedule nonzero bound coverage)
    · have h : modulusProduct schedule.moduli < 2 ^ upperBits (List.ofFn schedule.moduli) := by
        rw [modulusProduct, ← List.prod_ofFn]
        apply prod_lt_pow_upperBits
        simp [schedule.nonempty.ne']
      exact_mod_cast h
    · intro round _
      exact anchors_cover schedule residues value boundSource round

theorem Schedule.replay_raw_sound (xs : List Term) (candidate : Term) {residues : Fin k → ℕ}
    {sign : ℤ} {U fuel : ℕ}
    (source : ∀ i, (residues i : ZMod (schedule.moduli i)) =
      discrepancy (ZMod (schedule.moduli i)) xs candidate)
    (bound : (discrepancy ℤ xs candidate).natAbs ≤ U) (coverage : 2 * U < modulusProduct schedule.moduli)
    (accepted : schedule.replay residues fuel = some sign) :
    sign = Int.sign (discrepancy ℤ xs candidate) :=
  schedule.replay_sound (fun i => (source i).trans (discrepancy_mod _ xs candidate)) bound coverage accepted

end Navier.Arithmetic.ResidueSign

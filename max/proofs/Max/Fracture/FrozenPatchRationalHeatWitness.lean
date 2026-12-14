import Max.Fracture.FrozenPatchUnknownSupport
import Mathlib.Algebra.Order.Ring.Rat
import Mathlib.Data.Rat.Sqrt

/-! # Rational witness replay for the captured heat fiber -/

namespace Max.FrozenPatchRationalHeatWitness

open Max.FrozenPatchUnknownSupport
open scoped BigOperators
set_option autoImplicit false

structure Atom where
  drive : ℚ
  weight : ℚ

abbrev moment {n : ℕ} (atoms : Fin n → Atom) (degree : ℕ) : ℚ :=
  FrozenPatchReachableSummary.moment (fun i => (atoms i).drive) (fun i => (atoms i).weight) degree

/-- The index fixes the number of positive, distinct drives. -/
def Fits {n : ℕ} (atoms : Fin n → Atom) (target : ℚ) : Prop :=
  StrictMono (fun i => (atoms i).drive) ∧
  (∀ i, -1 ≤ (atoms i).drive ∧ (atoms i).drive ≤ 1 ∧ 0 < (atoms i).weight) ∧
  moment atoms 0 = 8 ∧ moment atoms 1 = 5 ∧ moment atoms 2 = 29 / 8 ∧
  moment atoms 4 = 29 / 4 - 2 * target

instance {n : ℕ} (atoms : Fin n → Atom) (target : ℚ) : Decidable (Fits atoms target) := by
  letI : Decidable (StrictMono (fun i => (atoms i).drive)) := by
    cases n with
    | zero => exact isTrue fun {i} _ => Fin.elim0 i
    | succ n => exact decidable_of_iff _ Fin.strictMono_iff_lt_succ.symm
  unfold Fits
  infer_instance

def check {n : ℕ} (atoms : Fin n → Atom) (target : ℚ) : Bool := decide (Fits atoms target)

theorem check_iff {n : ℕ} {atoms : Fin n → Atom} {target : ℚ} :
    check atoms target = true ↔ Fits atoms target := by simp [check]

abbrev drives {n : ℕ} (atoms : Fin n → Atom) (i : Fin n) : ℝ := (atoms i).drive
abbrev weights {n : ℕ} (atoms : Fin n → Atom) (i : Fin n) : ℝ := (atoms i).weight

theorem cast_moment {n : ℕ} (atoms : Fin n → Atom) (degree : ℕ) :
    (moment atoms degree : ℝ) = FrozenPatchMomentCertificates.moment
      (drives atoms) (weights atoms) degree := by
  simp [FrozenPatchReachableSummary.moment, FrozenPatchMomentCertificates.moment]

theorem capture_of_fits {n : ℕ} {atoms : Fin n → Atom} {target : ℚ} (fit : Fits atoms target) :
    MatchesCapture (drives atoms) (weights atoms) := by
  obtain ⟨_, _, mass, first, second, _⟩ := fit
  constructor <;> rw [← cast_moment]
  · exact_mod_cast mass
  · exact_mod_cast first
  · simpa using congrArg (fun value : ℚ => (value : ℝ)) second

theorem heat_of_fits {n : ℕ} {atoms : Fin n → Atom} {target : ℚ} (fit : Fits atoms target) :
    heat (drives atoms) (weights atoms) = (target : ℝ) := by
  have fourth : (moment atoms 4 : ℝ) = 29 / 4 - 2 * (target : ℝ) := by
    simpa using congrArg (fun value : ℚ => (value : ℝ)) fit.2.2.2.2.2
  rw [heat_eq_second_sub_fourth, (capture_of_fits fit).second, ← cast_moment, fourth]
  ring

/-- The three captured moments fix current, heat and work at every voltage. -/
theorem initial_read_of_fits {n : ℕ} {atoms : Fin n → Atom} {target : ℚ}
    (fit : Fits atoms target) (voltage : ℚ) :
    FrozenPatchReachableSummary.read (fun i => (atoms i).drive) (fun i => (atoms i).weight) voltage =
      ⟨8 * voltage + 5, 8 * voltage^2 + 10 * voltage + 29 / 8, -5 * voltage - 29 / 8⟩ := by
  obtain ⟨_, _, mass, first, second, _⟩ := fit
  change FrozenPatchReachableSummary.Reading.mk (moment atoms 0 * voltage + moment atoms 1)
    (moment atoms 0 * voltage^2 + 2 * moment atoms 1 * voltage + moment atoms 2)
    (-moment atoms 1 * voltage - moment atoms 2) = _
  rw [mass, first, second]
  norm_num

theorem next_heat_of_fits {n : ℕ} {atoms : Fin n → Atom} {target : ℚ} (fit : Fits atoms target) :
    let e := fun i => (atoms i).drive
    let g := fun i => (atoms i).weight
    (FrozenPatchReachableSummary.read e (FrozenPatchReachableSummary.evolve e g 1) 0).heat = target := by
  dsimp only
  apply Rat.cast_injective (α := ℝ)
  rw [FrozenPatchMomentCertificates.prescribed_heat]
  simpa only [Rat.cast_zero] using heat_of_fits fit

theorem bounds_of_fits {n : ℕ} {atoms : Fin n → Atom} {target : ℚ} (fit : Fits atoms target) :
    ∀ i, drives atoms i ∈ Set.Icc (-1 : ℝ) 1 := by
  intro i
  exact ⟨by exact_mod_cast (fit.2.1 i).1, by exact_mod_cast (fit.2.1 i).2.1⟩

theorem positive_of_fits {n : ℕ} {atoms : Fin n → Atom} {target : ℚ} (fit : Fits atoms target) :
    ∀ i, 0 < weights atoms i := by
  intro i
  exact_mod_cast (fit.2.1 i).2.2

theorem injective_of_fits {n : ℕ} {atoms : Fin n → Atom} {target : ℚ} (fit : Fits atoms target) :
    Function.Injective (drives atoms) := by
  intro i j equal
  exact fit.1.injective (by exact_mod_cast equal)

/-- Accepted rows realize the exact query in the real model with the same count. -/
theorem sound {n : ℕ} {atoms : Fin n → Atom} {target : ℚ} (ok : check atoms target = true) :
    (target : ℝ) ∈ heatImage (Set.Icc (-1 : ℝ) 1) n := by
  have fit := check_iff.mp ok
  exact ⟨drives atoms, weights atoms, injective_of_fits fit, bounds_of_fits fit,
    positive_of_fits fit, capture_of_fits fit, heat_of_fits fit⟩

theorem strict_bounds {n : ℕ} {atoms : Fin n → Atom} {target : ℚ}
    (fit : Fits atoms target) (count : 2 < n) :
    lowerHeat < (target : ℝ) ∧ (target : ℝ) < upperHeat := by
  rw [← heat_of_fits fit]
  exact heat_strict_bounds_of_more_than_two (capture_of_fits fit) (bounds_of_fits fit)
    (positive_of_fits fit) (injective_of_fits fit) (by simpa using count)

theorem no_two_atoms_of_nonsquare {target : ℚ}
    (nonsquare : Rat.sqrt (2871 / 256 - 4 * target) ^ 2 ≠ 2871 / 256 - 4 * target) :
    ¬ ∃ atoms : Fin 2 → Atom, Fits atoms target := by
  rintro ⟨atoms, fit⟩
  have heat := two_atom_heat (capture_of_fits fit)
  rw [heat_of_fits fit, upperHeat] at heat
  have square : ((atoms 0).drive + (atoms 1).drive) ^ 2 = 2871 / 256 - 4 * target := by
    apply Rat.cast_injective (α := ℝ)
    push_cast
    change (drives atoms 0 + drives atoms 1) ^ 2 = 2871 / 256 - 4 * (target : ℝ)
    linarith only [heat]
  apply nonsquare
  rw [pow_two]
  exact (Rat.exists_mul_self _).mp ⟨_, by simpa only [pow_two] using square⟩

end Max.FrozenPatchRationalHeatWitness

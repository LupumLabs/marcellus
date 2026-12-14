import Max.Fracture.FrozenPatchThreeDrive
import Max.Fracture.FrozenPatchRationalHeatWords

/-! # Direct rational three-drive seeds

Each prescribed node shape reduces the fourth moment equation to an exact
rational square test and strict parameter bounds.
-/

namespace Max.FrozenPatchThreeDrive

open Max.FrozenPatchRationalHeatWitness
set_option autoImplicit false

namespace EndpointSquare

def atoms (s : ℚ) : Fin 3 → Atom := interpolate (-s) s 1

def targetAt (s : ℚ) : ℚ := (29 + 35 * s ^ 2) / 16

private theorem quartic_eq (s : ℚ) : quartic (-s) s 1 = 29 / 4 - 2 * targetAt s := by
  unfold quartic targetAt
  ring

theorem physical_iff {s : ℚ} : Physical (-s) s 1 ↔ 11 / 24 < s ∧ s ^ 2 < 29 / 64 := by
  constructor
  · intro h
    have left := h.left_pos
    have right := h.right_pos
    unfold weightNumerator at left right
    exact ⟨by linarith only [left], by nlinarith only [right]⟩
  · rintro ⟨lo, hi⟩
    have one : s < 1 := by nlinarith only [hi, sq_nonneg (s - 1)]
    refine ⟨by linarith only [one], by linarith only [lo], one, le_rfl, ?_, ?_, ?_⟩
    · unfold weightNumerator
      linarith only [lo]
    · unfold weightNumerator
      linarith only [lo]
    · unfold weightNumerator
      nlinarith only [hi]

theorem checked_at {s : ℚ} (lo : 11 / 24 < s) (hi : s ^ 2 < 29 / 64) :
    check (atoms s) (targetAt s) = true :=
  interpolate_checked (physical_iff.mpr ⟨lo, hi⟩) (quartic_eq s)

def radicand (target : ℚ) : ℚ := (16 * target - 29) / 35

/-- The square root must be exact and yield three positive masses. -/
abbrev Recognizes (target : ℚ) : Prop :=
  let s := Rat.sqrt (radicand target)
  11 / 24 < s ∧ radicand target < 29 / 64 ∧ s ^ 2 = radicand target

private theorem fits_of_recognizes {target : ℚ} (h : Recognizes target) :
    Fits (atoms (Rat.sqrt (radicand target))) target := by
  obtain ⟨lo, hi, sq⟩ := h
  have hs : Rat.sqrt (radicand target) ^ 2 < 29 / 64 := by simpa only [sq] using hi
  have ht : targetAt (Rat.sqrt (radicand target)) = target := by
    rw [targetAt, sq, radicand]
    ring
  have ok := checked_at lo hs
  rw [ht] at ok
  exact check_iff.mp ok

/-- Recognition characterizes witnesses with ordered drives `(-s, s, 1)`. -/
theorem possible_iff (target : ℚ) :
    (∃ (s : ℚ) (candidate : Fin 3 → Atom),
      (∀ i, (candidate i).drive = nodes (-s) s 1 i) ∧ Fits candidate target) ↔
    Recognizes target := by
  constructor
  · rintro ⟨s, candidate, locations, fit⟩
    obtain ⟨physical, fourth, _⟩ := (fits_iff_quartic locations).mp fit
    obtain ⟨lo, hi⟩ := physical_iff.mp physical
    rw [quartic_eq] at fourth
    have rt : radicand target = s ^ 2 := by
      unfold radicand
      unfold targetAt at fourth
      linarith only [fourth]
    have pos : 0 < s := by linarith only [lo]
    have root : Rat.sqrt (radicand target) = s := by
      rw [rt, pow_two, Rat.sqrt_eq, abs_of_pos pos]
    exact ⟨root.symm ▸ lo, rt.symm ▸ hi, by rw [root, rt]⟩
  · intro h
    exact ⟨Rat.sqrt (radicand target), atoms _, fun _ => rfl, fits_of_recognizes h⟩

/-- Return interpolated rows with a witness of the requested heat. -/
def construct (target : ℚ) : Option {candidate : Fin 3 → Atom // Fits candidate target} :=
  if h : Recognizes target then some ⟨atoms (Rat.sqrt (radicand target)), fits_of_recognizes h⟩
  else none

theorem construct_isSome_iff (target : ℚ) : (construct target).isSome = true ↔ Recognizes target := by
  by_cases h : Recognizes target <;> simp [construct, h]

def sampleNumerators : Fin 3 → FrozenPatchRationalHeatWords.AtomNumerators :=
  ![⟨-3, 85⟩, ⟨3, 2540⟩, ⟨5, 447⟩]

theorem sample_atoms : atoms (3 / 5) =
    FrozenPatchRationalHeatWords.decodeAtoms ⟨5, by decide⟩ ⟨384, by decide⟩ sampleNumerators := by
  funext i
  fin_cases i <;> exact congrArg₂ Atom.mk (by decide +kernel) (by decide +kernel)

theorem sample_words_checked :
    FrozenPatchRationalHeatWords.check ⟨5, by decide⟩ ⟨384, by decide⟩
      sampleNumerators 13 ⟨5, by decide⟩ = true := by
  decide +kernel

theorem sample_checked : check (atoms (3 / 5)) (13 / 5) = true := by
  rw [sample_atoms]
  exact check_iff.mpr ((FrozenPatchRationalHeatWords.check_iff _ _ _ _ _).mp sample_words_checked)

theorem sample_constructed : (construct (13 / 5)).map Subtype.val = some (atoms (3 / 5)) := by
  have h : Recognizes (13 / 5) := by decide +kernel
  rw [construct, dif_pos h]
  change some (atoms (Rat.sqrt (radicand (13 / 5)))) = some (atoms (3 / 5))
  rw [show Rat.sqrt (radicand (13 / 5)) = 3 / 5 by decide +kernel]

theorem lower_heat_refused : (construct (targetAt (11 / 24))).isSome = false := by decide +kernel

theorem lower_weight_zero : (atoms (11 / 24) 0).weight = 0 := by decide +kernel

theorem upper_heat_refused : (construct (2871 / 1024)).isSome = false := by decide +kernel

end EndpointSquare

namespace AuxiliaryTangency

def left (s : ℚ) : ℚ := 1 / 20 - s

def right (s : ℚ) : ℚ := 1 / 20 + s

def atoms (s : ℚ) : Fin 3 → Atom := interpolate (left s) (-1 / 20) (right s)

def targetAt (s : ℚ) : ℚ := (289277 - 165800 * s ^ 2) / 80000

/-- The discarded fourth root equals the middle drive. -/
theorem auxiliary_eq_middle (s : ℚ) :
    -((atoms s 0).drive + (atoms s 1).drive + (atoms s 2).drive) = (atoms s 1).drive := by
  simp [atoms, interpolate, nodes, left, right]
  ring

private theorem quartic_eq (s : ℚ) :
    quartic (left s) (-1 / 20) (right s) = 29 / 4 - 2 * targetAt s := by
  unfold quartic left right targetAt
  ring

theorem physical_iff {s : ℚ} :
    Physical (left s) (-1 / 20) (right s) ↔ 629 / 1600 < s ^ 2 ∧ 0 < s ∧ s < 721 / 1080 := by
  constructor
  · intro h
    have order := h.first_lt
    have leftPos := h.left_pos
    have middleNeg := h.middle_neg
    unfold weightNumerator at leftPos middleNeg
    unfold left at order middleNeg
    unfold right at leftPos middleNeg
    refine ⟨by nlinarith only [middleNeg], by linarith only [order], by linarith only [leftPos]⟩
  · rintro ⟨sq, pos, hi⟩
    have sep : 1 / 10 < s := by
      by_contra! h
      have hsq := pow_le_pow_left₀ pos.le h 2
      nlinarith only [sq, hsq]
    unfold left right
    refine ⟨by linarith only [hi], by linarith only [sep], by linarith only [pos],
      by linarith only [hi], ?_, ?_, ?_⟩
    · unfold weightNumerator
      linarith only [hi]
    · unfold weightNumerator
      nlinarith only [sq]
    · unfold weightNumerator
      linarith only [pos]

theorem checked_at {s : ℚ} (sq : 629 / 1600 < s ^ 2) (pos : 0 < s) (hi : s < 721 / 1080) :
    check (atoms s) (targetAt s) = true :=
  interpolate_checked (physical_iff.mpr ⟨sq, pos, hi⟩) (quartic_eq s)

def radicand (target : ℚ) : ℚ := (289277 - 80000 * target) / 165800

/-- The square root must be exact and yield three positive masses. -/
abbrev Recognizes (target : ℚ) : Prop :=
  let s := Rat.sqrt (radicand target)
  629 / 1600 < radicand target ∧ 0 < s ∧ s < 721 / 1080 ∧ s ^ 2 = radicand target

private theorem fits_of_recognizes {target : ℚ} (h : Recognizes target) :
    Fits (atoms (Rat.sqrt (radicand target))) target := by
  obtain ⟨lo, pos, hi, sq⟩ := h
  have hs : 629 / 1600 < Rat.sqrt (radicand target) ^ 2 := by simpa only [sq] using lo
  have ht : targetAt (Rat.sqrt (radicand target)) = target := by
    rw [targetAt, sq, radicand]
    ring
  have ok := checked_at hs pos hi
  rw [ht] at ok
  exact check_iff.mp ok

/-- Recognition characterizes witnesses with ordered drives `(1/20 - s, -1/20, 1/20 + s)`. -/
theorem possible_iff (target : ℚ) :
    (∃ (s : ℚ) (candidate : Fin 3 → Atom),
      (∀ i, (candidate i).drive = nodes (left s) (-1 / 20) (right s) i) ∧ Fits candidate target) ↔
    Recognizes target := by
  constructor
  · rintro ⟨s, candidate, locations, fit⟩
    obtain ⟨physical, fourth, _⟩ := (fits_iff_quartic locations).mp fit
    obtain ⟨lo, pos, hi⟩ := physical_iff.mp physical
    rw [quartic_eq] at fourth
    have rt : radicand target = s ^ 2 := by
      unfold radicand
      unfold targetAt at fourth
      linarith only [fourth]
    have root : Rat.sqrt (radicand target) = s := by
      rw [rt, pow_two, Rat.sqrt_eq, abs_of_pos pos]
    exact ⟨rt.symm ▸ lo, root.symm ▸ pos, root.symm ▸ hi, by rw [root, rt]⟩
  · intro h
    exact ⟨Rat.sqrt (radicand target), atoms _, fun _ => rfl, fits_of_recognizes h⟩

/-- Return interpolated rows with a witness of the requested heat. -/
def construct (target : ℚ) : Option {candidate : Fin 3 → Atom // Fits candidate target} :=
  if h : Recognizes target then some ⟨atoms (Rat.sqrt (radicand target)), fits_of_recognizes h⟩
  else none

theorem construct_isSome_iff (target : ℚ) : (construct target).isSome = true ↔ Recognizes target := by
  by_cases h : Recognizes target <;> simp [construct, h]

def sampleNumerators : Fin 3 → FrozenPatchRationalHeatWords.AtomNumerators :=
  ![⟨-35, 3663⟩, ⟨-3, 2185⟩, ⟨41, 101160⟩]

theorem sample_atoms : atoms (19 / 30) =
    FrozenPatchRationalHeatWords.decodeAtoms ⟨60, by decide⟩ ⟨13376, by decide⟩ sampleNumerators := by
  funext i
  fin_cases i <;> exact congrArg₂ Atom.mk (by decide +kernel) (by decide +kernel)

theorem sample_words_checked :
    FrozenPatchRationalHeatWords.check ⟨60, by decide⟩ ⟨13376, by decide⟩
      sampleNumerators 400991 ⟨144000, by decide⟩ = true := by
  decide +kernel

theorem sample_checked : check (atoms (19 / 30)) (400991 / 144000) = true := by
  rw [sample_atoms]
  exact check_iff.mpr ((FrozenPatchRationalHeatWords.check_iff _ _ _ _ _).mp sample_words_checked)

theorem sample_constructed :
    (construct (400991 / 144000)).map Subtype.val = some (atoms (19 / 30)) := by
  have h : Recognizes (400991 / 144000) := by decide +kernel
  rw [construct, dif_pos h]
  change some (atoms (Rat.sqrt (radicand (400991 / 144000)))) = some (atoms (19 / 30))
  rw [show Rat.sqrt (radicand (400991 / 144000)) = 19 / 30 by decide +kernel]

theorem lower_heat_refused : (construct (targetAt (721 / 1080))).isSome = false := by decide +kernel

theorem lower_weight_zero : (atoms (721 / 1080) 0).weight = 0 := by decide +kernel

theorem upper_heat_refused : (construct (71711 / 25600)).isSome = false := by decide +kernel

/-- A repeated discarded root can occur at another middle drive. -/
theorem repeated_root_outside_shape :
    let rows := interpolate (-11 / 16) 0 (11 / 16)
    check rows (11339 / 4096) = true ∧
      -((rows 0).drive + (rows 1).drive + (rows 2).drive) = (rows 1).drive ∧
      (construct (11339 / 4096)).isSome = false := by
  decide +kernel

end AuxiliaryTangency

end Max.FrozenPatchThreeDrive

/-- info: 'Max.FrozenPatchThreeDrive.EndpointSquare.possible_iff' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.FrozenPatchThreeDrive.EndpointSquare.possible_iff

/-- info: 'Max.FrozenPatchThreeDrive.EndpointSquare.construct_isSome_iff' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.FrozenPatchThreeDrive.EndpointSquare.construct_isSome_iff

/-- info: 'Max.FrozenPatchThreeDrive.AuxiliaryTangency.possible_iff' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.FrozenPatchThreeDrive.AuxiliaryTangency.possible_iff

/-- info: 'Max.FrozenPatchThreeDrive.AuxiliaryTangency.construct_isSome_iff' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.FrozenPatchThreeDrive.AuxiliaryTangency.construct_isSome_iff

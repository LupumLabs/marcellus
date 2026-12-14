import Navier.FreeSurfaceResponseCurl.PeakQuadratic
import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Finset.Lattice.Fold
import Mathlib.Data.Finset.Max
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Rat.BigOperators

/-! Bound the continuous absolute peak when six constant phase values are
known through closed rational intervals. -/

namespace Navier.FreeSurfaceResponseCurl.TimePeak

open scoped BigOperators

set_option autoImplicit false
set_option warningAsError true

abbrev ModePhases (R : Type) := Fin 3 → Fin 2 → R
abbrev Corner := ModePhases Bool
abbrev PhaseBox := ModePhases (ℚ × ℚ)

def PhaseBox.Contains (box : PhaseBox) (phaseValues : ModePhases ℝ) : Prop :=
  ∀ m p, ((box m p).1 : ℝ) ≤ phaseValues m p ∧ phaseValues m p ≤ ((box m p).2 : ℝ)

def cornerPhases (box : PhaseBox) (corner : Corner) : ModePhases ℚ :=
  fun m p => if corner m p then (box m p).2 else (box m p).1

private def sumProducts {R : Type} [Semiring R] (coefficients phases : ModePhases R) : R :=
  ∑ m, ∑ p, coefficients m p * phases m p

def cornerQuadratic (coefficients : ModePhases Quadratic) (box : PhaseBox) (corner : Corner) :
    Quadratic :=
  let endpoints := cornerPhases box corner
  { constant := sumProducts (fun m p => (coefficients m p).constant) endpoints
    linear := sumProducts (fun m p => (coefficients m p).linear) endpoints
    quadratic := sumProducts (fun m p => (coefficients m p).quadratic) endpoints }

noncomputable def value (coefficients : ModePhases Quadratic) (phaseValues : ModePhases ℝ)
    (theta : ℝ) : ℝ :=
  ∑ m, ∑ p, (coefficients m p).evalReal theta * phaseValues m p

private def maximizingCorner {R : Type} [Zero R] [LinearOrder R]
    (coefficients : ModePhases R) : Corner :=
  fun m p => decide (0 ≤ coefficients m p)

private def minimizingCorner {R : Type} [Zero R] [LinearOrder R]
    (coefficients : ModePhases R) : Corner :=
  fun m p => !maximizingCorner coefficients m p

/-- Evaluate the exact signed interval at a rational time. The sign of each
difference coefficient determines which source phase endpoint it uses. -/
def signedIntervalAt (coefficients : ModePhases Quadratic) (box : PhaseBox) (theta : ℚ) : ℚ × ℚ :=
  let values := fun m p => (coefficients m p).eval theta
  (sumProducts values (cornerPhases box (minimizingCorner values)),
    sumProducts values (cornerPhases box (maximizingCorner values)))

private theorem cast_sumProducts (coefficients phases : ModePhases ℚ) :
    (sumProducts (R := ℚ) coefficients phases : ℝ) =
      sumProducts (fun m p => (coefficients m p : ℝ)) (fun m p => (phases m p : ℝ)) := by
  simp [sumProducts, Rat.cast_sum, Rat.cast_mul]

private theorem eval_corner (coefficients : ModePhases Quadratic) (box : PhaseBox)
    (corner : Corner) (theta : ℝ) :
    (cornerQuadratic coefficients box corner).evalReal theta =
      value coefficients (fun m p => (cornerPhases box corner m p : ℝ)) theta := by
  simp only [Quadratic.evalReal, cornerQuadratic, cast_sumProducts, value]
  simp only [sumProducts, Finset.sum_mul, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro m _
  apply Finset.sum_congr rfl
  intro p _
  ring

private theorem corners_bound (coefficients phases : ModePhases ℝ) (box : PhaseBox)
    (within : box.Contains phases) :
    sumProducts coefficients (fun m p => (cornerPhases box (minimizingCorner coefficients) m p : ℝ)) ≤
      sumProducts coefficients phases ∧
    sumProducts coefficients phases ≤
      sumProducts coefficients (fun m p => (cornerPhases box (maximizingCorner coefficients) m p : ℝ)) := by
  have terms (m : Fin 3) (p : Fin 2) :
      coefficients m p * (cornerPhases box (minimizingCorner coefficients) m p : ℝ) ≤
        coefficients m p * phases m p ∧
      coefficients m p * phases m p ≤
        coefficients m p * (cornerPhases box (maximizingCorner coefficients) m p : ℝ) := by
    by_cases nonnegative : 0 ≤ coefficients m p
    · simpa [cornerPhases, minimizingCorner, maximizingCorner, nonnegative] using
        And.intro (mul_le_mul_of_nonneg_left (within m p).1 nonnegative)
          (mul_le_mul_of_nonneg_left (within m p).2 nonnegative)
    · have nonpositive := le_of_not_ge nonnegative
      simpa [cornerPhases, minimizingCorner, maximizingCorner, nonnegative] using
        And.intro (mul_le_mul_of_nonpos_left (within m p).2 nonpositive)
          (mul_le_mul_of_nonpos_left (within m p).1 nonpositive)
  exact ⟨Finset.sum_le_sum fun m _ => Finset.sum_le_sum fun p _ => (terms m p).1,
    Finset.sum_le_sum fun m _ => Finset.sum_le_sum fun p _ => (terms m p).2⟩

theorem signedIntervalAt_encloses (coefficients : ModePhases Quadratic) (box : PhaseBox)
    (phaseValues : ModePhases ℝ) (within : box.Contains phaseValues) (theta : ℚ) :
    ((signedIntervalAt coefficients box theta).1 : ℝ) ≤ value coefficients phaseValues theta ∧
      value coefficients phaseValues theta ≤ ((signedIntervalAt coefficients box theta).2 : ℝ) := by
  let exactValues := fun m p => (coefficients m p).eval theta
  let realValues := fun m p => (coefficients m p).evalReal (theta : ℝ)
  have sign : maximizingCorner exactValues = maximizingCorner realValues := by
    funext m p
    simp [maximizingCorner, exactValues, realValues, ← Quadratic.cast_eval]
  have opposite : minimizingCorner exactValues = minimizingCorner realValues := by
    exact congrArg (fun corner : Corner => fun m p => !corner m p) sign
  change (sumProducts (R := ℚ) exactValues (cornerPhases box (minimizingCorner exactValues)) : ℝ) ≤ _ ∧
    _ ≤ (sumProducts (R := ℚ) exactValues (cornerPhases box (maximizingCorner exactValues)) : ℝ)
  rw [opposite, sign, cast_sumProducts, cast_sumProducts]
  simpa [realValues, exactValues, value, sumProducts] using corners_bound realValues phaseValues box within

/-- The 64 corner extrema supply the exact upper bound for the phase box. -/
def upper (coefficients : ModePhases Quadratic) (box : PhaseBox) : ℚ :=
  (Finset.univ : Finset Corner).sup' Finset.univ_nonempty fun corner =>
    (cornerQuadratic coefficients box corner).absPeak

theorem abs_value_le_upper (coefficients : ModePhases Quadratic) (box : PhaseBox)
    (phaseValues : ModePhases ℝ) (within : box.Contains phaseValues)
    (theta : ℝ) (inside : theta ∈ Set.Icc (0 : ℝ) 1) :
    |value coefficients phaseValues theta| ≤ (upper coefficients box : ℝ) := by
  have cornerBound (corner : Corner) :
      |value coefficients (fun m p => (cornerPhases box corner m p : ℝ)) theta| ≤
        (upper coefficients box : ℝ) := by
    rw [← eval_corner]
    refine ((cornerQuadratic coefficients box corner).abs_evalReal_le theta inside).trans ?_
    exact Rat.cast_le.mpr (Finset.le_sup' (fun c => (cornerQuadratic coefficients box c).absPeak)
      (Finset.mem_univ corner))
  let realValues := fun m p => (coefficients m p).evalReal theta
  have brackets := corners_bound realValues phaseValues box within
  exact abs_le.mpr
    ⟨(abs_le.mp (cornerBound (minimizingCorner realValues))).1.trans brackets.1,
      brackets.2.trans (abs_le.mp (cornerBound (maximizingCorner realValues))).2⟩

def witnesses (coefficients : ModePhases Quadratic) (box : PhaseBox) : Finset ℚ :=
  insert 0 (insert 1 ((Finset.univ : Finset Corner).image fun corner =>
    (cornerQuadratic coefficients box corner).stationaryTime))

private theorem witnesses_nonempty (coefficients : ModePhases Quadratic) (box : PhaseBox) :
    (witnesses coefficients box).Nonempty := ⟨0, Finset.mem_insert_self _ _⟩

theorem witnesses_card_le (coefficients : ModePhases Quadratic) (box : PhaseBox) :
    (witnesses coefficients box).card ≤ 66 := by
  have cornerCount : Fintype.card Corner = 64 := by
    norm_num [Corner, ModePhases, Fintype.card_pi_const, Fintype.card_bool]
  unfold witnesses
  refine (Finset.card_insert_le _ _).trans (Nat.add_le_add_right ?_ 1)
  refine (Finset.card_insert_le _ _).trans (Nat.add_le_add_right ?_ 1)
  exact Finset.card_image_le.trans_eq (Finset.card_univ.trans cornerCount)

theorem witness_inside {coefficients : ModePhases Quadratic} {box : PhaseBox} {theta : ℚ}
    (member : theta ∈ witnesses coefficients box) : (theta : ℝ) ∈ Set.Icc (0 : ℝ) 1 := by
  simp only [witnesses, Finset.mem_insert, Finset.mem_image, Finset.mem_univ, true_and] at member
  rcases member with rfl | rfl | ⟨corner, rfl⟩
  · simp
  · simp
  have inside := (cornerQuadratic coefficients box corner).stationaryTime_mem
  exact ⟨by exact_mod_cast inside.1, by exact_mod_cast inside.2⟩

/-- The upper endpoint is attained in the interval box. Its corner phases
are allowed to vary independently and need only satisfy their intervals. -/
theorem upper_attained (coefficients : ModePhases Quadratic) (box : PhaseBox)
    (ordered : ∀ m p, (box m p).1 ≤ (box m p).2) :
    ∃ (corner : Corner) (theta : ℚ), theta ∈ witnesses coefficients box ∧
      box.Contains (fun m p => (cornerPhases box corner m p : ℝ)) ∧
      (upper coefficients box : ℝ) =
        |value coefficients (fun m p => (cornerPhases box corner m p : ℝ)) theta| := by
  obtain ⟨corner, _, peakEq⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty
    (fun corner => (cornerQuadratic coefficients box corner).absPeak)
  obtain ⟨theta, check, atPeak⟩ := (cornerQuadratic coefficients box corner).absPeak_attained
  refine ⟨corner, theta, ?_, ?_, ?_⟩
  · rw [witnesses, Finset.mem_insert, Finset.mem_insert]
    exact check.imp_right (Or.imp_right (fun same =>
      Finset.mem_image.mpr ⟨corner, Finset.mem_univ _, same.symm⟩))
  · intro m p
    have endpoints := (Rat.cast_le (K := ℝ)).mpr (ordered m p)
    by_cases high : corner m p = true
    · exact ⟨by simpa [cornerPhases, high] using endpoints, by simp [cornerPhases, high]⟩
    · exact ⟨by simp [cornerPhases, high], by simpa [cornerPhases, high] using endpoints⟩
  · rw [← eval_corner, ← Quadratic.cast_eval, ← Rat.cast_abs]
    exact congrArg (fun r : ℚ => (r : ℝ)) (peakEq.trans atPeak)

/-- The minimum possible magnitude in the exact signed interval at a witness. -/
def lowerAt (coefficients : ModePhases Quadratic) (box : PhaseBox) (theta : ℚ) : ℚ :=
  let bounds := signedIntervalAt coefficients box theta
  max 0 (max bounds.1 (-bounds.2))

def lower (coefficients : ModePhases Quadratic) (box : PhaseBox) : ℚ :=
  (witnesses coefficients box).sup' (witnesses_nonempty coefficients box) (lowerAt coefficients box)

private def lowerMaximizers (coefficients : ModePhases Quadratic) (box : PhaseBox) : Finset ℚ :=
  let bound := lower coefficients box
  (witnesses coefficients box).filter fun theta => lowerAt coefficients box theta = bound

private theorem lowerMaximizers_nonempty (coefficients : ModePhases Quadratic) (box : PhaseBox) :
    (lowerMaximizers coefficients box).Nonempty := by
  obtain ⟨theta, member, attained⟩ := Finset.exists_mem_eq_sup' (witnesses_nonempty coefficients box)
    (lowerAt coefficients box)
  exact ⟨theta, Finset.mem_filter.mpr ⟨member, attained.symm⟩⟩

/-- Choose the earliest rational check with the strongest witnessed lower bound. -/
def lowerWitness (coefficients : ModePhases Quadratic) (box : PhaseBox) : ℚ :=
  (lowerMaximizers coefficients box).min' (lowerMaximizers_nonempty coefficients box)

theorem lowerWitness_spec (coefficients : ModePhases Quadratic) (box : PhaseBox) :
    lowerWitness coefficients box ∈ witnesses coefficients box ∧
      lowerAt coefficients box (lowerWitness coefficients box) = lower coefficients box := by
  have member : lowerWitness coefficients box ∈ lowerMaximizers coefficients box :=
    Finset.min'_mem (lowerMaximizers coefficients box) (lowerMaximizers_nonempty coefficients box)
  simpa only [lowerMaximizers, Finset.mem_filter] using member

theorem lowerWitness_le_of_attains {coefficients : ModePhases Quadratic} {box : PhaseBox} {theta : ℚ}
    (member : theta ∈ witnesses coefficients box) (attained : lowerAt coefficients box theta = lower coefficients box) :
    lowerWitness coefficients box ≤ theta := by
  have maximal : theta ∈ lowerMaximizers coefficients box := Finset.mem_filter.mpr ⟨member, attained⟩
  exact Finset.min'_le (lowerMaximizers coefficients box) theta maximal

theorem lowerWitness_sound (coefficients : ModePhases Quadratic) (box : PhaseBox)
    (phaseValues : ModePhases ℝ) (within : box.Contains phaseValues) :
    let theta := lowerWitness coefficients box
    (theta : ℝ) ∈ Set.Icc (0 : ℝ) 1 ∧ (lower coefficients box : ℝ) ≤ |value coefficients phaseValues theta| := by
  dsimp only
  obtain ⟨member, attained⟩ := lowerWitness_spec coefficients box
  refine ⟨witness_inside member, ?_⟩
  rw [← attained]
  have bounds := signedIntervalAt_encloses coefficients box phaseValues within (lowerWitness coefficients box)
  simp only [lowerAt, Rat.cast_max, Rat.cast_zero, Rat.cast_neg]
  exact max_le (abs_nonneg _) (max_le (bounds.1.trans (le_abs_self _))
    ((neg_le_neg bounds.2).trans (neg_le_abs _)))

noncomputable def peak (f : ℝ → ℝ) : ℝ :=
  sSup ((fun theta => |f theta|) '' Set.Icc (0 : ℝ) 1)

structure Encloses (coefficients : ModePhases Quadratic) (box : PhaseBox) (difference : ℝ → ℝ) : Prop where
  upper_bound : ∀ theta ∈ Set.Icc (0 : ℝ) 1, |difference theta| ≤ (upper coefficients box : ℝ)
  lower_witness : let theta := lowerWitness coefficients box
    (theta : ℝ) ∈ Set.Icc (0 : ℝ) 1 ∧ (lower coefficients box : ℝ) ≤ |difference theta|

theorem encloses (coefficients : ModePhases Quadratic) (box : PhaseBox) (phaseValues : ModePhases ℝ)
    (within : box.Contains phaseValues) : Encloses coefficients box (value coefficients phaseValues) :=
  ⟨abs_value_le_upper coefficients box phaseValues within, lowerWitness_sound coefficients box phaseValues within⟩

theorem Encloses.peak_bounds {coefficients : ModePhases Quadratic} {box : PhaseBox} {difference : ℝ → ℝ}
    (enclosure : Encloses coefficients box difference) :
    (lower coefficients box : ℝ) ≤ peak difference ∧ peak difference ≤ (upper coefficients box : ℝ) := by
  have pointwise : (upper coefficients box : ℝ) ∈
      upperBounds ((fun theta => |difference theta|) '' Set.Icc (0 : ℝ) 1) := by
    rintro _ ⟨theta, inside, rfl⟩
    exact enclosure.upper_bound theta inside
  obtain ⟨inside, lowerBound⟩ := enclosure.lower_witness
  have member : |difference (lowerWitness coefficients box : ℝ)| ∈
      (fun theta => |difference theta|) '' Set.Icc (0 : ℝ) 1 :=
    ⟨lowerWitness coefficients box, inside, rfl⟩
  exact ⟨lowerBound.trans (le_csSup ⟨_, pointwise⟩ member), csSup_le ⟨_, member⟩ pointwise⟩

theorem Encloses.within_of_upper {coefficients : ModePhases Quadratic} {box : PhaseBox} {difference : ℝ → ℝ}
    (enclosure : Encloses coefficients box difference) {tolerance : ℚ} (within : upper coefficients box ≤ tolerance)
    {theta : ℝ} (inside : theta ∈ Set.Icc (0 : ℝ) 1) : |difference theta| ≤ (tolerance : ℝ) :=
  (enclosure.upper_bound theta inside).trans (Rat.cast_le.mpr within)

theorem Encloses.exceeds_of_lower {coefficients : ModePhases Quadratic} {box : PhaseBox} {difference : ℝ → ℝ}
    (enclosure : Encloses coefficients box difference) {tolerance : ℚ} (exceeds : tolerance < lower coefficients box) :
    (tolerance : ℝ) < |difference (lowerWitness coefficients box : ℝ)| :=
  (Rat.cast_lt.mpr exceeds).trans_le enclosure.lower_witness.2

end Navier.FreeSurfaceResponseCurl.TimePeak

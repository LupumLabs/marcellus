import Max.Fracture.FrozenPatchRationalHeatWitness

/-! # The ordered three-drive heat fiber

The captured moments determine the weights by interpolation. The fourth
moment is then a symmetric polynomial in the three ordered rational drives.
-/

namespace Max.FrozenPatchThreeDrive

open Max.FrozenPatchRationalHeatWitness
set_option autoImplicit false

def nodes (a b c : ℚ) : Fin 3 → ℚ := ![a, b, c]

/-- The captured moment of `(x - u) * (x - v)`. -/
def weightNumerator (u v : ℚ) : ℚ := 8 * u * v - 5 * (u + v) + 29 / 8

/-- The weights obtained by integrating the three Lagrange basis polynomials. -/
def weights (a b c : ℚ) : Fin 3 → ℚ := ![
  weightNumerator b c / ((a - b) * (a - c)),
  weightNumerator a c / ((b - a) * (b - c)),
  weightNumerator a b / ((c - a) * (c - b))]

def interpolate (a b c : ℚ) : Fin 3 → Atom := fun i => ⟨nodes a b c i, weights a b c i⟩

/-- The fourth moment after eliminating the weights using the captured moments. -/
def quartic (a b c : ℚ) : ℚ :=
  let s := a + b + c
  let p := a * b + a * c + b * c
  let q := a * b * c
  29 / 8 * (s ^ 2 - p) + 5 * (q - s * p) + 8 * s * q

/-- The signs are in the same order as the three Lagrange denominators. -/
structure Physical (a b c : ℚ) : Prop where
  lower : -1 ≤ a
  first_lt : a < b
  second_lt : b < c
  upper : c ≤ 1
  left_pos : 0 < weightNumerator b c
  middle_neg : weightNumerator a c < 0
  right_pos : 0 < weightNumerator a b

private theorem ordered {a b c : ℚ} (hab : a < b) (hbc : b < c) :
    StrictMono (nodes a b c) := by
  rw [Fin.strictMono_iff_lt_succ]
  intro i
  fin_cases i
  · exact hab
  · exact hbc

theorem weights_pos_iff {a b c : ℚ} (hab : a < b) (hbc : b < c) :
    (∀ i, 0 < weights a b c i) ↔
      0 < weightNumerator b c ∧ weightNumerator a c < 0 ∧ 0 < weightNumerator a b := by
  have hac := hab.trans hbc
  have left : 0 < (a - b) * (a - c) := mul_pos_of_neg_of_neg (sub_neg.mpr hab) (sub_neg.mpr hac)
  have middle : (b - a) * (b - c) < 0 := mul_neg_of_pos_of_neg (sub_pos.mpr hab) (sub_neg.mpr hbc)
  have right : 0 < (c - a) * (c - b) := mul_pos (sub_pos.mpr hac) (sub_pos.mpr hbc)
  have leftSign : (0 < weights a b c 0) ↔ 0 < weightNumerator b c := div_pos_iff_of_pos_right left
  have middleSign : (0 < weights a b c 1) ↔ weightNumerator a c < 0 := by
    change 0 < weightNumerator a c / ((b - a) * (b - c)) ↔ _
    rw [lt_div_iff_of_neg middle, zero_mul]
  have rightSign : (0 < weights a b c 2) ↔ 0 < weightNumerator a b := div_pos_iff_of_pos_right right
  constructor
  · exact fun h => ⟨leftSign.mp (h 0), middleSign.mp (h 1), rightSign.mp (h 2)⟩
  · rintro ⟨left, middle, right⟩ i
    fin_cases i
    · exact leftSign.mpr left
    · exact middleSign.mpr middle
    · exact rightSign.mpr right

private theorem moment_at_nodes {candidate : Fin 3 → Atom} {a b c : ℚ}
    (locations : ∀ i, (candidate i).drive = nodes a b c i) (k : ℕ) :
    moment candidate k = (candidate 0).weight * a ^ k + (candidate 1).weight * b ^ k +
      (candidate 2).weight * c ^ k := by
  simp [FrozenPatchReachableSummary.moment, Fin.sum_univ_three, locations, nodes]

private theorem interpolation_moments {a b c : ℚ} (hab : a < b) (hbc : b < c) :
    moment (interpolate a b c) 0 = 8 ∧ moment (interpolate a b c) 1 = 5 ∧
      moment (interpolate a b c) 2 = 29 / 8 := by
  have hac := hab.trans hbc
  refine ⟨?_, ?_, ?_⟩ <;> rw [moment_at_nodes (fun _ => rfl)] <;>
    simp [interpolate, weights, weightNumerator] <;>
    field_simp [sub_ne_zero.mpr hab.ne, sub_ne_zero.mpr hab.ne', sub_ne_zero.mpr hac.ne,
      sub_ne_zero.mpr hac.ne', sub_ne_zero.mpr hbc.ne, sub_ne_zero.mpr hbc.ne'] <;> ring

/-- With the drives fixed, the first three moments fix the rows. -/
theorem capture_iff_interpolate {candidate : Fin 3 → Atom} {a b c : ℚ}
    (locations : ∀ i, (candidate i).drive = nodes a b c i) (hab : a < b) (hbc : b < c) :
    (moment candidate 0 = 8 ∧ moment candidate 1 = 5 ∧ moment candidate 2 = 29 / 8) ↔
      candidate = interpolate a b c := by
  constructor
  · rintro ⟨mass, first, second⟩
    simp only [moment_at_nodes locations, pow_zero, pow_one, mul_one] at mass first second
    have hac := hab.trans hbc
    funext i
    apply congrArg₂ Atom.mk (locations i)
    fin_cases i
    · change (candidate 0).weight = weightNumerator b c / ((a - b) * (a - c))
      apply (eq_div_iff (mul_ne_zero (sub_ne_zero.mpr hab.ne) (sub_ne_zero.mpr hac.ne))).mpr
      unfold weightNumerator
      linear_combination second - (b + c) * first + (b * c) * mass
    · change (candidate 1).weight = weightNumerator a c / ((b - a) * (b - c))
      apply (eq_div_iff (mul_ne_zero (sub_ne_zero.mpr hab.ne') (sub_ne_zero.mpr hbc.ne))).mpr
      unfold weightNumerator
      linear_combination second - (a + c) * first + (a * c) * mass
    · change (candidate 2).weight = weightNumerator a b / ((c - a) * (c - b))
      apply (eq_div_iff (mul_ne_zero (sub_ne_zero.mpr hac.ne') (sub_ne_zero.mpr hbc.ne'))).mpr
      unfold weightNumerator
      linear_combination second - (a + b) * first + (a * b) * mass
  · rintro rfl
    exact interpolation_moments hab hbc

/-- The coefficient identity comes from multiplying the node cubic by `x + a + b + c`. -/
theorem moment_four_eq_quartic {candidate : Fin 3 → Atom} {a b c : ℚ}
    (locations : ∀ i, (candidate i).drive = nodes a b c i)
    (mass : moment candidate 0 = 8) (first : moment candidate 1 = 5)
    (second : moment candidate 2 = 29 / 8) : moment candidate 4 = quartic a b c := by
  let s := a + b + c
  let p := a * b + a * c + b * c
  let q := a * b * c
  have recurrence : moment candidate 4 =
      (s ^ 2 - p) * moment candidate 2 + (q - s * p) * moment candidate 1 +
        s * q * moment candidate 0 := by
    simp only [moment_at_nodes locations, pow_zero, pow_one, mul_one, s, p, q]
    ring
  rw [recurrence, mass, first, second, quartic]
  dsimp only [s, p, q]
  ring

/-- The original ordered row check on a given triple is equivalent to the
physical signs, the exact quartic equality, and the interpolated weights. -/
theorem fits_iff_quartic {candidate : Fin 3 → Atom} {a b c target : ℚ}
    (locations : ∀ i, (candidate i).drive = nodes a b c i) :
    Fits candidate target ↔
      Physical a b c ∧ quartic a b c = 29 / 4 - 2 * target ∧ candidate = interpolate a b c := by
  constructor
  · rintro ⟨order, valid, mass, first, second, fourth⟩
    have hab : a < b := by simpa [locations, nodes] using order (show (0 : Fin 3) < 1 by decide)
    have hbc : b < c := by simpa [locations, nodes] using order (show (1 : Fin 3) < 2 by decide)
    have equal := (capture_iff_interpolate locations hab hbc).mp ⟨mass, first, second⟩
    have lo : -1 ≤ a := by simpa [locations, nodes] using (valid 0).1
    have hi : c ≤ 1 := by simpa [locations, nodes] using (valid 2).2.1
    have pos (i : Fin 3) : 0 < weights a b c i := by
      simpa only [equal, interpolate] using (valid i).2.2
    obtain ⟨left, middle, right⟩ := (weights_pos_iff hab hbc).mp pos
    exact ⟨⟨lo, hab, hbc, hi, left, middle, right⟩,
      (moment_four_eq_quartic locations mass first second).symm.trans fourth, equal⟩
  · rintro ⟨h, quartic_eq, rfl⟩
    obtain ⟨mass, first, second⟩ := interpolation_moments h.first_lt h.second_lt
    have pos := (weights_pos_iff h.first_lt h.second_lt).mpr ⟨h.left_pos, h.middle_neg, h.right_pos⟩
    have order := ordered h.first_lt h.second_lt
    refine ⟨order, ?_, mass, first, second,
      (moment_four_eq_quartic locations mass first second).trans quartic_eq⟩
    intro i
    exact ⟨h.lower.trans (order.monotone (Fin.zero_le i)),
      (order.monotone (Fin.le_last i)).trans h.upper, pos i⟩

theorem interpolate_checked {a b c target : ℚ} (physical : Physical a b c)
    (quartic_eq : quartic a b c = 29 / 4 - 2 * target) :
    check (interpolate a b c) target = true :=
  check_iff.mpr <| (fits_iff_quartic (fun _ => rfl)).mpr ⟨physical, quartic_eq, rfl⟩

/-- The rational fiber is in actual node coordinates, retaining the closed
support and strict positivity of the original checker. -/
theorem exists_checked_iff_quartic (target : ℚ) :
    (∃ candidate : Fin 3 → Atom, check candidate target = true) ↔
      ∃ a b c : ℚ, Physical a b c ∧ quartic a b c = 29 / 4 - 2 * target := by
  constructor
  · rintro ⟨candidate, ok⟩
    have locations (i : Fin 3) : (candidate i).drive =
        nodes (candidate 0).drive (candidate 1).drive (candidate 2).drive i := by
      fin_cases i <;> rfl
    obtain ⟨physical, quartic_eq, _⟩ := (fits_iff_quartic locations).mp (check_iff.mp ok)
    exact ⟨_, _, _, physical, quartic_eq⟩
  · rintro ⟨a, b, c, physical, quartic_eq⟩
    exact ⟨interpolate a b c, interpolate_checked physical quartic_eq⟩

end Max.FrozenPatchThreeDrive

import Max.Fracture.FrozenPatchThreeDrive

/-! # Two explicit rational three-drive families -/

namespace Max.FrozenPatchThreeDrive

open Max.FrozenPatchRationalHeatWitness
set_option autoImplicit false

namespace Nodal

private def partner (t : ℚ) : ℚ := (40 * t - 29) / (8 * (8 * t - 5))

private def shift (t : ℚ) : ℚ := t + 3 * partner t

def left (t : ℚ) : ℚ := partner t - 4 * shift t / 3

def middle (t : ℚ) : ℚ := partner t + shift t / 6

def atoms (t : ℚ) : Fin 3 → Atom := interpolate (left t) (middle t) t

def targetAt (t : ℚ) : ℚ := (783 - 261 * t ^ 2 - 160 * t ^ 3 - 32 * t ^ 4) / 216

private theorem physical {t : ℚ} (ht : t ∈ Set.Icc (7 / 10 : ℚ) (5 / 7)) :
    Physical (left t) (middle t) t ∧ -1 < left t ∧ t < 1 := by
  have lo := ht.1
  have hi := ht.2
  have kpos : 0 < 8 * t - 5 := by linarith only [lo]
  have den : 0 < 8 * (8 * t - 5) := by positivity
  have rlo : -5 / 24 ≤ partner t := by
    unfold partner
    apply (le_div_iff₀ den).mpr
    linarith only [lo]
  have rhi : partner t ≤ -3 / 40 := by
    unfold partner
    apply (div_le_iff₀ den).mpr
    linarith only [hi]
  have epos : 0 < shift t := by
    unfold shift
    linarith only [lo, rlo]
  have left_lo : -611 / 840 ≤ left t := by
    unfold left shift
    linarith only [hi, rhi]
  have left_hi : left t ≤ -37 / 120 := by
    unfold left shift
    linarith only [lo, rlo]
  have middle_hi : middle t ≤ 11 / 1680 := by
    unfold middle shift
    linarith only [hi, rhi]
  have left_interior : -1 < left t := by linarith only [left_lo]
  have right_interior : t < 1 := by linarith only [hi]
  have sign (u : ℚ) : weightNumerator u t = (8 * t - 5) * (u - partner t) := by
    unfold weightNumerator partner
    field_simp [kpos.ne']
    ring
  refine ⟨⟨left_interior.le, ?_, by linarith only [middle_hi, lo],
    right_interior.le, ?_, ?_, ?_⟩, left_interior, right_interior⟩
  · unfold left middle
    linarith only [epos]
  · rw [sign]
    apply mul_pos kpos
    unfold middle
    linarith only [epos]
  · rw [sign]
    apply mul_neg_of_pos_of_neg kpos
    unfold left
    linarith only [epos]
  · have prod : 0 < (5 / 8 - left t) * (5 / 8 - middle t) :=
      mul_pos (by linarith only [left_hi]) (by linarith only [middle_hi])
    unfold weightNumerator
    linarith only [prod]

private theorem quartic_eq {t : ℚ} (ht : 7 / 10 ≤ t) :
    quartic (left t) (middle t) t = 29 / 4 - 2 * targetAt t := by
  have k : 8 * t - 5 ≠ 0 := (show 0 < 8 * t - 5 by linarith only [ht]).ne'
  unfold quartic left middle shift partner targetAt
  field_simp [k]
  ring

/-- The closed parameter interval gives ordered drives and strictly positive
weights, including at both ends of the parameter interval. -/
theorem checked_at {t : ℚ} (ht : t ∈ Set.Icc (7 / 10 : ℚ) (5 / 7)) :
    check (atoms t) (targetAt t) = true :=
  interpolate_checked (physical ht).1 (quartic_eq ht.1)

theorem support_strict {t : ℚ} (ht : t ∈ Set.Icc (7 / 10 : ℚ) (5 / 7)) (i : Fin 3) :
    (atoms t i).drive ∈ Set.Ioo (-1 : ℚ) 1 := by
  obtain ⟨_, hlo, hhi⟩ := physical ht
  have order := (check_iff.mp (checked_at ht)).1
  exact ⟨hlo.trans_le (order.monotone (Fin.zero_le i)),
    (order.monotone (Fin.le_last i)).trans_lt hhi⟩

/-- A requested rational target has at most one parameter in the chosen interval. -/
theorem targetAt_strictAnti : StrictAntiOn targetAt (Set.Ici (0 : ℚ)) := by
  intro u hu v _ huv
  have h2 := pow_lt_pow_left₀ huv (show 0 ≤ u from hu) (by decide : 2 ≠ 0)
  have h3 := pow_lt_pow_left₀ huv (show 0 ≤ u from hu) (by decide : 3 ≠ 0)
  have h4 := pow_lt_pow_left₀ huv (show 0 ≤ u from hu) (by decide : 4 ≠ 0)
  unfold targetAt
  linarith only [h2, h3, h4]

theorem sample_atoms : atoms (17 / 24) =
    ![⟨-41 / 72, 4 / 69⟩, ⟨-5 / 72, 16 / 21⟩, ⟨17 / 24, 1156 / 161⟩] := by
  funext i
  fin_cases i <;> exact congrArg₂ Atom.mk (by decide +kernel) (by decide +kernel)

theorem sample_checked : check (atoms (17 / 24)) (6087341 / 2239488) = true := by
  decide +kernel

end Nodal

namespace Symmetric

def atoms (t : ℚ) : Fin 3 → Atom := interpolate (-t) 0 t

def targetAt (t : ℚ) : ℚ := 29 / 8 - 29 * t ^ 2 / 16

private theorem quartic_eq (t : ℚ) : quartic (-t) 0 t = 29 / 4 - 2 * targetAt t := by
  unfold quartic targetAt
  ring

private theorem physical_iff {t : ℚ} :
    Physical (-t) 0 t ↔ 0 < t ∧ 29 / 64 < t ^ 2 ∧ t < 29 / 40 := by
  constructor
  · intro h
    refine ⟨h.second_lt, ?_, ?_⟩
    · have neg := h.middle_neg
      unfold weightNumerator at neg
      linarith only [neg]
    · have pos := h.left_pos
      unfold weightNumerator at pos
      linarith only [pos]
  · rintro ⟨pos, sq, hi⟩
    refine ⟨by linarith only [hi], by linarith only [pos], pos, by linarith only [hi], ?_, ?_, ?_⟩
    · unfold weightNumerator
      linarith only [hi]
    · unfold weightNumerator
      linarith only [sq]
    · unfold weightNumerator
      linarith only [pos]

/-- This is the interval `√29 / 8 < t < 29 / 40`, expressed using rational comparisons. -/
theorem checked_at {t : ℚ} (pos : 0 < t) (sq : 29 / 64 < t ^ 2) (hi : t < 29 / 40) :
    check (atoms t) (targetAt t) = true :=
  interpolate_checked (physical_iff.mpr ⟨pos, sq, hi⟩) (quartic_eq t)

def radicand (target : ℚ) : ℚ := (58 - 16 * target) / 29

/-- The square test characterizes the triples with outer drives `-t` and `t`
and a zero middle drive. -/
theorem possible_iff (target : ℚ) :
    (∃ (t : ℚ) (candidate : Fin 3 → Atom),
      (∀ i, (candidate i).drive = nodes (-t) 0 t i) ∧ Fits candidate target) ↔
    (29 / 64 < radicand target ∧ Rat.sqrt (radicand target) < 29 / 40 ∧
      Rat.sqrt (radicand target) ^ 2 = radicand target) := by
  constructor
  · rintro ⟨t, candidate, locations, fit⟩
    obtain ⟨physical, fourth, _⟩ := (fits_iff_quartic locations).mp fit
    obtain ⟨pos, sq, hi⟩ := physical_iff.mp physical
    rw [quartic_eq] at fourth
    have rt : radicand target = t ^ 2 := by
      unfold radicand
      unfold targetAt at fourth
      linarith only [fourth]
    have root : Rat.sqrt (radicand target) = t := by
      rw [rt, pow_two, Rat.sqrt_eq, abs_of_pos pos]
    rw [root, rt]
    exact ⟨sq, hi, rfl⟩
  · rintro ⟨sq, hi, root⟩
    let t := Rat.sqrt (radicand target)
    have nonneg : 0 ≤ t := Rat.sqrt_nonneg _
    have ht : 29 / 64 < t ^ 2 := root ▸ sq
    have pos : 0 < t := by
      rcases nonneg.eq_or_lt with h | h
      · rw [← h] at ht
        norm_num at ht
      · exact h
    have target_eq : targetAt t = target := by
      change t ^ 2 = radicand target at root
      unfold radicand at root
      unfold targetAt
      linarith only [root]
    exact ⟨t, atoms t, fun _ => rfl, check_iff.mp (target_eq ▸ checked_at pos ht hi)⟩

theorem sample_checked : check (atoms (11 / 16)) (11339 / 4096) = true := by
  decide +kernel

end Symmetric

end Max.FrozenPatchThreeDrive

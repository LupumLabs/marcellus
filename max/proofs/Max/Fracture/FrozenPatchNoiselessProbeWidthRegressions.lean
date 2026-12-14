import Max.Fracture.FrozenPatchNoiselessProbeWidth
import Mathlib.Tactic.NormNum.Irrational

/-! # Horizon-one noiseless lifetime controls

The sharp pair has rational rates and one quadratic drive magnitude. The
second pair uses rational drives throughout. Exact arithmetic checks the heat
at every real voltage for both measurement epochs. A one-read example
checks the need for the upper drive cap.
-/

namespace Max.FrozenPatchNoiselessProbeWidth.Regressions

open scoped BigOperators
open Polynomial

set_option autoImplicit false

noncomputable section

/-- One inert face and an equal pair at opposite drives. -/
private def inner (e u b : ℝ) : Patch :=
  ⟨Fin 3, ![0, e, -e], ![u, b, b]⟩

/-- Two equal pairs at the endpoints of the admitted active magnitudes. -/
private def outer (a b : ℝ) : Patch :=
  ⟨Fin 4, ![1, -1, 1/2, -(1/2)], ![a, a, b, b]⟩

private theorem inner_valid {e u b : ℝ} (lo : 1/2 ≤ e) (hi : e ≤ 1)
    (hu : 0 < u) (hb : 0 < b) (hm : u + 2*b = 1) : (inner e u b).Admitted (1/2) 1 := by
  constructor
  · dsimp only [Patch.mass, inner]
    simpa [Fin.sum_univ_three, two_mul, add_assoc] using hm
  · intro i
    have pos : 0 < e := by linarith
    fin_cases i <;> simp [inner, hu, hb, abs_of_pos pos, -one_div, lo, hi]

private theorem outer_valid {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (hm : 2*a+2*b = 1) :
    (outer a b).Admitted (1/2) 1 := by
  constructor
  · dsimp only [Patch.mass, outer]
    simpa [Fin.sum_univ_four, two_mul, add_assoc] using hm
  · intro i
    dsimp only [outer] at i ⊢
    fin_cases i <;> norm_num [ha, hb]

private theorem inner_heat (e u b : ℝ) (t : ℕ) (v : ℝ) :
    (inner e u b).heat t v = u*v^2 + 2*b*(rate e)^t*(v^2+e^2) := by
  dsimp only [Patch.heat, inner]
  simp [rate, Fin.sum_univ_three]
  ring

private theorem outer_heat (a b : ℝ) (t : ℕ) (v : ℝ) :
    (outer a b).heat t v = 2*a*(1/2)^t*(v^2+1) + 2*b*(7/8)^t*(v^2+1/4) := by
  dsimp only [Patch.heat, outer]
  norm_num [rate, Fin.sum_univ_four, Matrix.cons_val_two, Matrix.cons_val_three]
  ring

private theorem inner_moment (e u b : ℝ) (t : ℕ) :
    (inner e u b).moment t = u+2*b*(rate e)^t := by
  dsimp only [Patch.moment, inner]
  simp [rate, Fin.sum_univ_three]
  ring

private theorem outer_moment (a b : ℝ) (t : ℕ) :
    (outer a b).moment t = 2*a*(1/2)^t+2*b*(7/8)^t := by
  dsimp only [Patch.moment, outer]
  norm_num [rate, Fin.sum_univ_four, Matrix.cons_val_two, Matrix.cons_val_three]
  ring

private theorem inner_lifetime {e : ℝ} (nz : e ≠ 0) (u b : ℝ) :
    (inner e u b).lifetime = 4*b := by
  dsimp only [Patch.lifetime, inner]
  simp [target, nz, Fin.sum_univ_three]
  ring

private theorem outer_lifetime (a b : ℝ) : (outer a b).lifetime = 4*a+4*b := by
  dsimp only [Patch.lifetime, outer]
  norm_num [target, Fin.sum_univ_four, Matrix.cons_val_two, Matrix.cons_val_three]
  ring

/-- The active drives `±√10/4` have common rate `11/16`. -/
def sharpLow : Patch := inner (Real.sqrt 10 / 4) (9/25) (8/25)
def sharpHigh : Patch := outer (1/10) (2/5)

theorem sharp_width_value : 2 * (1 : ℝ) * error 2 (1/2) = 18/25 := by
  norm_num [error, exterior, Chebyshev.T_two]

theorem sharp_fixture :
    sharpLow.Admitted (1/2) 1 ∧ sharpHigh.Admitted (1/2) 1 ∧
    sharpLow.moment 1 = 4/5 ∧ sharpHigh.moment 1 = 4/5 ∧
    sharpLow.moment 2 = 53/80 ∧ sharpHigh.moment 2 = 53/80 ∧
    (∀ v, sharpLow.heat 0 v = v^2 + 2/5 ∧ sharpHigh.heat 0 v = v^2 + 2/5 ∧
      sharpLow.heat 1 v = (4/5)*v^2 + 11/40 ∧ sharpHigh.heat 1 v = (4/5)*v^2 + 11/40) ∧
    sharpLow.lifetime = 32/25 ∧ sharpHigh.lifetime = 2 ∧
    sharpHigh.lifetime - sharpLow.lifetime = 18/25 := by
  let e : ℝ := Real.sqrt 10 / 4
  have sq : e^2 = 5/8 := by dsimp [e]; nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 10)]
  have pos : 0 < e := by dsimp [e]; positivity
  have re : rate e = 11/16 := by rw [rate, sq]; norm_num
  have lo : 1/2 ≤ e := by nlinarith
  have hi : e ≤ 1 := by nlinarith
  have valid := inner_valid lo hi (by norm_num : (0 : ℝ) < 9/25)
    (by norm_num : (0 : ℝ) < 8/25) (by norm_num)
  have hlow : sharpLow.lifetime = 32/25 := by
    change (inner e _ _).lifetime = _
    rw [inner_lifetime pos.ne']
    norm_num
  have hhigh : sharpHigh.lifetime = 2 := by norm_num [sharpHigh, outer_lifetime]
  refine ⟨valid, outer_valid (by norm_num) (by norm_num) (by norm_num), ?_, ?_, ?_, ?_, ?_,
    hlow, hhigh, by rw [hlow, hhigh]; norm_num⟩
  · change (inner e _ _).moment _ = _
    norm_num [inner_moment, re]
  · norm_num [sharpHigh, outer_moment]
  · change (inner e _ _).moment _ = _
    norm_num [inner_moment, re]
  · norm_num [sharpHigh, outer_moment]
  · intro v
    change (inner e _ _).heat _ _ = _ ∧ (outer _ _).heat _ _ = _ ∧
      (inner e _ _).heat _ _ = _ ∧ (outer _ _).heat _ _ = _
    rw [inner_heat, inner_heat, outer_heat, outer_heat, re, sq]
    constructor
    · ring
    constructor
    · ring
    constructor <;> ring

/-- Rational rates suffice for this optimizer, although its central active
drive is irrational. -/
theorem sharp_quadratic_drive :
    Irrational (sharpLow.drive (1 : Fin 3)) ∧ rate (sharpLow.drive (1 : Fin 3)) = 11/16 := by
  change Irrational (Real.sqrt 10 / 4) ∧ rate (Real.sqrt 10 / 4) = 11/16
  constructor
  · exact (show Irrational (Real.sqrt 10) by norm_num).div_natCast (m := 4) (by decide)
  · dsimp [rate]
    nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 10)]

/-- Both endpoints force the estimator to the midpoint of this exact record. -/
theorem sharp_estimator :
    zeroEstimate 2 (1/2) 1 ![2/5, 11/40] = 41/25 := by
  obtain ⟨hl, hh, _, _, _, _, obs, L, H, _⟩ := sharp_fixture
  have low : (fun t : Fin 2 => sharpLow.heat t 0) = ![2/5, 11/40] := by
    funext t
    fin_cases t
    · simpa using (obs 0).1
    · simpa using (obs 0).2.2.1
  have high : (fun t : Fin 2 => sharpHigh.heat t 0) = ![2/5, 11/40] := by
    funext t
    fin_cases t
    · simpa using (obs 0).2.1
    · simpa using (obs 0).2.2.2
  have a := (abs_le.mp (zeroEstimate_bound 2 (by norm_num) (by norm_num) sharpLow hl)).1
  have b := (abs_le.mp (zeroEstimate_bound 2 (by norm_num) (by norm_num) sharpHigh hh)).2
  rw [L, low] at a
  rw [H, high] at b
  linarith only [a, b, sharp_width_value]

/-- The following arrays are rational words for every drive and conductance
of the separate horizon-one control. -/
def rationalLowDrives : Fin 3 → ℚ := ![0, 3/4, -3/4]
def rationalLowWeights : Fin 3 → ℚ := ![35/99, 32/99, 32/99]
def rationalHighDrives : Fin 4 → ℚ := ![1, -1, 1/2, -1/2]
def rationalHighWeights : Fin 4 → ℚ := ![5/66, 5/66, 14/33, 14/33]

def rationalLow : Patch :=
  ⟨Fin 3, fun i => rationalLowDrives i, fun i => rationalLowWeights i⟩
def rationalHigh : Patch :=
  ⟨Fin 4, fun i => rationalHighDrives i, fun i => rationalHighWeights i⟩

private theorem rationalLow_eq : rationalLow = inner (3/4) (35/99) (32/99) := by
  have e : (fun i => (rationalLowDrives i : ℝ)) = ![0, 3/4, -(3/4)] := by
    funext i
    fin_cases i <;> norm_num [rationalLowDrives]
  have w : (fun i => (rationalLowWeights i : ℝ)) = ![35/99, 32/99, 32/99] := by
    funext i
    fin_cases i <;> norm_num [rationalLowWeights]
  simp only [rationalLow, inner, e, w]

private theorem rationalHigh_eq : rationalHigh = outer (5/66) (14/33) := by
  have e : (fun i => (rationalHighDrives i : ℝ)) = ![1, -1, 1/2, -(1/2)] := by
    funext i
    fin_cases i <;> norm_num [rationalHighDrives]
  have w : (fun i => (rationalHighWeights i : ℝ)) = ![5/66, 5/66, 14/33, 14/33] := by
    funext i
    fin_cases i <;> norm_num [rationalHighWeights]
  simp only [rationalHigh, outer, e, w]

theorem rational_fixture :
    rationalLow.Admitted (1/2) 1 ∧ rationalHigh.Admitted (1/2) 1 ∧
    (∀ v, rationalLow.heat 0 v = v^2 + 4/11 ∧ rationalHigh.heat 0 v = v^2 + 4/11 ∧
      rationalLow.heat 1 v = (9/11)*v^2 + 23/88 ∧ rationalHigh.heat 1 v = (9/11)*v^2 + 23/88) ∧
    rationalHigh.lifetime - rationalLow.lifetime = 70/99 ∧ (70/99 : ℝ) < 18/25 := by
  rw [rationalLow_eq, rationalHigh_eq]
  refine ⟨inner_valid (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num),
    outer_valid (by norm_num) (by norm_num) (by norm_num), ?_, ?_, by norm_num⟩
  · intro v
    rw [inner_heat, inner_heat, outer_heat, outer_heat]
    norm_num [rate]
    constructor
    · ring
    constructor
    · ring
    constructor <;> ring
  · norm_num [inner_lifetime (by norm_num : (3/4 : ℝ) ≠ 0), outer_lifetime]

private def halfPair : Patch := ⟨Fin 2, ![1/2, -(1/2)], ![1/2, 1/2]⟩

private def widerPair : Patch := inner (4/3) (55/64) (9/128)

private def PositiveSafe (P : Patch) : Prop :=
  P.mass = 1 ∧ ∀ i, 0 < P.weight i ∧
    (P.drive i = 0 ∨ (1/2 ≤ |P.drive i| ∧ P.drive i^2 ≤ 2))

/-- The broader squared-drive domain permits a larger one-read diameter. -/
theorem unit_cap_is_needed :
    PositiveSafe halfPair ∧ PositiveSafe widerPair ∧
    (∀ v, halfPair.heat 0 v = widerPair.heat 0 v) ∧
    halfPair.lifetime - widerPair.lifetime = 55/32 ∧
    2 * error 1 (1/2) = (3/2 : ℝ) := by
  refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩, ?_, ?_, ?_⟩
  · dsimp only [Patch.mass, halfPair]
    norm_num [Fin.sum_univ_two]
  · intro i
    dsimp only [halfPair] at i ⊢
    fin_cases i <;> norm_num
  · dsimp only [Patch.mass, widerPair, inner]
    norm_num [Fin.sum_univ_three, Matrix.cons_val_two]
  · intro i
    dsimp only [widerPair, inner] at i ⊢
    fin_cases i <;> norm_num
  · intro v
    rw [widerPair, inner_heat]
    dsimp only [Patch.heat, halfPair]
    simp [Fin.sum_univ_two]
    ring
  · rw [widerPair, inner_lifetime (by norm_num : (4/3 : ℝ) ≠ 0)]
    dsimp only [Patch.lifetime, halfPair]
    norm_num [target, Fin.sum_univ_two]
  · norm_num [error, exterior, Chebyshev.T_one]

end

end Max.FrozenPatchNoiselessProbeWidth.Regressions

/-- info: 'Max.FrozenPatchNoiselessProbeWidth.Regressions.sharp_fixture' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.FrozenPatchNoiselessProbeWidth.Regressions.sharp_fixture

/-- info: 'Max.FrozenPatchNoiselessProbeWidth.Regressions.rational_fixture' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.FrozenPatchNoiselessProbeWidth.Regressions.rational_fixture

/-- info: 'Max.FrozenPatchNoiselessProbeWidth.Regressions.unit_cap_is_needed' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.FrozenPatchNoiselessProbeWidth.Regressions.unit_cap_is_needed

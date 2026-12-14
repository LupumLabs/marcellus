import Max.Fracture.FrozenPatchUnknownDriveRank
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Data.Rat.Sqrt

/-! # Remaining lifetime heat of a frozen patch

Under the existing update with squared drives at most two, all future zero-drop
heats sum to twice the surviving conductance on nonzero drives. Two consecutive
heats give a lower bound with a pairwise square identity. A positive floor on
nonzero squared drives gives an upper bound. Three probe voltages and the
inert conductance recover the budget exactly.

For the measured pair `(1, 1-a/2)` with `0<a<1`, all rationals above `2/a` occur
on three distinct positive rational drives. The lower endpoint occurs precisely
when `a` is a rational square. `checkBudget` tests membership at a proposed
budget. A separate single-atom experiment shows how heat sensor resolution
affects classification of the actual state.

All patch inputs and finite reads are rational. `remaining_hasSum` identifies
the budget with an infinite series in the reals.
-/

namespace Max.FrozenPatchLifetimeHeat

open scoped BigOperators
open FrozenPatchReachableSummary
open FrozenPatchUnknownDriveRank (massAt Admissible)
set_option autoImplicit false

variable {ι : Type*} [Fintype ι]

/-- Zero-terminal-drop heat read after `t` material updates. -/
def heatAt (e g : ι → ℚ) (t : ℕ) : ℚ := (read e (evolve e g t) 0).heat

/-- Evolved conductance at a nonzero drive, or zero at a zero drive. -/
def activeWeight (e g : ι → ℚ) (t : ℕ) (i : ι) : ℚ :=
  if e i = 0 then 0 else evolve e g t i

/-- Twice the evolved conductance on nonzero drives. `remaining_hasSum` identifies
this with the future zero-drop heat sum when every squared drive is at most two. -/
def remaining (e g : ι → ℚ) (t : ℕ) : ℚ := 2 * ∑ i, activeWeight e g t i

theorem heat_eq_sum (e g : ι → ℚ) (t : ℕ) :
    heatAt e g t = ∑ i, activeWeight e g t i * e i ^ 2 := by
  simp only [heatAt, FrozenPatchReachableSummary.read, zero_pow (by decide : 2 ≠ 0),
    mul_zero, zero_add, moment]
  apply Finset.sum_congr rfl
  intro i _
  by_cases h : e i = 0 <;> simp [activeWeight, h]

omit [Fintype ι] in
theorem active_add (e g : ι → ℚ) (t n : ℕ) (i : ι) :
    activeWeight e g (t+n) i = activeWeight e g t i * (1-e i^2/2)^n := by
  by_cases h : e i = 0 <;> simp [activeWeight, h, evolve_apply, pow_add, mul_assoc]

omit [Fintype ι] in
theorem active_nonneg (e g : ι → ℚ) (positive : ∀ i, 0 ≤ g i) (safe : ∀ i, e i^2 ≤ 2)
    (t : ℕ) (i : ι) : 0 ≤ activeWeight e g t i := by
  by_cases h : e i = 0
  · simp [activeWeight, h]
  · simp only [activeWeight, if_neg h, evolve_apply]
    exact mul_nonneg (positive i) (pow_nonneg (by linarith only [safe i]) _)

theorem balance (e g : ι → ℚ) (t : ℕ) :
    heatAt e g t + remaining e g (t+1) = remaining e g t := by
  simp only [heat_eq_sum, remaining, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [active_add, pow_one]
  ring

theorem finite_budget (e g : ι → ℚ) (t n : ℕ) :
    (∑ j ∈ Finset.range n, heatAt e g (t+j)) + remaining e g (t+n) = remaining e g t := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, ← Nat.add_assoc, add_assoc, balance, ih]

/-- Each active face contributes a geometric series of total twice its surviving
conductance. Zero drive faces contribute zero for all time. -/
theorem remaining_hasSum (e g : ι → ℚ) (safe : ∀ i, e i^2 ≤ 2) (t : ℕ) :
    HasSum (fun n : ℕ => (heatAt e g (t+n) : ℝ)) (remaining e g t : ℝ) := by
  let face (i : ι) (n : ℕ) : ℝ := (activeWeight e g (t+n) i * e i^2 : ℚ)
  have each (i : ι) : HasSum (face i) (2 * (activeWeight e g t i : ℝ)) := by
    by_cases hz : e i = 0
    · simp [face, activeWeight, hz]
    · let q : ℝ := (1 - e i^2 / 2 : ℚ)
      have hq0 : 0 ≤ q := by dsimp [q]; exact_mod_cast (show 0 ≤ 1-e i^2/2 by linarith only [safe i])
      have hq1 : q < 1 := by dsimp [q]; exact_mod_cast (show 1-e i^2/2 < 1 by linarith [sq_pos_of_ne_zero hz])
      have geom := (hasSum_geometric_of_lt_one hq0 hq1).mul_left
        ((activeWeight e g t i : ℝ) * (e i : ℝ)^2)
      have nz : (e i : ℝ) ≠ 0 := by exact_mod_cast hz
      have total : (activeWeight e g t i : ℝ) * (e i : ℝ)^2 * (1-q)⁻¹ =
          2 * (activeWeight e g t i : ℝ) := by
        dsimp [q]
        push_cast
        field_simp [nz]
        ring
      rw [total] at geom
      apply geom.congr_fun
      intro n
      dsimp [face, q]
      rw [active_add]
      push_cast
      ring
  have sum := hasSum_sum (s := Finset.univ) (fun i _ => each i)
  have total : (remaining e g t : ℝ) = ∑ i, 2 * (activeWeight e g t i : ℝ) := by
    simp [remaining, Finset.mul_sum]
  rw [total]
  apply sum.congr_fun
  intro n
  rw [heat_eq_sum, Rat.cast_sum]

/-- The three probes recover `remaining` after subtracting the zero-drive mass.
The infinite heat sum additionally requires the drive bound in `three_heats_hasSum`. -/
theorem remaining_from_three_heats (e g : ι → ℚ) (t : ℕ) :
    remaining e g t =
      (read e (evolve e g t) 1).heat + (read e (evolve e g t) (-1)).heat -
      2 * heatAt e g t - 2 * massAt e g 0 := by
  have active : ∑ i, activeWeight e g t i = moment e (evolve e g t) 0 - massAt e g 0 := by
    simp only [moment, pow_zero, mul_one, massAt, ← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro i _
    by_cases h : e i = 0 <;> simp [activeWeight, evolve_apply, h]
  rw [remaining, active]
  simp only [heatAt, FrozenPatchReachableSummary.read]
  ring

/-- Three probes on the same state and its zero-drive mass give the heat sum
starting at that update, with squared drives at most two. -/
theorem three_heats_hasSum (e g : ι → ℚ) (safe : ∀ i, e i^2 ≤ 2) (t : ℕ) :
    HasSum (fun n : ℕ => (heatAt e g (t+n) : ℝ))
      (((read e (evolve e g t) 1).heat + (read e (evolve e g t) (-1)).heat -
        2 * heatAt e g t - 2 * massAt e g 0 : ℚ) : ℝ) := by
  rw [← remaining_from_three_heats e g t]
  exact remaining_hasSum e g safe t

theorem heat_decrement (e g : ι → ℚ) (t : ℕ) :
    (heatAt e g t - heatAt e g (t+1))*2 = ∑ i, activeWeight e g t i * (e i^2)^2 := by
  simp only [heat_eq_sum, ← Finset.sum_sub_distrib, Finset.sum_mul]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [active_add, pow_one]
  ring

private theorem pair_squares (w z : ι → ℚ) :
    (∑ i, ∑ j, w i * w j * (z i-z j)^2) =
      2 * ((∑ i, w i)*(∑ i, w i * z i^2) - (∑ i, w i*z i)^2) := by
  calc
    _ = ∑ i, ∑ j, ((w i*z i^2)*w j + w i*(w j*z j^2) -
        (2*(w i*z i))*(w j*z j)) := by
      apply Finset.sum_congr rfl
      intro i _
      exact Finset.sum_congr rfl (fun j _ => by ring)
    _ = _ := by
      simp only [Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.sum_mul]
      ring

/-- Twice the slack in the two-heat bound is a weighted sum of pairwise squares. -/
theorem two_heat_slack (e g : ι → ℚ) (t : ℕ) :
    2*(remaining e g t*(heatAt e g t-heatAt e g (t+1)) - heatAt e g t^2) =
      ∑ i, ∑ j, activeWeight e g t i * activeWeight e g t j * (e i^2-e j^2)^2 := by
  calc
    _ = 2*((∑ i, activeWeight e g t i)*((heatAt e g t-heatAt e g (t+1))*2) -
        heatAt e g t^2) := by rw [remaining]; ring
    _ = _ := by
      rw [heat_decrement, heat_eq_sum e g t]
      exact (pair_squares (activeWeight e g t) (fun i => e i^2)).symm

theorem lower_from_two_heats (e g : ι → ℚ) (positive : ∀ i, 0 ≤ g i) (safe : ∀ i, e i^2 ≤ 2)
    (t : ℕ) (decrease : 0 < heatAt e g t - heatAt e g (t+1)) :
    (heatAt e g t)^2 / (heatAt e g t - heatAt e g (t+1)) ≤ remaining e g t := by
  apply (div_le_iff₀ decrease).mpr
  have h := two_heat_slack e g t
  have terms := active_nonneg e g positive safe t
  have nonneg : 0 ≤ ∑ i, ∑ j, activeWeight e g t i * activeWeight e g t j * (e i^2-e j^2)^2 :=
    Finset.sum_nonneg (fun i _ => Finset.sum_nonneg
      (fun j _ => mul_nonneg (mul_nonneg (terms i) (terms j)) (sq_nonneg _)))
  linarith only [h, nonneg]

/-- Under strictly positive surviving conductance, equality in the two-sample
bound means every active face has the same squared drive. Opposite drive signs
can therefore attain equality together. -/
theorem two_heat_equality_iff (e g : ι → ℚ) (positive : ∀ i, 0 < g i) (safe : ∀ i, e i^2 < 2)
    (t : ℕ) :
    remaining e g t*(heatAt e g t-heatAt e g (t+1)) = heatAt e g t^2 ↔
      ∀ i j, e i ≠ 0 → e j ≠ 0 → e i^2 = e j^2 := by
  let w := activeWeight e g t
  let F (i j : ι) := w i * w j * (e i^2-e j^2)^2
  have w_nonneg := active_nonneg e g (fun i => (positive i).le) (fun i => (safe i).le) t
  have nw (i j : ι) : 0 ≤ F i j := mul_nonneg (mul_nonneg (w_nonneg i) (w_nonneg j)) (sq_nonneg _)
  have wh (i : ι) (hi : e i ≠ 0) : 0 < w i := by
    simp only [w, activeWeight, if_neg hi]
    exact positive_evolve e g positive safe t i
  have ident : 2*(remaining e g t*(heatAt e g t-heatAt e g (t+1)) - heatAt e g t^2) =
      ∑ i, ∑ j, F i j := two_heat_slack e g t
  constructor
  · intro eq i j ei ej
    have rows : (∑ i, ∑ j, F i j) = 0 := by rw [← ident, eq]; ring
    have row := (Finset.sum_eq_zero_iff_of_nonneg
      (fun a _ => Finset.sum_nonneg (fun b _ => nw a b))).mp rows i (Finset.mem_univ i)
    have entry := (Finset.sum_eq_zero_iff_of_nonneg (fun b _ => nw i b)).mp row j (Finset.mem_univ j)
    by_contra diff
    exact (mul_ne_zero (mul_ne_zero (wh i ei).ne' (wh j ej).ne')
      (pow_ne_zero 2 (sub_ne_zero.mpr diff))) entry
  · intro same
    have zero (i j : ι) : F i j = 0 := by
      by_cases hi : e i = 0
      · simp [F, w, activeWeight, hi]
      by_cases hj : e j = 0
      · simp [F, w, activeWeight, hj]
      simp [F, same i j hi hj]
    simp only [zero, Finset.sum_const_zero] at ident
    linarith only [ident]


/-- A lower bound on nonzero squared drives gives an upper receipt in terms of
the present heat alone, including patches with permanently inert faces. -/
theorem upper_from_drive_floor (e g : ι → ℚ) (positive : ∀ i, 0 ≤ g i) (safe : ∀ i, e i^2 ≤ 2)
    (t : ℕ) {δ : ℚ} (hδ : 0 < δ) (floor : ∀ i, e i ≠ 0 → δ ≤ e i^2) :
    remaining e g t ≤ 2 * heatAt e g t / δ := by
  apply (le_div_iff₀ hδ).mpr
  rw [remaining, heat_eq_sum, mul_assoc]
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  rw [Finset.sum_mul]
  refine Finset.sum_le_sum fun i _ => ?_
  by_cases hz : e i = 0
  · simp [activeWeight, hz]
  · exact mul_le_mul_of_nonneg_left (floor i hz) (active_nonneg e g positive safe t i)

/-- A fast unit drive and a slow drive `s`. The conductances enforce two
prescribed zero-drop heat samples. Changing `s` changes the total mass. -/
def calibrationDrives (s : ℚ) : Fin 2 → ℚ := ![s, 1]
def calibrationWeights (a s : ℚ) : Fin 2 → ℚ :=
  ![(1-a)/(s^2*(1-s^2)), (a-s^2)/(1-s^2)]

theorem exact_two_heat_calibration {a s : ℚ} (hs : 0 < s) (hsq : s^2 < a) (ha : a < 1) :
    (∀ i, 0 < calibrationWeights a s i ∧ 0 < calibrationDrives s i ∧ calibrationDrives s i ≤ 1) ∧
    heatAt (calibrationDrives s) (calibrationWeights a s) 0 = 1 ∧
    heatAt (calibrationDrives s) (calibrationWeights a s) 1 = 1-a/2 ∧
    remaining (calibrationDrives s) (calibrationWeights a s) 0 = 2+2*(1-a)/s^2 := by
  have d : 0 < 1-s^2 := by linarith
  have small : s ≤ 1 := by nlinarith [sq_nonneg (s-1)]
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro i
    fin_cases i
    · exact ⟨div_pos (sub_pos.mpr ha) (mul_pos (sq_pos_of_pos hs) d), hs, small⟩
    · exact ⟨div_pos (sub_pos.mpr hsq) d, by norm_num [calibrationDrives], le_rfl⟩
  all_goals
    norm_num [heat_eq_sum, remaining, Fin.sum_univ_two, activeWeight, evolve_apply,
      calibrationDrives, calibrationWeights, hs.ne']
    field_simp [hs.ne', d.ne']
    ring

/-- Even for two positive drives on the unit interval, fixing two consecutive
zero-drop heat samples imposes no finite upper bound on their lifetime sum.
The data consist of the two heat readings. -/
theorem unbounded_from_exact_pair {a : ℚ} (ha : 0 < a) (ha1 : a < 1) (B : ℚ) :
    ∃ e g : Fin 2 → ℚ,
      (∀ i, 0 < g i ∧ 0 < e i ∧ e i ≤ 1) ∧
      heatAt e g 0 = 1 ∧ heatAt e g 1 = 1-a/2 ∧ B < remaining e g 0 := by
  let s := min (a/2) ((1-a)/(|B|+1))
  have abspos : (0 : ℚ) < |B|+1 := by positivity
  have hs : 0 < s := lt_min (by positivity) (div_pos (sub_pos.mpr ha1) abspos)
  have sa : s ≤ a/2 := min_le_left _ _
  have sb : s ≤ (1-a)/(|B|+1) := min_le_right _ _
  have hs1 : s ≤ 1 := by linarith
  have sq : s^2 ≤ s := by nlinarith [mul_nonneg hs.le (sub_nonneg.mpr hs1)]
  obtain ⟨positive, h₀, h₁, budget⟩ := exact_two_heat_calibration hs (a := a) (by linarith) ha1
  refine ⟨_, _, positive, h₀, h₁, ?_⟩
  have product := (le_div_iff₀ abspos).mp sb
  have small := mul_le_mul_of_nonneg_right sq abspos.le
  have ratio : |B|+1 ≤ (1-a)/s^2 := (le_div_iff₀ (sq_pos_of_pos hs)).mpr (by nlinarith only [product, small])
  rw [budget, mul_div_assoc]
  linarith [le_abs_self B, abs_nonneg B]

/-- A one-face patch. The initial conductance in the sensor experiment is one. -/
def singleDrive (x : ℚ) : Fin 1 → ℚ := fun _ => x

theorem unit_atom_mass (x : ℚ) : moment (singleDrive x) 1 0 = 1 := by
  simp [moment]

theorem unit_atom_heat (x : ℚ) (t : ℕ) :
    heatAt (singleDrive x) 1 t = x^2*(1-x^2/2)^t := by
  simp only [heatAt, FrozenPatchReachableSummary.read, zero_pow (by decide : 2 ≠ 0),
    mul_zero, zero_add, moment, Fin.sum_univ_one, evolve_apply, Pi.one_apply, one_mul, singleDrive]
  ring

theorem unit_atom_remaining (x : ℚ) :
    remaining (singleDrive x) 1 0 = if x = 0 then 0 else 2 := by
  by_cases hz : x = 0 <;> simp [remaining, activeWeight, singleDrive, evolve, hz]

/-- A heat sensor emits the exact reading above its threshold and zero below
or at that threshold. Its argument is a nonnegative zero-drop heat sample. -/
def deadband (ε heat : ℚ) : ℚ := if heat ≤ ε then 0 else heat

def unitTrace (ε x : ℚ) (t : ℕ) : ℚ := deadband ε (heatAt (singleDrive x) 1 t)

/-- For every positive resolution there is a strictly positive rational drive
whose entire sensor trace is identical to the inert atom's trace, with the same
unit initial mass and lifetime heats two and zero respectively. -/
theorem unit_mass_alias {ε : ℚ} (resolution : 0 < ε) :
    ∃ x : ℚ, 0 < x ∧ x < 1 ∧ unitTrace ε x = unitTrace ε 0 ∧
      remaining (singleDrive x) 1 0 = 2 ∧ remaining (singleDrive 0) 1 0 = 0 := by
  let x := min (ε/2) (1/2)
  have pos : 0 < x := lt_min (by positivity) (by norm_num)
  have eps : x ≤ ε/2 := min_le_left _ _
  have half : x ≤ 1/2 := min_le_right _ _
  have sq : x^2 ≤ x := by nlinarith [mul_nonneg pos.le (show 0 ≤ 1-x by linarith)]
  refine ⟨x, pos, by linarith, ?_, by simp [unit_atom_remaining, pos.ne'], by simp [unit_atom_remaining]⟩
  funext t
  have power : (1-x^2/2)^t ≤ 1 := pow_le_one₀ (by linarith) (by nlinarith [sq_nonneg x])
  have tiny : x^2*(1-x^2/2)^t ≤ ε := by nlinarith [mul_le_mul_of_nonneg_left power (sq_nonneg x)]
  simp [unitTrace, deadband, unit_atom_heat, tiny, resolution.le]

/-- Even an unrestricted classifier with the exact initial mass and every
deadbanded zero-drop reading decides the lifetime cut at one for all single
unit atoms precisely at zero sensor threshold. -/
theorem deadband_lifetime_decodable_iff {ε : ℚ} (nonneg : 0 ≤ ε) :
    (∃ classify : ℚ → (ℕ → ℚ) → Bool, ∀ x ∈ Set.Icc (-1 : ℚ) 1,
      classify (moment (singleDrive x) 1 0) (unitTrace ε x) = true ↔
        1 < remaining (singleDrive x) 1 0) ↔ ε = 0 := by
  constructor
  · rintro ⟨classify, correct⟩
    by_contra ne
    obtain ⟨x, lo, hi, trace, hot, cold⟩ := unit_mass_alias (lt_of_le_of_ne nonneg (Ne.symm ne))
    have hx := correct x ⟨by linarith, hi.le⟩
    have hz := correct 0 (by norm_num [Set.mem_Icc])
    rw [unit_atom_mass, trace, hot] at hx
    rw [unit_atom_mass, cold] at hz
    exact (by norm_num : ¬ (1 : ℚ) < 0) (hz.mp (hx.mpr (by norm_num)))
  · rintro rfl
    refine ⟨fun _ stream => decide (0 < stream 0), fun x _ => ?_⟩
    by_cases hz : x = 0
    · simp [hz, unitTrace, deadband, unit_atom_heat, unit_atom_remaining]
    · have sq : 0 < x^2 := sq_pos_of_ne_zero hz
      simp [unitTrace, deadband, unit_atom_heat, unit_atom_remaining, hz, sq, sq.not_ge]

/-- The measured data are two zero-drop heats. The queried value is the lifetime heat.
The finite signed unit-interval model has positive rational weights. -/
def FitsLifetime (a B : ℚ) (e g : ι → ℚ) : Prop :=
  Admissible e g ∧ heatAt e g 0 = 1 ∧ heatAt e g 1 = 1-a/2 ∧ remaining e g 0 = B

theorem necessary_budget {a B : ℚ} (ha : 0 < a) (e g : ι → ℚ) (fits : FitsLifetime a B e g) :
    2/a < B ∨ (B = 2/a ∧ ∃ x : ℚ, 0 < x ∧ x^2 = a) := by
  obtain ⟨valid, h₀, h₁, budget⟩ := fits
  have safe (i : ι) : e i^2 < 2 := by
    obtain ⟨_, lo, hi⟩ := valid i
    nlinarith [mul_nonneg (sub_nonneg.mpr hi) (show 0 ≤ 1+e i by linarith)]
  have decrease : 0 < heatAt e g 0 - heatAt e g (0+1) := by rw [h₀, h₁]; linarith
  have bound := lower_from_two_heats e g (fun i => (valid i).1.le) (fun i => (safe i).le) 0 decrease
  rw [h₀, h₁, budget] at bound
  have value : (1 : ℚ)^2 / (1-(1-a/2)) = 2/a := by
    rw [show 1-(1-a/2) = a/2 by ring, one_pow]
    field_simp
  rw [value] at bound
  rcases lt_or_eq_of_le bound with inside | edge
  · exact Or.inl inside
  · refine Or.inr ⟨edge.symm, ?_⟩
    have hit : remaining e g 0*(heatAt e g 0-heatAt e g (0+1)) = heatAt e g 0^2 := by
      rw [h₀, h₁, budget, ← edge]
      field_simp [ha.ne']
      ring
    have same := (two_heat_equality_iff e g (fun i => (valid i).1) safe 0).mp hit
    have nonzero : (∑ i, activeWeight e g 0 i*e i^2) ≠ 0 := by rw [← heat_eq_sum, h₀]; norm_num
    obtain ⟨i, _, term⟩ := Finset.exists_ne_zero_of_sum_ne_zero nonzero
    have ei : e i ≠ 0 := by intro h; simp [h] at term
    have fourth : ∑ j, activeWeight e g 0 j*(e j^2)^2 = e i^2*heatAt e g 0 := by
      rw [heat_eq_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      by_cases ej : e j = 0
      · simp [ej]
      · rw [same j i ej ei]
        ring
    have delta := heat_decrement e g 0
    rw [fourth, h₀, h₁] at delta
    exact ⟨|e i|, abs_pos.mpr ei, by rw [sq_abs]; linarith only [delta]⟩

private theorem between_squares {u v : ℚ} (hu : 0 ≤ u) (huv : u < v) :
    ∃ s : ℚ, 0 < s ∧ u < s^2 ∧ s^2 < v := by
  have ru : 0 ≤ (u : ℝ) := by exact_mod_cast hu
  have rv : 0 ≤ (v : ℝ) := by exact_mod_cast hu.trans huv.le
  obtain ⟨s, low, high⟩ := exists_rat_btwn (Real.sqrt_lt_sqrt ru (by exact_mod_cast huv : (u : ℝ) < v))
  have sp : (0 : ℝ) < s := (Real.sqrt_nonneg _).trans_lt low
  have ls := (sq_lt_sq₀ (Real.sqrt_nonneg _) sp.le).mpr low
  have hs := (sq_lt_sq₀ sp.le (Real.sqrt_nonneg _)).mpr high
  rw [Real.sq_sqrt ru] at ls
  rw [Real.sq_sqrt rv] at hs
  exact ⟨s, by exact_mod_cast sp, by exact_mod_cast ls, by exact_mod_cast hs⟩

private def mixedDrives (u v : ℚ) : Fin 3 → ℚ := ![u, v, 1]

private def mixedWeights (a u v θ : ℚ) : Fin 3 → ℚ :=
  ![θ * calibrationWeights a u 0, (1-θ) * calibrationWeights a v 0,
    θ * calibrationWeights a u 1 + (1-θ) * calibrationWeights a v 1]

private theorem mixed_sum (a u v θ : ℚ) (f : ℚ → ℚ) :
    ∑ i, mixedWeights a u v θ i * f (mixedDrives u v i) =
      θ*(∑ i, calibrationWeights a u i * f (calibrationDrives u i)) +
      (1-θ)*(∑ i, calibrationWeights a v i * f (calibrationDrives v i)) := by
  simp only [Fin.sum_univ_three, Fin.sum_univ_two]
  change (θ * calibrationWeights a u 0)*f u + ((1-θ) * calibrationWeights a v 0)*f v +
      (θ * calibrationWeights a u 1 + (1-θ) * calibrationWeights a v 1)*f 1 =
    θ*(calibrationWeights a u 0*f u + calibrationWeights a u 1*f 1) +
      (1-θ)*(calibrationWeights a v 0*f v + calibrationWeights a v 1*f 1)
  ring

private theorem heat_as_sum (e g : ι → ℚ) (t : ℕ) :
    heatAt e g t = ∑ i, g i * ((1-e i^2/2)^t * e i^2) := by
  simp only [heatAt, FrozenPatchReachableSummary.read, zero_pow (by decide : 2 ≠ 0),
    mul_zero, zero_add, moment, evolve_apply, mul_assoc]

private theorem remaining_as_sum (e g : ι → ℚ) :
    remaining e g 0 = ∑ i, g i * (if e i = 0 then 0 else 2) := by
  rw [remaining, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  by_cases h : e i = 0 <;> simp [activeWeight, h, evolve, mul_comm (g i)]

private theorem mixed_heat (a u v θ : ℚ) (t : ℕ) :
    heatAt (mixedDrives u v) (mixedWeights a u v θ) t =
      θ * heatAt (calibrationDrives u) (calibrationWeights a u) t +
      (1-θ) * heatAt (calibrationDrives v) (calibrationWeights a v) t := by
  simp only [heat_as_sum]
  exact mixed_sum a u v θ (fun x => (1-x^2/2)^t*x^2)

private theorem mixed_budget (a u v θ : ℚ) :
    remaining (mixedDrives u v) (mixedWeights a u v θ) 0 =
      θ * remaining (calibrationDrives u) (calibrationWeights a u) 0 +
      (1-θ)*remaining (calibrationDrives v) (calibrationWeights a v) 0 := by
  simp only [remaining_as_sum]
  exact mixed_sum a u v θ (fun x => if x = 0 then 0 else 2)

/-- Every rational interior budget has a positive rational realization on three
strictly positive drives. The two calibrated pairs share the unit drive, where their weights add. -/
theorem realize_interior {a B : ℚ} (ha : 0 < a) (ha1 : a < 1) (inside : 2/a < B) :
    ∃ e g : Fin 3 → ℚ, Function.Injective e ∧ (∀ i, 0 < e i) ∧ FitsLifetime a B e g := by
  have two : (2 : ℚ) < 2/a := (lt_div_iff₀ ha).mpr (by linarith)
  have Bpos : 0 < B-2 := by linarith
  let b := 2*(1-a)/(B-2)
  have bp : 0 < b := div_pos (by linarith) Bpos
  have ba : b < a := (div_lt_iff₀ Bpos).mpr (by nlinarith only [(div_lt_iff₀ ha).mp inside])
  obtain ⟨u, hu, _, usq⟩ := between_squares (u := 0) le_rfl bp
  obtain ⟨v, hv, vsq, va⟩ := between_squares bp.le ba
  have ua : u^2 < a := usq.trans ba
  have ul : u < 1 := by nlinarith [sq_nonneg (u-1)]
  have vl : v < 1 := by nlinarith [sq_nonneg (v-1)]
  have uv : u < v := (sq_lt_sq₀ hu.le hv.le).mp (usq.trans vsq)
  let U := 2 + 2*(1-a)/u^2
  let V := 2 + 2*(1-a)/v^2
  have upper : B < U := by
    have c : B-2 < 2*(1-a)/u^2 := (lt_div_iff₀ (sq_pos_of_pos hu)).mpr
      (by nlinarith only [(lt_div_iff₀ Bpos).mp usq])
    dsimp [U]
    linarith
  have lower : V < B := by
    have c : 2*(1-a)/v^2 < B-2 := (div_lt_iff₀ (sq_pos_of_pos hv)).mpr
      (by nlinarith only [(div_lt_iff₀ Bpos).mp vsq])
    dsimp [V]
    linarith
  let θ := (B-V)/(U-V)
  have width : 0 < U-V := by linarith
  have θp : 0 < θ := div_pos (sub_pos.mpr lower) width
  have θl : θ < 1 := (div_lt_one₀ width).mpr (by linarith)
  have mix : θ*U+(1-θ)*V=B := by
    have eq := (div_mul_cancel₀ (B-V) width.ne')
    change θ*(U-V) = B-V at eq
    linarith only [eq]
  obtain ⟨up, u₀, u₁, ub⟩ := exact_two_heat_calibration hu ua ha1
  obtain ⟨vp, v₀, v₁, vb⟩ := exact_two_heat_calibration hv va ha1
  have pos (i : Fin 3) : 0 < mixedWeights a u v θ i ∧ 0 < mixedDrives u v i ∧ mixedDrives u v i ≤ 1 := by
    fin_cases i
    · exact ⟨mul_pos θp (up 0).1, hu, ul.le⟩
    · exact ⟨mul_pos (sub_pos.mpr θl) (vp 0).1, hv, vl.le⟩
    · exact ⟨add_pos (mul_pos θp (up 1).1) (mul_pos (sub_pos.mpr θl) (vp 1).1),
        by norm_num [mixedDrives], le_rfl⟩
  refine ⟨mixedDrives u v, mixedWeights a u v θ, ?_, fun i => (pos i).2.1, ?_, ?_, ?_, ?_⟩
  · apply StrictMono.injective
    apply Fin.strictMono_iff_lt_succ.mpr
    intro i
    fin_cases i
    · exact uv
    · exact vl
  · intro i
    exact ⟨(pos i).1, by linarith [(pos i).2.1], (pos i).2.2⟩
  · rw [mixed_heat, u₀, v₀]
    ring
  · rw [mixed_heat, u₁, v₁]
    ring
  · rw [mixed_budget, ub, vb]
    exact mix

/-- When `a` is a rational square, a single rational atom attains the lower
endpoint exactly. Its weight enforces the measured first heat of one. -/
theorem realize_endpoint {a x : ℚ} (ha : 0 < a) (ha1 : a < 1) (hx : 0 < x) (root : x^2 = a) :
    FitsLifetime a (2/a) (singleDrive x) (fun _ => 1/a) := by
  have bounded : x ≤ 1 := by nlinarith [sq_nonneg (x-1)]
  refine ⟨fun _ => ⟨div_pos one_pos ha, by change -1 ≤ x; linarith, bounded⟩, ?_, ?_, ?_⟩
  all_goals
    simp [heat_as_sum, remaining_as_sum, singleDrive, root, hx.ne']
    field_simp [ha.ne']

/-- Exact rational image of the lifetime query for all positive finite patches
in the signed unit interval. Interior values need at most three distinct positive
drives and the attainable endpoint needs one. -/
theorem rational_lifetime_image {a B : ℚ} (ha : 0 < a) (ha1 : a < 1) :
    (∃ (n : ℕ) (e g : Fin n → ℚ), FitsLifetime a B e g) ↔
      2/a < B ∨ (B = 2/a ∧ ∃ x : ℚ, 0 < x ∧ x^2 = a) := by
  constructor
  · rintro ⟨_, e, g, fits⟩
    exact necessary_budget ha e g fits
  · rintro (inside | ⟨rfl, x, pos, root⟩)
    · obtain ⟨e, g, _, _, fits⟩ := realize_interior ha ha1 inside
      exact ⟨3, e, g, fits⟩
    · exact ⟨1, _, _, realize_endpoint ha ha1 pos root⟩

/-- Exact membership test for the two-heat calibration. A parameter outside
the classified interval returns `none`. At the endpoint the only extra test is
the rational square root, computed from integer numerator and denominator. -/
def checkBudget (a B : ℚ) : Option Bool :=
  if 0 < a ∧ a < 1 then
    some (decide (2 < a*B ∨ (2 = a*B ∧ Rat.sqrt a * Rat.sqrt a = a)))
  else none

/-- Every returned Boolean answers membership for the original finite rational
patches. Rational comparison and the integer square test suffice for replay. -/
theorem checkBudget_spec (a B : ℚ) (answer : Bool) :
    checkBudget a B = some answer ↔
      (0 < a ∧ a < 1) ∧ (answer = true ↔ ∃ (n : ℕ) (e g : Fin n → ℚ), FitsLifetime a B e g) := by
  by_cases valid : 0 < a ∧ a < 1
  · have roots : Rat.sqrt a * Rat.sqrt a = a ↔ ∃ x : ℚ, 0 < x ∧ x^2 = a := by
      constructor
      · intro h
        have pos : 0 < Rat.sqrt a := by
          have hn := Rat.sqrt_nonneg a
          by_contra! bad
          have hz := le_antisymm bad hn
          rw [hz, zero_mul] at h
          linarith only [h, valid.1]
        exact ⟨_, pos, by simpa only [pow_two] using h⟩
      · rintro ⟨x, _, hx⟩
        exact (Rat.exists_mul_self a).mp ⟨x, by simpa only [pow_two] using hx⟩
    have lt : 2 < a*B ↔ 2/a < B := by rw [div_lt_iff₀ valid.1, mul_comm B a]
    have eq : 2 = a*B ↔ B = 2/a := by rw [eq_div_iff valid.1.ne', mul_comm B a, eq_comm]
    have feasible : (2 < a*B ∨ (2 = a*B ∧ Rat.sqrt a * Rat.sqrt a = a)) ↔
        ∃ (n : ℕ) (e g : Fin n → ℚ), FitsLifetime a B e g := by
      rw [lt, eq, roots, rational_lifetime_image valid.1 valid.2]
    cases answer <;> simp [checkBudget, valid, ← feasible]
  · simp [checkBudget, valid]

end Max.FrozenPatchLifetimeHeat

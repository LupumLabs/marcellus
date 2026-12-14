import Navier.Stokes3Analytic.Observation.HeatMixedProjectedBounds
import Navier.Stokes3Analytic.Lattice

/-! An integer catalogue model for finite mixed-heat inputs. -/

namespace Navier.Stokes3Analytic.Observation.MixedScan

open Reference.Supplier

set_option autoImplicit false

private def coordinateRange (start : ℤ) (count : ℕ) : List ℤ :=
  (List.range count).map fun (i : ℕ) => Int.add start (Int.ofNat i)

private theorem mem_coordinateRange {start x : ℤ} {count : ℕ} :
    x ∈ coordinateRange start count ↔ start ≤ x ∧ x < start + (count : ℤ) := by
  unfold coordinateRange
  constructor
  · intro present
    obtain ⟨i, hi, rfl⟩ := List.mem_map.mp present
    have upper := List.mem_range.mp hi
    change start ≤ start + (i : ℤ) ∧ start + (i : ℤ) < start + (count : ℤ)
    exact ⟨by omega, by omega⟩
  · rintro ⟨lo, hi⟩
    let i := (x - start).toNat
    have inside : i < count := by dsimp [i]; omega
    exact List.mem_map.mpr ⟨i, List.mem_range.mpr inside, by dsimp [i]; omega⟩

/-- Traverse the nonnegative first half-width and the full remaining widths, with z fastest. -/
def traversal (N : Fin 3 → ℕ) : List Mode :=
  (coordinateRange 0 (N 0 + 1)).flatMap fun x =>
    (coordinateRange (-(N 1 : ℤ)) (2 * N 1 + 1)).flatMap fun y =>
      (coordinateRange (-(N 2 : ℤ)) (2 * N 2 + 1)).map fun z => ![x, y, z]

theorem mem_traversal {N : Fin 3 → ℕ} {j : Mode} :
    j ∈ traversal N ↔ InBox N j ∧ 0 ≤ j 0 := by
  unfold traversal
  simp only [List.mem_flatMap, List.mem_map, mem_coordinateRange]
  constructor
  · rintro ⟨x, hx, y, hy, z, hz, rfl⟩
    refine ⟨fun a => ?_, by simpa using hx.1⟩
    fin_cases a
    · change |x| ≤ (N 0 : ℤ)
      rw [abs_le]
      omega
    · change |y| ≤ (N 1 : ℤ)
      rw [abs_le]
      omega
    · change |z| ≤ (N 2 : ℤ)
      rw [abs_le]
      omega
  · rintro ⟨inside, first⟩
    have a := abs_le.mp (inside 0)
    have b := abs_le.mp (inside 1)
    have c := abs_le.mp (inside 2)
    refine ⟨j 0, ⟨by omega, by omega⟩, j 1, ⟨by omega, by omega⟩, j 2,
      ⟨by omega, by omega⟩, ?_⟩
    funext i
    fin_cases i <;> rfl

private def lexNegative (j : Mode) : Prop :=
  j 0 < 0 ∨ (j 0 = 0 ∧ j 1 < 0) ∨ (j 0 = 0 ∧ j 1 = 0 ∧ j 2 < 0)

private instance (j : Mode) : Decidable (lexNegative j) := by
  unfold lexNegative
  infer_instance

/-- The lexicographic comparison with the zero array used by `signed_key`. -/
def signedKey (j : Mode) : Mode := if lexNegative j then -j else j

theorem nonzero_signedKey_eq_iff {j : Mode} (nonzero : j ≠ 0) :
    signedKey j = j ↔ Positive j := by
  have neg_iff : lexNegative j ↔ Positive (-j) := by
    simp only [lexNegative, Positive, Pi.neg_apply, neg_eq_zero, neg_pos]
  have not_self_neg : -j ≠ j := by
    intro same
    apply nonzero
    funext a
    have h := congrFun same a
    simp only [Pi.neg_apply, Pi.zero_apply] at *
    omega
  rcases positive_or_neg nonzero with pos | neg
  · rw [signedKey, if_neg (mt neg_iff.mp (positive_not_neg pos))]
    simp [pos]
  · rw [signedKey, if_pos (neg_iff.mpr neg)]
    simp [not_self_neg, show ¬ Positive j from fun pos => positive_not_neg pos neg]

/-- The three signed adjugate remainders must vanish. -/
def adjugateTest (adj : IntMatrix) (det : ℤ) (j : Mode) : Bool :=
  ((adj.mulVec j 0).tmod det == 0) &&
    ((adj.mulVec j 1).tmod det == 0) &&
    ((adj.mulVec j 2).tmod det == 0)

theorem adjugateTest_eq_true_iff {adj : IntMatrix} {det : ℤ} {j : Mode} :
    adjugateTest adj det j = true ↔ ∀ a, det ∣ adj.mulVec j a := by
  simp only [adjugateTest, Bool.and_eq_true, beq_iff_eq, ← Int.dvd_iff_tmod_eq_zero]
  constructor
  · rintro ⟨⟨a, b⟩, c⟩ i
    fin_cases i
    · exact a
    · exact b
    · exact c
  · exact fun d => ⟨⟨d 0, d 1⟩, d 2⟩

theorem adjugateTest_lattice {K : IntMatrix} (det_nonzero : K.det ≠ 0) (j : Mode) :
    adjugateTest K.adjugate |K.det| j = true ↔ j ∈ Lattice.latticeOf K := by
  rw [adjugateTest_eq_true_iff, Lattice.mem_latticeOf]
  simp only [abs_dvd]
  constructor
  · intro d
    let pre : Mode := fun i => K.adjugate.mulVec j i / K.det
    have scale : K.det • pre = K.adjugate.mulVec j := by
      funext i
      exact Int.mul_ediv_cancel' (d i)
    have eq : K.det • K.mulVec pre = K.det • j := by
      rw [← Matrix.mulVec_smul, scale, Matrix.mulVec_mulVec, Matrix.mul_adjugate,
        Matrix.smul_mulVec, Matrix.one_mulVec]
    refine ⟨pre, ?_⟩
    funext i
    exact mul_left_cancel₀ det_nonzero (congrFun eq i)
  · rintro ⟨m, rfl⟩ a
    rw [Matrix.mulVec_mulVec, Matrix.adjugate_mul, Matrix.smul_mulVec, Matrix.one_mulVec]
    exact Int.dvd_mul_right _ _

abbrev radiusUnit : ℤ := 2 ^ 32

abbrev piUnit : ℤ := 2 ^ 48

/-- The outward lower radius word, in units of 2^-32. -/
def radiusLower (period piLo root : ℤ) : ℤ :=
  (2 * piLo * root).tdiv (period * piUnit)

/-- Inputs admitted by the sign, lattice and strict cutoff predicates.
A concrete collector also needs capacity and shifted-output checks. -/
def retained (N : Fin 3 → ℕ) (adj : IntMatrix) (det : ℤ) (lo : Mode → ℤ) : List Mode :=
  (traversal N).filter fun j =>
    decide (j ≠ 0 ∧ signedKey j = j ∧ adjugateTest adj det j = true ∧ lo j < 20 * radiusUnit)

theorem mem_retained {N : Fin 3 → ℕ} {K : IntMatrix} {lo : Mode → ℤ} (det_nonzero : K.det ≠ 0)
    {j : Mode} :
    j ∈ retained N K.adjugate |K.det| lo ↔
      InBox N j ∧ Positive j ∧ j ∈ Lattice.latticeOf K ∧ lo j < 20 * radiusUnit := by
  rw [retained, List.mem_filter, mem_traversal, decide_eq_true_eq, adjugateTest_lattice det_nonzero]
  constructor
  · rintro ⟨⟨inside, _⟩, nonzero, key, lattice, near⟩
    exact ⟨inside, (nonzero_signedKey_eq_iff nonzero).mp key, lattice, near⟩
  · rintro ⟨inside, pos, lattice, near⟩
    have first : 0 ≤ j 0 := by unfold Positive at pos; omega
    exact ⟨⟨inside, first⟩, positive_nonzero pos,
      (nonzero_signedKey_eq_iff (positive_nonzero pos)).mpr pos, lattice, near⟩

/-- A nonnegative floor root and the lower pi word give a lower physical radius. -/
theorem radiusLower_le {period piLo root norm : ℤ} (period_pos : 0 < period)
    (pi_nonneg : 0 ≤ piLo) (root_nonneg : 0 ≤ root)
    (pi_lower : (piLo : ℝ) / (piUnit : ℝ) ≤ Real.pi)
    (floor : root * root ≤ norm * radiusUnit ^ 2) :
    (radiusLower period piLo root : ℝ) / (radiusUnit : ℝ) ≤
      2 * Real.pi * √(norm : ℝ) / (period : ℝ) := by
  have grid_pos : (0 : ℝ) < (radiusUnit : ℝ) := by norm_num
  have pi_grid_pos : (0 : ℝ) < (piUnit : ℝ) := by norm_num
  have p_pos : (0 : ℝ) < (period : ℝ) := by exact_mod_cast period_pos
  have n0 : (0 : ℝ) ≤ (norm : ℝ) := by
    have h := (Int.mul_nonneg root_nonneg root_nonneg).trans floor
    exact_mod_cast (show 0 ≤ norm from nonneg_of_mul_nonneg_left h (by decide : 0 < radiusUnit ^ 2))
  have r0 : 0 ≤ (root : ℝ) / (radiusUnit : ℝ) := div_nonneg (by exact_mod_cast root_nonneg) grid_pos.le
  have root_le : (root : ℝ) / (radiusUnit : ℝ) ≤ √(norm : ℝ) := by
    refine (Real.le_sqrt r0 n0).mpr ?_
    rw [div_pow, div_le_iff₀ (pow_pos grid_pos 2)]
    exact_mod_cast (show root ^ 2 ≤ norm * radiusUnit ^ 2 by simpa only [pow_two] using floor)
  let num := 2 * piLo * root
  let den := period * piUnit
  have d_pos : 0 < den := by dsimp only [den]; positivity
  have n_nonneg : 0 ≤ num := by dsimp only [num]; positivity
  have rounded : radiusLower period piLo root * den ≤ num := by
    unfold radiusLower
    change num.tdiv den * den ≤ num
    rw [Int.tdiv_eq_ediv_of_nonneg n_nonneg]
    exact Int.ediv_mul_le _ d_pos.ne'
  have rounded_real : (radiusLower period piLo root : ℝ) ≤ (num : ℝ) / (den : ℝ) :=
    (le_div_iff₀ (by exact_mod_cast d_pos)).mpr (by exact_mod_cast rounded)
  calc
    _ ≤ (num : ℝ) / (den : ℝ) / (radiusUnit : ℝ) :=
      div_le_div_of_nonneg_right rounded_real grid_pos.le
    _ = 2 * ((piLo : ℝ) / (piUnit : ℝ)) * ((root : ℝ) / (radiusUnit : ℝ)) / (period : ℝ) := by
      dsimp only [num, den]
      push_cast
      field_simp [p_pos.ne', grid_pos.ne', pi_grid_pos.ne']
    _ ≤ _ := div_le_div_of_nonneg_right (mul_le_mul
      (mul_le_mul_of_nonneg_left pi_lower (by norm_num)) root_le r0 (by positivity)) p_pos.le

/-- The integer scan discharges the finite input coverage premise for physical frequency. -/
theorem covers_physical {N : Fin 3 → ℕ} {K : IntMatrix} {L : Lengths} {Krow : ℝ} {lo : Mode → ℤ}
    (det_nonzero : K.det ≠ 0) (cutoff : 20 ≤ Krow)
    (box : ∀ a, Krow * L.L a < 2 * (157 / 50) * ((N a : ℝ) + 1))
    (lower : ∀ j ∈ Lattice.latticeOf K, InBox N j → (lo j : ℝ) / (radiusUnit : ℝ) ≤ ‖kappa L j‖)
    (j : Mode) (member : j ∈ Lattice.latticeOf K) (nonzero : j ≠ 0) (near : ‖kappa L j‖ < 20) :
    j ∈ retained N K.adjugate |K.det| lo ∨ -j ∈ retained N K.adjugate |K.det| lo := by
  classical
  let inputs := (retained N K.adjugate |K.det| lo).toFinset
  have collect (m : Mode) (subgroup : m ∈ Lattice.latticeOf K) (inside : InBox N m)
      (positive : Positive m) (close : (lo m : ℝ) / (radiusUnit : ℝ) < 20) : m ∈ inputs := by
    have raw := (div_lt_iff₀ (show (0 : ℝ) < (radiusUnit : ℝ) by norm_num)).mp close
    have keep : lo m < 20 * radiusUnit := by exact_mod_cast raw
    exact List.mem_toFinset.mpr ((mem_retained det_nonzero).mpr ⟨inside, positive, subgroup, keep⟩)
  have covered := HeatMixedProjected.representatives_cover_of_box (inputs := inputs)
    cutoff box lower collect j member nonzero near
  simpa only [inputs, List.mem_toFinset] using covered

example :
    retained ![0, 1, 1] (1 : IntMatrix) 1 (fun _ => 0) =
      [![0, 0, 1], ![0, 1, -1], ![0, 1, 0], ![0, 1, 1]] := by decide

example :
    retained ![1, 0, 0] (1 : IntMatrix) 1 (fun _ => radiusLower 2 piUnit (20 * radiusUnit - 1)) =
      [![1, 0, 0]] ∧
    retained ![1, 0, 0] (1 : IntMatrix) 1 (fun _ => radiusLower 2 piUnit (20 * radiusUnit)) = [] := by
  decide

example : adjugateTest !![1, 0, 0; 0, -2, 0; 0, 0, -2] 2 ![2, 1, -1] = true ∧
    adjugateTest !![1, 0, 0; 0, -2, 0; 0, 0, -2] 2 ![1, 1, -1] = false := by decide

end Navier.Stokes3Analytic.Observation.MixedScan

/-- info: 'Navier.Stokes3Analytic.Observation.MixedScan.adjugateTest_lattice' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Stokes3Analytic.Observation.MixedScan.adjugateTest_lattice

/-- info: 'Navier.Stokes3Analytic.Observation.MixedScan.mem_retained' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Stokes3Analytic.Observation.MixedScan.mem_retained

/-- info: 'Navier.Stokes3Analytic.Observation.MixedScan.radiusLower_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Stokes3Analytic.Observation.MixedScan.radiusLower_le

/-- info: 'Navier.Stokes3Analytic.Observation.MixedScan.covers_physical' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Stokes3Analytic.Observation.MixedScan.covers_physical

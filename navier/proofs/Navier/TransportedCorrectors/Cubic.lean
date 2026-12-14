import Navier.ReachedBlockOrbit.ReachedQuery

/-!
# Transport of the pinned cubic

The terminal pairing uses the hat row on the final mesh. The
chronological certificate accounts for evolution and remap defects separately.
-/

namespace Navier.TransportedCorrectors.Cubic

open scoped BigOperators Matrix
open Set Navier.ReachedBlockOrbit
open Navier.ReachedBlockOrbit.Orbit (Node spacing)

noncomputable section

def psi (x : ℝ) : ℝ := x * (1 - x) * (2 * x - 1)

def psiFirst (x : ℝ) : ℝ := -6 * x ^ 2 + 6 * x - 1

def psiSecond (x : ℝ) : ℝ := 6 - 12 * x

@[simp] theorem psi_zero : psi 0 = 0 := by norm_num [psi]
@[simp] theorem psi_one : psi 1 = 0 := by norm_num [psi]

theorem hasDerivAt_psi (x : ℝ) : HasDerivAt psi (psiFirst x) x := by
  have h := ((hasDerivAt_id x).mul ((hasDerivAt_const x (1 : ℝ)).sub
    (hasDerivAt_id x))).mul (((hasDerivAt_id x).const_mul 2).sub (hasDerivAt_const x (1 : ℝ)))
  convert h using 1 <;> first | rfl | (simp [psiFirst]; ring)

theorem hasDerivAt_psiFirst (x : ℝ) : HasDerivAt psiFirst (psiSecond x) x := by
  have h := ((((hasDerivAt_id x).pow 2).const_mul (-6)).add
    ((hasDerivAt_id x).const_mul 6)).sub (hasDerivAt_const x (1 : ℝ))
  convert h using 1 <;> first | rfl | (simp [psiSecond]; ring)

theorem abs_deriv_psi_le {x : ℝ} (hx : x ∈ Icc (0 : ℝ) 1) : |deriv psi x| ≤ 1 := by
  rw [(hasDerivAt_psi x).deriv, abs_le, psiFirst]
  have hprod := mul_nonneg hx.1 (sub_nonneg.mpr hx.2)
  constructor <;> nlinarith only [hprod, sq_nonneg (x - 1 / 2)]

theorem abs_deriv2_psi_le {x : ℝ} (hx : x ∈ Icc (0 : ℝ) 1) : |deriv (deriv psi) x| ≤ 6 := by
  have h : deriv psi = psiFirst := funext fun x => (hasDerivAt_psi x).deriv
  rw [h, (hasDerivAt_psiFirst x).deriv, abs_le, psiSecond]
  constructor <;> linarith only [hx.1, hx.2]

theorem density_eq (x : ℝ) : Observation.density x = (3 / 8) * (2 * x - 1) := by
  unfold Observation.density
  ring

theorem integral_density_psi : (∫ x in (0 : ℝ)..1, Observation.density x * psi x) = 1 / 80 := by
  let primitive (x : ℝ) := -(3 / 10) * x ^ 5 + (3 / 4) * x ^ 4 - (5 / 8) * x ^ 3 + (3 / 16) * x ^ 2
  have hderiv (x : ℝ) : HasDerivAt primitive (Observation.density x * psi x) x := by
    have a := ((hasDerivAt_id x).pow 5).const_mul (-(3 / 10))
    have b := ((hasDerivAt_id x).pow 4).const_mul (3 / 4)
    have c := ((hasDerivAt_id x).pow 3).const_mul (5 / 8)
    have d := ((hasDerivAt_id x).pow 2).const_mul (3 / 16)
    convert ((a.add b).sub c).add d using 1 <;> first | rfl | (simp [Observation.density, psi]; ring)
  have hcont : Continuous (fun x => Observation.density x * psi x) := by
    unfold Observation.density psi
    fun_prop
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ => hderiv x)
    (hcont.intervalIntegrable 0 1)]
  norm_num [primitive]

private theorem continuous_density : Continuous Observation.density := by
  unfold Observation.density
  fun_prop

theorem integral_abs_density : (∫ x in (0 : ℝ)..1, |Observation.density x|) = 3 / 16 := by
  let primitive (x : ℝ) := (3 / 8) * (x - 1 / 2) ^ 2
  have hp (x : ℝ) : HasDerivAt primitive (Observation.density x) x := by
    convert (((hasDerivAt_id x).sub_const (1 / 2)).pow 2).const_mul (3 / 8) using 1 <;>
      first | rfl | (simp [Observation.density]; ring)
  have left : (∫ x in (0 : ℝ)..(1 / 2), |Observation.density x|) =
      -(∫ x in (0 : ℝ)..(1 / 2), Observation.density x) := by
    rw [← intervalIntegral.integral_neg]
    apply intervalIntegral.integral_congr
    intro x hx
    rw [uIcc_of_le (by norm_num : (0 : ℝ) ≤ 1 / 2)] at hx
    exact abs_of_nonpos (by unfold Observation.density; linarith only [hx.2])
  have right : (∫ x in (1 / 2 : ℝ)..1, |Observation.density x|) =
      ∫ x in (1 / 2 : ℝ)..1, Observation.density x := by
    apply intervalIntegral.integral_congr
    intro x hx
    rw [uIcc_of_le (by norm_num : (1 / 2 : ℝ) ≤ 1)] at hx
    exact abs_of_nonneg (by unfold Observation.density; linarith only [hx.1])
  rw [← intervalIntegral.integral_add_adjacent_intervals
    (continuous_density.abs.intervalIntegrable 0 (1 / 2))
    (continuous_density.abs.intervalIntegrable (1 / 2) 1), left, right,
    intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ => hp x)
      (continuous_density.intervalIntegrable 0 (1 / 2)),
    intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ => hp x)
      (continuous_density.intervalIntegrable (1 / 2) 1)]
  norm_num [primitive]

/-- The exact quadratic remainder after subtracting the linear term at `x`. -/
theorem taylor_identity (x y : ℝ) :
    psi y - psi x - psiFirst x * (y - x) = (y - x) ^ 2 * (3 - 4 * x - 2 * y) := by
  unfold psi psiFirst
  ring

theorem abs_taylor_remainder_le {x y : ℝ} (hx : x ∈ Icc (0 : ℝ) 1) (hy : y ∈ Icc (0 : ℝ) 1) :
    |psi y - psi x - psiFirst x * (y - x)| ≤ 3 * (y - x) ^ 2 := by
  rw [taylor_identity, abs_mul, abs_of_nonneg (sq_nonneg (y - x)), mul_comm 3]
  apply mul_le_mul_of_nonneg_left _ (sq_nonneg _)
  rw [abs_le]
  constructor <;> linarith only [hx.1, hx.2, hy.1, hy.2]

/-- The cubic error of a linear interpolant is divisible by the product of
the two distances to the cell endpoints. -/
theorem interpolation_identity {a b x : ℝ} (hab : a < b) :
    (psi a + (psi b - psi a) * ((x - a) / (b - a))) - psi x =
      (x - a) * (b - x) * (3 - 2 * (a + b + x)) := by
  unfold psi
  field_simp [sub_ne_zero.mpr hab.ne']
  ring

theorem abs_interpolation_defect_le {a b x : ℝ}
    (ha : 0 ≤ a) (hb : b ≤ 1) (hab : a < b) (hx : x ∈ Icc a b) :
    |(psi a + (psi b - psi a) * ((x - a) / (b - a))) - psi x| ≤
      3 * ((x - a) * (b - x)) := by
  have hprod := mul_nonneg (sub_nonneg.mpr hx.1) (sub_nonneg.mpr hx.2)
  rw [interpolation_identity hab, abs_mul, abs_of_nonneg hprod, mul_comm 3]
  apply mul_le_mul_of_nonneg_left _ hprod
  rw [abs_le]
  constructor <;> linarith only [ha, hb, hx.1, hx.2]

theorem abs_barycentric_defect_le {a b t : ℝ}
    (ha : 0 ≤ a) (hb : b ≤ 1) (hab : a < b) (ht : t ∈ Icc (0 : ℝ) 1) :
    |(1 - t) * psi a + t * psi b - psi ((1 - t) * a + t * b)| ≤
      3 * t * (1 - t) * (b - a) ^ 2 := by
  let x := (1 - t) * a + t * b
  have left : x - a = t * (b - a) := by dsimp [x]; ring
  have right : b - x = (1 - t) * (b - a) := by dsimp [x]; ring
  have hx : x ∈ Icc a b := ⟨sub_nonneg.mp (left ▸ mul_nonneg ht.1 (sub_nonneg.mpr hab.le)),
    sub_nonneg.mp (right ▸ mul_nonneg (sub_nonneg.mpr ht.2) (sub_nonneg.mpr hab.le))⟩
  have hratio : (x - a) / (b - a) = t := by
    rw [left, mul_div_cancel_right₀ _ (sub_ne_zero.mpr hab.ne')]
  calc
    _ = |(psi a + (psi b - psi a) * ((x - a) / (b - a))) - psi x| := by
      rw [hratio]
      congr 1
      change (1 - t) * psi a + t * psi b - psi x = _
      ring
    _ ≤ 3 * ((x - a) * (b - x)) := abs_interpolation_defect_le ha hb hab hx
    _ = _ := by rw [left, right]; ring

def sample (N : ℕ) (mesh : Bool) : Node N → ℝ := fun i => psi (Observation.node N mesh i)

private theorem node_mem {N : ℕ} (width : 0 < N) (mesh : Bool) (i : Node N) :
    Observation.node N mesh i ∈ Icc (0 : ℝ) 1 := by
  constructor
  · simpa using Observation.node_monotone width mesh (Fin.zero_le i)
  · simpa [Observation.node_last width] using Observation.node_monotone width mesh (Fin.le_last i)

private theorem inverseWidth_lower (N : ℕ) (mesh : Bool) (i : ℕ) :
    (3 / 4 : ℝ) ≤ Orbit.inverseWidth N mesh i := by
  unfold Orbit.inverseWidth ReachedWords.slopeMultiplier
  split_ifs <;> norm_num

private theorem inverseWidth_lower_of_not_first {N : ℕ} (mesh : Bool) {i : ℕ} (hi : i ≠ 1) :
    1 ≤ Orbit.inverseWidth N mesh i := by
  unfold Orbit.inverseWidth ReachedWords.slopeMultiplier
  split_ifs <;> norm_num

private theorem cell_gap_pos {N : ℕ} (mesh : Bool) (j : Fin N) :
    0 < Observation.node N mesh j.succ - Observation.node N mesh j.castSucc := by
  have h := ReachedQuery.inverseWidth_mul_observation_gap mesh j
  have hiw := inverseWidth_lower N mesh j.succ.val
  have hs := Orbit.spacing_pos (Nat.zero_lt_of_lt j.isLt)
  exact pos_of_mul_pos_right (h ▸ hs) (by linarith only [hiw])

private theorem cell_gap_le {N : ℕ} (mesh : Bool) (j : Fin N) :
    Observation.node N mesh j.succ - Observation.node N mesh j.castSucc ≤ (4 / 3) * spacing N := by
  have h := ReachedQuery.inverseWidth_mul_observation_gap mesh j
  have hgap := (cell_gap_pos mesh j).le
  have hle := mul_le_mul_of_nonneg_right (inverseWidth_lower N mesh j.succ.val) hgap
  rw [h] at hle
  linarith only [hle]

private theorem cell_gap_le_spacing {N : ℕ} (mesh : Bool) (j : Fin N) (hj : j.succ.val ≠ 1) :
    Observation.node N mesh j.succ - Observation.node N mesh j.castSucc ≤ spacing N := by
  have h := ReachedQuery.inverseWidth_mul_observation_gap mesh j
  have hle := mul_le_mul_of_nonneg_right (inverseWidth_lower_of_not_first (N := N) mesh hj)
    (cell_gap_pos mesh j).le
  rwa [h, one_mul] at hle

private theorem sum_cell_integrals {N : ℕ} (width : 0 < N) (mesh : Bool)
    {g : ℝ → ℝ} (hg : Continuous g) :
    (∑ j : Fin N, ∫ x in Observation.node N mesh j.castSucc..Observation.node N mesh j.succ, g x) =
      ∫ x in (0 : ℝ)..1, g x := by
  let primitive (i : Node N) := ∫ x in (0 : ℝ)..Observation.node N mesh i, g x
  have hterm (j : Fin N) : (∫ x in Observation.node N mesh j.castSucc..Observation.node N mesh j.succ, g x) =
      primitive j.succ - primitive j.castSucc := by
    apply eq_sub_of_add_eq
    rw [add_comm]
    exact intervalIntegral.integral_add_adjacent_intervals (hg.intervalIntegrable _ _)
      (hg.intervalIntegrable _ _)
  simp_rw [hterm, Finset.sum_sub_distrib]
  have hsum : (∑ j : Fin N, primitive j.succ) - (∑ j : Fin N, primitive j.castSucc) =
      primitive (Fin.last N) - primitive 0 := by
    linarith only [Fin.sum_univ_castSucc primitive, Fin.sum_univ_succ primitive]
  rw [hsum]
  simp [primitive, Observation.node_last width]

private theorem cell_pairing_error {a b h : ℝ} (ha : 0 ≤ a) (hb : b ≤ 1)
    (hab : a < b) (h0 : 0 ≤ h) (hgap : b - a ≤ (4 / 3) * h) :
    |Observation.cellIntegral a b (psi a) (psi b) - (∫ x in a..b, Observation.density x * psi x)| ≤
      (4 / 3 * h ^ 2) * ∫ x in a..b, |Observation.density x| := by
  let interp (x : ℝ) := psi a + (psi b - psi a) * ((x - a) / (b - a))
  have hc : Continuous (fun x => Observation.density x * (interp x - psi x)) := by
    unfold interp Observation.density psi
    fun_prop
  have hsplit : (∫ x in a..b, Observation.density x * (interp x - psi x)) =
      Observation.cellIntegral a b (psi a) (psi b) - (∫ x in a..b, Observation.density x * psi x) := by
    rw [Observation.cellIntegral_eq_integral]
    change _ = (∫ x in a..b, Observation.density x * interp x) - _
    simp_rw [mul_sub]
    rw [intervalIntegral.integral_sub] <;> apply Continuous.intervalIntegrable <;>
      simp only [interp, Observation.density, psi] <;> fun_prop
  rw [← hsplit, ← intervalIntegral.integral_const_mul]
  refine (intervalIntegral.abs_integral_le_integral_abs hab.le).trans
    (intervalIntegral.integral_mono_on hab.le (hc.abs.intervalIntegrable _ _)
      ((continuous_const.mul continuous_density.abs).intervalIntegrable _ _) ?_)
  intro x hx
  rw [abs_mul, mul_comm (4 / 3 * h ^ 2)]
  apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
  refine (abs_interpolation_defect_le ha hb hab hx).trans ?_
  have h1 := mul_le_mul hgap hgap (sub_nonneg.mpr hab.le) (by positivity : 0 ≤ (4 / 3) * h)
  nlinarith only [h1, sq_nonneg ((x - a) - (b - x))]

/-- The actual hat row loses at most `h²/4` from linear interpolation of the cubic. -/
theorem terminal_hat_budget {N : ℕ} (width : 0 < N) (mesh : Bool) :
    |Observation.weights N mesh ⬝ᵥ sample N mesh - 1 / 80| ≤ spacing N ^ 2 / 4 := by
  let cell (j : Fin N) := Observation.cellIntegral (Observation.node N mesh j.castSucc)
    (Observation.node N mesh j.succ) (sample N mesh j.castSucc) (sample N mesh j.succ)
  let g (x : ℝ) := Observation.density x * psi x
  have hg : Continuous g := by unfold g Observation.density psi; fun_prop
  have hrow : Observation.weights N mesh ⬝ᵥ sample N mesh = ∑ j : Fin N, cell j := by
    have h := Observation.evaluate_eq N mesh (sample N mesh)
    change 1 / 100 - 1 / 16 + (∑ j : Fin N, cell j) = _ at h
    linarith only [h]
  rw [hrow, ← integral_density_psi]
  change |(∑ j : Fin N, cell j) - (∫ x in (0 : ℝ)..1, g x)| ≤ _
  rw [← sum_cell_integrals width mesh hg, ← Finset.sum_sub_distrib]
  calc
    _ ≤ ∑ j : Fin N, |cell j - ∫ x in Observation.node N mesh j.castSucc..Observation.node N mesh j.succ, g x| :=
      Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ j : Fin N, (4 / 3 * spacing N ^ 2) *
        ∫ x in Observation.node N mesh j.castSucc..Observation.node N mesh j.succ, |Observation.density x| := by
      exact Finset.sum_le_sum fun j _ => cell_pairing_error (node_mem width mesh j.castSucc).1
        (node_mem width mesh j.succ).2 (sub_pos.mp (cell_gap_pos mesh j)) (Orbit.spacing_pos width).le
        (cell_gap_le mesh j)
    _ = _ := by
      rw [← Finset.mul_sum, sum_cell_integrals width mesh continuous_density.abs, integral_abs_density]
      ring

def evolutionRate (h : ℝ) : ℝ := 3 / 250 + (259 / 2000) * h

/-- A three-point row loses at most the absolute coordinate drift plus three
times the second moment about the center coordinate. -/
theorem abs_secant_row_defect {a x b α β : ℝ} (ha : a ∈ Icc (0 : ℝ) 1)
    (hx : x ∈ Icc (0 : ℝ) 1) (hb : b ∈ Icc (0 : ℝ) 1) (hα : 0 ≤ α) (hβ : 0 ≤ β) :
    |α * psi a + (1 - α - β) * psi x + β * psi b - psi x| ≤
      |β * (b - x) - α * (x - a)| + 3 * (α * (x - a) ^ 2 + β * (b - x) ^ 2) := by
  let left := psi a - psi x - psiFirst x * (a - x)
  let right := psi b - psi x - psiFirst x * (b - x)
  have hsplit : α * psi a + (1 - α - β) * psi x + β * psi b - psi x =
      psiFirst x * (β * (b - x) - α * (x - a)) + (α * left + β * right) := by
    unfold left right
    ring
  have hderiv : |psiFirst x| ≤ 1 := by rw [← (hasDerivAt_psi x).deriv]; exact abs_deriv_psi_le hx
  have hleft : |left| ≤ 3 * (x - a) ^ 2 := by
    rw [show (x - a) ^ 2 = (a - x) ^ 2 by ring]
    exact abs_taylor_remainder_le hx ha
  have hright : |right| ≤ 3 * (b - x) ^ 2 := abs_taylor_remainder_le hx hb
  rw [hsplit]
  refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
  · rw [abs_mul]
    simpa only [one_mul] using mul_le_mul_of_nonneg_right hderiv (abs_nonneg (β * (b - x) - α * (x - a)))
  · refine (abs_add_le _ _).trans ?_
    rw [abs_mul, abs_mul, abs_of_nonneg hα, abs_of_nonneg hβ]
    nlinarith only [mul_le_mul_of_nonneg_left hleft hα, mul_le_mul_of_nonneg_left hright hβ]

private theorem interior_indices {N : ℕ} {i : Node N} (inside : ¬ Orbit.Boundary i) :
    0 < i.val ∧ i.val < N := by
  have hi := i.isLt
  unfold Orbit.Boundary at inside
  omega

private theorem right_val {N : ℕ} {i : Node N} (inside : ¬ Orbit.Boundary i) :
    (Orbit.right i).val = i.val + 1 := by
  change min (i.val + 1) N = i.val + 1
  exact Nat.min_eq_left (interior_indices inside).2

private theorem shape_eq_node {N : ℕ} (width : 0 < N) (mesh : Bool) {i : Node N}
    (inside : ¬ Orbit.Boundary i) :
    Orbit.shape mesh i = (Observation.node N mesh i) * (1 - Observation.node N mesh i) / 2 := by
  have hn : (N : ℝ) ≠ 0 := by exact_mod_cast width.ne'
  rw [Observation.node_interior mesh (interior_indices inside).1 (interior_indices inside).2]
  unfold Orbit.shape ReachedWords.shape
  push_cast
  cases mesh <;> simp [ReachedWords.coordinateNum, ReachedWords.coordinateDen]
  field_simp

/-- The local cubic estimate for the reached secant, including partial
evolution. The starting-state tube is the premise used to control the drift. -/
theorem reached_evolution_defect {N j : ℕ} (width : 0 < N) {s : ℝ}
    (s0 : 0 ≤ s) (fits : s ≤ spacing N) (tube : Orbit.WindowTube N j) (i : Node N) :
    |((Orbit.evolution N j s width s0 fits tube).transport.val *ᵥ sample N (j % 2 = 1)) i -
        sample N (j % 2 = 1) i| ≤ s * evolutionRate (spacing N) := by
  rw [Orbit.evolution_action]
  by_cases pin : Orbit.Boundary i
  · simp [Orbit.alpha, Orbit.beta, pin]
    unfold evolutionRate
    positivity [Orbit.spacing_pos width]
  let mesh : Bool := j % 2 = 1
  let coord := Observation.node N mesh
  let dL := coord i - coord (Orbit.left i)
  let dR := coord (Orbit.right i) - coord i
  let α := Orbit.alpha N j s i
  let β := Orbit.beta N j s i
  let q := Orbit.shape mesh i
  let mL := Orbit.midpointLeft N j i
  let mR := Orbit.midpointRight N j i
  have hi := interior_indices pin
  let lCell : Fin N := ⟨i.val - 1, by omega⟩
  let rCell : Fin N := ⟨i.val, hi.2⟩
  have lLeft : lCell.castSucc = Orbit.left i := rfl
  have lRight : lCell.succ = i := Fin.ext (by change i.val - 1 + 1 = i.val; omega)
  have rLeft : rCell.castSucc = i := rfl
  have rRight : rCell.succ = Orbit.right i := Fin.ext (right_val pin).symm
  have hl := ReachedQuery.inverseWidth_mul_observation_gap mesh lCell
  have hr := ReachedQuery.inverseWidth_mul_observation_gap mesh rCell
  rw [lLeft, lRight] at hl
  rw [rLeft, rRight, right_val pin] at hr
  have dl0 : 0 < dL := by simpa only [lLeft, lRight] using cell_gap_pos mesh lCell
  have dr0 : 0 < dR := by simpa only [rLeft, rRight] using cell_gap_pos mesh rCell
  have hL := cell_gap_le mesh lCell
  have hR := cell_gap_le_spacing mesh rCell (by change i.val + 1 ≠ 1; omega)
  rw [lLeft, lRight] at hL
  rw [rLeft, rRight] at hR
  have hwidth : dL + dR ≤ (7 / 3) * spacing N := by linarith only [hL, hR]
  have hα : α * dL = s * Orbit.coeffL N j i := by
    unfold α Orbit.alpha
    rw [if_neg pin]
    calc
      _ = (s * Orbit.coeffL N j i) * (Orbit.inverseWidth N mesh i.val * dL * N) := by
        dsimp [mesh]; ring
      _ = _ := by
        rw [show Orbit.inverseWidth N mesh i.val * dL = spacing N from hl,
          Orbit.spacing_mul_width width, mul_one]
  have hβ : β * dR = s * Orbit.coeffR N j i := by
    unfold β Orbit.beta
    rw [if_neg pin]
    calc
      _ = (s * Orbit.coeffR N j i) * (Orbit.inverseWidth N mesh (i.val + 1) * dR * N) := by
        dsimp [mesh]; ring
      _ = _ := by
        rw [show Orbit.inverseWidth N mesh (i.val + 1) * dR = spacing N from hr,
          Orbit.spacing_mul_width width, mul_one]
  have hq : 0 ≤ q ∧ q ≤ 1 / 8 := by
    dsimp only [q]
    rw [shape_eq_node width mesh pin]
    have hx := node_mem width mesh i
    constructor
    · positivity [hx.1, sub_nonneg.mpr hx.2]
    · nlinarith only [sq_nonneg (Observation.node N mesh i - 1 / 2)]
  obtain ⟨hmL, hmR⟩ := tube.bounds i pin
  have hqmul {m : ℝ} (hm : |m| ≤ 24 / 25) : |q * m| ≤ 3 / 25 := by
    rw [abs_mul, abs_of_nonneg hq.1]
    calc
      _ ≤ (1 / 8) * (24 / 25) := mul_le_mul hq.2 hm (abs_nonneg _) (by norm_num)
      _ = _ := by norm_num
  have hcL : 0 ≤ Orbit.coeffL N j i ∧ Orbit.coeffL N j i ≤ 37 / 2000 := by
    have hm := abs_le.mp (hqmul hmL)
    change 0 ≤ 1 / 80 + q * mL / 20 ∧ 1 / 80 + q * mL / 20 ≤ _
    constructor <;> linarith only [hm.1, hm.2]
  have hcR : 0 ≤ Orbit.coeffR N j i ∧ Orbit.coeffR N j i ≤ 37 / 2000 := by
    have hm := abs_le.mp (hqmul hmR)
    change 0 ≤ 1 / 80 - q * mR / 20 ∧ 1 / 80 - q * mR / 20 ≤ _
    constructor <;> linarith only [hm.1, hm.2]
  have alpha0 : 0 ≤ α := nonneg_of_mul_nonneg_left (hα ▸ mul_nonneg s0 hcL.1) dl0
  have beta0 : 0 ≤ β := nonneg_of_mul_nonneg_left (hβ ▸ mul_nonneg s0 hcR.1) dr0
  have drift : β * dR - α * dL = -(s / 20) * (q * mL + q * mR) := by
    rw [hα, hβ]
    change s * (1 / 80 - q * mR / 20) - s * (1 / 80 + q * mL / 20) = _
    ring
  have hDrift : |β * dR - α * dL| ≤ (3 / 250) * s := by
    rw [drift, abs_mul, abs_neg, abs_of_nonneg (by positivity : 0 ≤ s / 20)]
    calc
      _ ≤ (s / 20) * (|q * mL| + |q * mR|) := mul_le_mul_of_nonneg_left (abs_add_le _ _) (by positivity)
      _ ≤ (s / 20) * (3 / 25 + 3 / 25) :=
        mul_le_mul_of_nonneg_left (add_le_add (hqmul hmL) (hqmul hmR)) (by positivity)
      _ = _ := by ring
  have hSecond : α * dL ^ 2 + β * dR ^ 2 ≤ (259 / 6000) * s * spacing N := by
    calc
      _ = (α * dL) * dL + (β * dR) * dR := by ring
      _ ≤ s * (37 / 2000) * dL + s * (37 / 2000) * dR := by
        rw [hα, hβ]
        exact add_le_add (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hcL.2 s0) dl0.le)
          (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hcR.2 s0) dr0.le)
      _ = s * (37 / 2000) * (dL + dR) := by ring
      _ ≤ s * (37 / 2000) * ((7 / 3) * spacing N) := mul_le_mul_of_nonneg_left hwidth (by positivity)
      _ = _ := by ring
  change |α * psi (coord (Orbit.left i)) + (1 - α - β) * psi (coord i) +
    β * psi (coord (Orbit.right i)) - psi (coord i)| ≤ _
  calc
    _ ≤ |β * dR - α * dL| + 3 * (α * dL ^ 2 + β * dR ^ 2) := abs_secant_row_defect
      (node_mem width mesh _) (node_mem width mesh _) (node_mem width mesh _) alpha0 beta0
    _ ≤ (3 / 250) * s + 3 * ((259 / 6000) * s * spacing N) :=
      add_le_add hDrift (mul_le_mul_of_nonneg_left hSecond (by norm_num))
    _ = _ := by unfold evolutionRate; ring

private theorem node_uniform {N : ℕ} (width : 0 < N) (i : Node N) :
    Observation.node N false i = (i.val : ℝ) * spacing N := by
  have hn : (N : ℝ) ≠ 0 := by exact_mod_cast width.ne'
  simp only [Observation.node, Bool.false_eq_true, if_false, add_zero]
  split_ifs with hzero hlast
  · simp [hzero]
  · simp [hlast, spacing, hn]
  · rw [spacing, div_eq_mul_inv, one_div]

private theorem node_shifted_interior {N : ℕ} {i : Node N} (hi : 0 < i.val) (hiN : i.val < N) :
    Observation.node N true i = ((i.val : ℝ) + 1 / 3) * spacing N := by
  rw [Observation.node_interior true hi hiN, spacing]
  simp only [if_true, div_eq_mul_inv, one_mul]

private theorem abs_barycentric_defect_of_gap {a b x t d : ℝ} (ha : 0 ≤ a) (hb : b ≤ 1)
    (hd : 0 < d) (ht : t ∈ Icc (0 : ℝ) 1) (hx : x = (1 - t) * a + t * b) (hgap : b - a = d) :
    |(1 - t) * psi a + t * psi b - psi x| ≤ 3 * t * (1 - t) * d ^ 2 := by
  have hab : a < b := sub_pos.mp (hgap ▸ hd)
  rw [hx, ← hgap]
  exact abs_barycentric_defect_le ha hb hab ht

/-- Both actual remaps satisfy the same cubic defect budget. The first
interior reverse row uses a `4h/3` cell and supplies the largest bound. -/
theorem reached_remap_defect {N : ℕ} (width : 0 < N) (mesh : Bool) (i : Node N) :
    |((Orbit.remap N mesh).val *ᵥ sample N mesh) i - sample N (!mesh) i| ≤ spacing N ^ 2 := by
  rw [Orbit.remap_action]
  by_cases pin : Orbit.Boundary i
  · rw [if_pos pin]
    rcases pin with h | h
    · have hi : i = 0 := Fin.ext h
      simp [hi, sample, sq_nonneg]
    · have hi : i = Fin.last N := Fin.ext h
      simp [hi, sample, Observation.node_last width, sq_nonneg]
  rw [if_neg pin]
  obtain ⟨ih0, ihN⟩ := interior_indices pin
  have hpos := Orbit.spacing_pos width
  let h := spacing N
  cases mesh with
  | false =>
    simp only [sample, Bool.false_eq_true, if_false, Bool.not_false]
    let a := Observation.node N false i
    let b := Observation.node N false (Orbit.right i)
    let x := Observation.node N true i
    have hcoords : a = (i.val : ℝ) * h ∧ b = ((i.val : ℝ) + 1) * h ∧
        x = ((i.val : ℝ) + 1 / 3) * h := by
      refine ⟨node_uniform width i, ?_, node_shifted_interior ih0 ihN⟩
      simp [b, h, node_uniform width, right_val pin, Nat.cast_add]
    have hx : x = (1 - 1 / 3) * a + (1 / 3) * b := by rw [hcoords.1, hcoords.2.1, hcoords.2.2]; ring
    have hgap : b - a = h := by rw [hcoords.1, hcoords.2.1]; ring
    calc
      _ = |(1 - 1 / 3) * psi a + (1 / 3) * psi b - psi x| := by congr 1; ring
      _ ≤ 3 * (1 / 3) * (1 - 1 / 3) * h ^ 2 := abs_barycentric_defect_of_gap
        (node_mem width false i).1 (node_mem width false (Orbit.right i)).2 hpos (by norm_num [Icc]) hx hgap
      _ ≤ h ^ 2 := by nlinarith only [sq_nonneg h]
  | true =>
    simp only [sample, if_true, Bool.not_true]
    let a := Observation.node N true (Orbit.left i)
    let b := Observation.node N true i
    let x := Observation.node N false i
    have hright : b = ((i.val : ℝ) + 1 / 3) * h := node_shifted_interior ih0 ihN
    have hdst : x = (i.val : ℝ) * h := node_uniform width i
    by_cases first : i.val = 1
    · rw [if_pos first]
      have hleft : a = 0 := by
        have hl : Orbit.left i = 0 := Fin.ext (by change i.val - 1 = 0; omega)
        simp [a, hl]
      have hx : x = (1 - 3 / 4) * a + (3 / 4) * b := by rw [hleft, hright, hdst, first]; push_cast; ring
      have hgap : b - a = (4 / 3) * h := by rw [hleft, hright, first]; push_cast; ring
      calc
        _ = |(1 - 3 / 4) * psi a + (3 / 4) * psi b - psi x| := by congr 1; ring
        _ ≤ 3 * (3 / 4) * (1 - 3 / 4) * ((4 / 3) * h) ^ 2 := abs_barycentric_defect_of_gap
          (node_mem width true (Orbit.left i)).1 (node_mem width true i).2 (by positivity)
          (by norm_num [Icc]) hx hgap
        _ = h ^ 2 := by ring
    · rw [if_neg first]
      have hleft : a = ((i.val : ℝ) - 1 + 1 / 3) * h := by
        have hl : 0 < (Orbit.left i).val := by change 0 < i.val - 1; omega
        have hln : (Orbit.left i).val < N := by change i.val - 1 < N; omega
        rw [show a = Observation.node N true (Orbit.left i) from rfl, node_shifted_interior hl hln]
        change (((i.val - 1 : ℕ) : ℝ) + 1 / 3) * h = _
        rw [Nat.cast_sub ih0, Nat.cast_one]
      have hx : x = (1 - 2 / 3) * a + (2 / 3) * b := by rw [hleft, hright, hdst]; ring
      have hgap : b - a = h := by rw [hleft, hright]; ring
      calc
        _ = |(1 - 2 / 3) * psi a + (2 / 3) * psi b - psi x| := by congr 1; ring
        _ ≤ 3 * (2 / 3) * (1 - 2 / 3) * h ^ 2 := abs_barycentric_defect_of_gap
          (node_mem width true (Orbit.left i)).1 (node_mem width true i).2 hpos (by norm_num [Icc]) hx hgap
        _ ≤ h ^ 2 := by nlinarith only [sq_nonneg h]

def remapCount {N : ℕ} : List (Blocks.Stage (Node N)) → ℕ
  | [] => 0
  | .evolve .. :: rest => remapCount rest
  | .remap _ :: rest => remapCount rest + 1

/-- The same mesh supplies both samples in an evolution. A remap exchanges
meshes. In each case the local defect is measured on the destination mesh. -/
inductive Chronological (N : ℕ) : Bool → List (Blocks.Stage (Node N)) → Bool → Prop
  | nil (mesh : Bool) : Chronological N mesh [] mesh
  | evolve {startMesh endMesh : Bool} {rest : List (Blocks.Stage (Node N))}
      (M : Blocks.Evolution (Node N)) (s : ℝ) (nonneg : 0 ≤ s)
      (defect : ∀ i, |(M.transport.val *ᵥ sample N startMesh) i - sample N startMesh i| ≤
        s * evolutionRate (spacing N))
      (tail : Chronological N startMesh rest endMesh) : Chronological N startMesh (.evolve M s nonneg :: rest) endMesh
  | remap {startMesh endMesh : Bool} {rest : List (Blocks.Stage (Node N))}
      (M : Blocks.Transport (Node N))
      (defect : ∀ i, |(M.val *ᵥ sample N startMesh) i - sample N (!startMesh) i| ≤ spacing N ^ 2)
      (tail : Chronological N (!startMesh) rest endMesh) : Chronological N startMesh (.remap M :: rest) endMesh

private theorem abs_transport_le {N : ℕ} (M : Blocks.Transport (Node N))
    {v : Node N → ℝ} {bound : ℝ} (hv : ∀ i, |v i| ≤ bound) (i : Node N) :
    |(M.val *ᵥ v) i| ≤ bound := by
  unfold Matrix.mulVec dotProduct
  calc
    _ ≤ ∑ j, |M.val i j * v j| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ j, M.val i j * bound := by
      refine Finset.sum_le_sum fun j _ => ?_
      have hm := Matrix.nonneg_of_mem_rowStochastic M.property (i := i) (j := j)
      rw [abs_mul, abs_of_nonneg hm]
      exact mul_le_mul_of_nonneg_left (hv j) hm
    _ = bound := by rw [← Finset.sum_mul, Matrix.sum_row_of_mem_rowStochastic M.property, one_mul]

private theorem propagate_defect {N : ℕ} (next later : Blocks.Transport (Node N))
    (first middle last : Node N → ℝ) {d e : ℝ}
    (hnext : ∀ i, |(next.val *ᵥ first) i - middle i| ≤ d)
    (hlater : ∀ i, |(later.val *ᵥ middle) i - last i| ≤ e) (i : Node N) :
    |((later * next).val *ᵥ first) i - last i| ≤ d + e := by
  have hsum : (later * next).val *ᵥ first - last =
      later.val *ᵥ (next.val *ᵥ first - middle) + (later.val *ᵥ middle - last) := by
    rw [Submonoid.coe_mul, ← Matrix.mulVec_mulVec, Matrix.mulVec_sub]
    abel
  change |((later * next).val *ᵥ first - last) i| ≤ _
  rw [hsum, Pi.add_apply]
  exact (abs_add_le _ _).trans (add_le_add
    (abs_transport_le later (v := next.val *ᵥ first - middle) hnext i) (hlater i))

def transportBudget (h elapsed : ℝ) (remaps : ℕ) : ℝ :=
  elapsed * evolutionRate h + (remaps : ℝ) * h ^ 2

/-- The hypothetical cubic input propagates through the homogeneous matrix
product of the query. -/
theorem Chronological.transport_defect {N : ℕ} {startMesh endMesh : Bool} {stages : List (Blocks.Stage (Node N))}
    (chain : Chronological N startMesh stages endMesh) : ∀ i,
    |((Blocks.transport stages).val *ᵥ sample N startMesh) i - sample N endMesh i| ≤
      transportBudget (spacing N) (Blocks.elapsed stages) (remapCount stages) := by
  induction chain with
  | nil mesh => simp [Blocks.transport, Blocks.elapsed, remapCount, transportBudget]
  | @evolve startMesh endMesh rest M s nonneg defect tail ih =>
    intro i
    have hl := propagate_defect M.transport (Blocks.transport rest) (sample N startMesh) (sample N startMesh)
      (sample N endMesh) defect ih i
    change _ ≤ transportBudget _ (s + Blocks.elapsed rest) _
    unfold transportBudget at hl ⊢
    simp only [Blocks.transport, Blocks.Stage.transport, remapCount]
    convert hl using 1
    ring
  | @remap startMesh endMesh rest M defect tail ih =>
    intro i
    have hl := propagate_defect M (Blocks.transport rest) (sample N startMesh) (sample N (!startMesh))
      (sample N endMesh) defect ih i
    simp only [Blocks.transport, Blocks.Stage.transport, Blocks.elapsed, Blocks.Stage.duration,
      zero_add, remapCount, transportBudget, Nat.cast_add, Nat.cast_one]
    unfold transportBudget at hl
    convert hl using 1
    ring

def margin (h : ℝ) : ℝ := 71 / 6400 - (33885 / 256000) * h - (7 / 16) * h ^ 2

theorem margin_at_max_step : margin (1 / 64) = 1169 / 131072 := by norm_num [margin]

theorem margin_at_width_sixty_four : margin (spacing 64) = 1169 / 131072 := by
  simpa [spacing] using margin_at_max_step

theorem margin_at_width_sixty_four_gap : margin (spacing 64) - 1 / 128 = 145 / 131072 := by
  norm_num [margin_at_width_sixty_four]

theorem one_div_128_lt_margin {h : ℝ} (nonneg : 0 ≤ h) (maxStep : h ≤ 1 / 64) :
    1 / 128 < margin h := by
  have hsq : h ^ 2 ≤ (1 / 64 : ℝ) ^ 2 := by
    nlinarith only [mul_nonneg (sub_nonneg.mpr maxStep) (show 0 ≤ 1 / 64 + h by positivity)]
  have hmono : margin (1 / 64) ≤ margin h := by
    unfold margin
    linarith only [maxStep, hsq]
  rw [margin_at_max_step] at hmono
  linarith only [hmono]

theorem one_div_128_lt_margin_of_width {N : ℕ} (width : 64 ≤ N) : 1 / 128 < margin (spacing N) := by
  apply one_div_128_lt_margin (Orbit.spacing_pos (by omega)).le
  exact one_div_le_one_div_of_le (by norm_num) (by exact_mod_cast width)

private theorem abs_pairing_le {N : ℕ} (mesh : Bool) (width : 0 < N)
    {v : Node N → ℝ} {d : ℝ} (hd : 0 ≤ d) (hv : ∀ i, |v i| ≤ d) :
    |Observation.weights N mesh ⬝ᵥ v| ≤ (3 / 16) * d := by
  unfold dotProduct
  calc
    _ ≤ ∑ i, |Observation.weights N mesh i * v i| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ i, |Observation.weights N mesh i| * d := by
      refine Finset.sum_le_sum fun i _ => ?_
      rw [abs_mul]
      exact mul_le_mul_of_nonneg_left (hv i) (abs_nonneg _)
    _ ≤ _ := by
      rw [← Finset.sum_mul]
      exact mul_le_mul_of_nonneg_right (Observation.mass_le width mesh) hd

/-- The finite suffix bound uses elapsed evolution and the scaled remap count.
For positive `h`, the count premise is precisely `count ≤ 5/(8h)+1`. -/
theorem Chronological.pairing_ge {N : ℕ} {startMesh endMesh : Bool} {stages : List (Blocks.Stage (Node N))}
    (chain : Chronological N startMesh stages endMesh) (width : 0 < N)
    (elapsed : Blocks.elapsed stages ≤ 5 / 8)
    (remaps : (remapCount stages : ℝ) * spacing N ≤ 5 / 8 + spacing N) :
    margin (spacing N) ≤ Observation.weights N endMesh ⬝ᵥ ((Blocks.transport stages).val *ᵥ sample N startMesh) := by
  let h := spacing N
  let d := transportBudget h (Blocks.elapsed stages) (remapCount stages)
  have h0 : 0 ≤ h := (Orbit.spacing_pos width).le
  have rate0 : 0 ≤ evolutionRate h := by unfold evolutionRate; positivity
  have d0 : 0 ≤ d := by dsimp [d, transportBudget]; positivity [Blocks.elapsed_nonneg stages]
  have he := mul_le_mul_of_nonneg_right elapsed rate0
  have hr := mul_le_mul_of_nonneg_right remaps h0
  have dbound : d ≤ (5 / 8) * evolutionRate h + (5 / 8 + h) * h := by
    dsimp [d, transportBudget, h] at he hr ⊢
    nlinarith only [he, hr]
  have cert := abs_pairing_le endMesh width (v := (Blocks.transport stages).val *ᵥ sample N startMesh -
    sample N endMesh) d0 chain.transport_defect
  rw [dotProduct_sub, abs_le] at cert
  have hinterp := (abs_le.mp (terminal_hat_budget width endMesh)).1
  have hdb := mul_le_mul_of_nonneg_left dbound (by norm_num : (0 : ℝ) ≤ 3 / 16)
  unfold margin
  unfold evolutionRate at hdb
  dsimp [h, d] at hdb cert
  nlinarith only [hdb, cert.1, hinterp]

theorem Chronological.pairing_gt_one_div_128 {N : ℕ} {startMesh endMesh : Bool}
    {stages : List (Blocks.Stage (Node N))} (chain : Chronological N startMesh stages endMesh) (width : 64 ≤ N)
    (elapsed : Blocks.elapsed stages ≤ 5 / 8)
    (remaps : (remapCount stages : ℝ) * spacing N ≤ 5 / 8 + spacing N) :
    1 / 128 < Observation.weights N endMesh ⬝ᵥ ((Blocks.transport stages).val *ᵥ sample N startMesh) :=
  (one_div_128_lt_margin_of_width width).trans_le (chain.pairing_ge (by omega) elapsed remaps)

section ReachedSuffix

open Blocks

variable {N m : ℕ}

theorem Chronological.append {start middle finish : Bool} {earlier later : List (Stage (Node N))}
    (first : Chronological N start earlier middle) (second : Chronological N middle later finish) :
    Chronological N start (earlier ++ later) finish := by
  induction first with
  | nil => exact second
  | evolve p s hs defect tail ih => exact .evolve p s hs defect (ih second)
  | remap M defect tail ih => exact .remap M defect (ih second)

/-- The mesh at a cut in the stage list, after the complete prefix up to that cut. -/
def meshAfter (mesh : Bool) : List (Stage (Node N)) → Bool
  | [] => mesh
  | .evolve .. :: rest => meshAfter mesh rest
  | .remap _ :: rest => meshAfter (!mesh) rest

theorem Chronological.suffix {start finish : Bool} {earlier later : List (Stage (Node N))}
    (chain : Chronological N start (earlier ++ later) finish) :
    Chronological N (meshAfter start earlier) later finish := by
  induction earlier generalizing start with
  | nil => exact chain
  | cons stage earlier ih =>
    cases chain with
    | evolve _ _ _ _ tail => exact ih tail
    | remap _ _ tail => exact ih tail

private theorem even_defect (b : ReachedQuery.Admitted N) (k : ℕ) (within : 2 * k < N)
    {s : ℝ} (s0 : 0 ≤ s) (fits : s ≤ spacing N) (i : Node N) :
    |((b.evolve (2 * k) within s s0 fits).transport.val *ᵥ sample N false) i - sample N false i| ≤
      s * evolutionRate (spacing N) := by
  have parity : (2 * k) % 2 = 0 := by omega
  simpa [parity, ReachedQuery.Admitted.evolve] using reached_evolution_defect b.width s0 fits (b.tube _ within) i

private theorem odd_defect (b : ReachedQuery.Admitted N) (k : ℕ) (within : 2 * k + 1 < N)
    {s : ℝ} (s0 : 0 ≤ s) (fits : s ≤ spacing N) (i : Node N) :
    |((b.evolve (2 * k + 1) within s s0 fits).transport.val *ᵥ sample N true) i - sample N true i| ≤
      s * evolutionRate (spacing N) := by
  have parity : (2 * k + 1) % 2 = 1 := by omega
  simpa [parity, ReachedQuery.Admitted.evolve] using reached_evolution_defect b.width s0 fits (b.tube _ within) i

private theorem pair_chronological (b : ReachedQuery.Admitted N) (k : ℕ) (within : 2 * k + 1 < N) :
    Chronological N false ((b.pair k within).stages (spacing N) b.spacing_nonneg) false := by
  exact .evolve _ _ _ (even_defect b k (by omega) b.spacing_nonneg le_rfl)
    (.remap _ (reached_remap_defect b.width false)
      (.evolve _ _ _ (odd_defect b k within b.spacing_nonneg le_rfl)
        (.remap _ (reached_remap_defect b.width true) (.nil false))))

private theorem pairs_chronological (b : ReachedQuery.Admitted N) (first count : ℕ)
    (within : 2 * (first + count) ≤ N) :
    Chronological N false (pairsStages (b.pairsFrom first count within) (spacing N) b.spacing_nonneg) false := by
  induction count generalizing first with
  | zero => exact .nil false
  | succ count ih =>
    exact (pair_chronological b first (by omega)).append (ih (first + 1) (by omega))

private theorem blocks_chronological (b : ReachedQuery.Admitted N) (first m count : ℕ)
    (within : 2 * (first + m * count) ≤ N) :
    Chronological N false (blocksStages (b.blocksFrom first m count within) (spacing N) b.spacing_nonneg) false := by
  induction count generalizing first with
  | zero => exact .nil false
  | succ count ih =>
    have hb : 2 * (first + m) ≤ N := by rw [Nat.mul_succ] at within; omega
    have hr : 2 * (first + m + m * count) ≤ N := by rw [Nat.mul_succ] at within; omega
    exact (pairs_chronological b first m hb).append (ih (first + m) hr)

private theorem fragment_chronological (b : ReachedQuery.Admitted N) (k : ℕ) (within : 2 * k + 1 < N)
    (stop : ReachedQuery.Stop (spacing N)) :
    Chronological N false ((stop.fragment b k within).stages b.spacing_nonneg) stop.shifted := by
  cases stop with
  | outgoingUniform => exact .nil false
  | inUniform s positive fits =>
    exact .evolve _ _ _ (even_defect b k (by omega) positive.le fits) (.nil false)
  | outgoingShifted =>
    exact .evolve _ _ _ (even_defect b k (by omega) b.spacing_nonneg le_rfl)
      (.remap _ (reached_remap_defect b.width false) (.nil true))
  | inShifted s positive fits =>
    exact .evolve _ _ _ (even_defect b k (by omega) b.spacing_nonneg le_rfl)
      (.remap _ (reached_remap_defect b.width false)
        (.evolve _ _ _ (odd_defect b k within positive.le fits) (.nil true)))

theorem reached_query_chronological (q : ReachedQuery.Query N m) (b : ReachedQuery.Admitted N)
    (within : 2 * q.pairIndex + 1 < N) :
    Chronological N false ((q.blocks b within).stages b.spacing_nonneg) q.stop.shifted := by
  simp only [Blocks.Query.stages, ReachedQuery.Query.blocks, Tail.stages]
  exact (pairs_chronological b 0 q.startup _).append
    ((blocks_chronological b q.startup m q.completed _).append
      ((pairs_chronological b q.blockEnd q.unfinishedPairs.val _).append
        (fragment_chronological b q.pairIndex within q.stop)))

theorem remapCount_append (earlier later : List (Stage (Node N))) :
    remapCount (earlier ++ later) = remapCount earlier + remapCount later := by
  induction earlier with
  | nil => simp [remapCount]
  | cons stage earlier ih =>
    cases stage with
    | evolve => simpa only [List.cons_append, remapCount] using ih
    | remap =>
      simp only [List.cons_append, remapCount, ih]
      omega

private theorem remapCount_pairs (pairs : List (Pair (Node N))) {h : ℝ} (h0 : 0 ≤ h) :
    remapCount (pairsStages pairs h h0) = 2 * pairs.length := by
  induction pairs with
  | nil => rfl
  | cons first rest ih =>
    simp [pairsStages, remapCount, Pair.stages, Nat.mul_succ] at ih ⊢
    omega

private theorem remapCount_blocks (b : ReachedQuery.Admitted N) (first m count : ℕ)
    (within : 2 * (first + m * count) ≤ N) :
    remapCount (blocksStages (b.blocksFrom first m count within) (spacing N) b.spacing_nonneg) = 2 * (m * count) := by
  induction count generalizing first with
  | zero => simp [ReachedQuery.Admitted.blocksFrom, blocksStages, remapCount]
  | succ count ih =>
    rw [ReachedQuery.Admitted.blocksFrom, blocksStages, List.flatMap_cons, remapCount_append,
      Block.stages, ReachedQuery.Admitted.block, remapCount_pairs, b.pairsFrom_length]
    change 2 * m + remapCount (blocksStages (b.blocksFrom (first + m) m count _) (spacing N)
      b.spacing_nonneg) = 2 * (m * (count + 1))
    rw [ih, Nat.mul_succ, Nat.mul_add, add_comm]

private theorem remapCount_fragment_le {h : ℝ} (fragment : PairFragment (Node N) h) (h0 : 0 ≤ h) :
    remapCount (fragment.stages h0) ≤ 1 := by
  cases fragment <;> simp [PairFragment.stages, remapCount]

theorem reached_query_remapCount_le (q : ReachedQuery.Query N m) (b : ReachedQuery.Admitted N)
    (within : 2 * q.pairIndex + 1 < N) :
    remapCount ((q.blocks b within).stages b.spacing_nonneg) ≤ 2 * q.pairIndex + 1 := by
  simp only [Blocks.Query.stages, ReachedQuery.Query.blocks, Tail.stages, remapCount_append,
    remapCount_pairs, remapCount_blocks, b.pairsFrom_length]
  have h := remapCount_fragment_le (q.stop.fragment b q.pairIndex within) b.spacing_nonneg
  have index_eq : q.pairIndex = q.startup + m * q.completed + q.unfinishedPairs.val := rfl
  omega

/-- Insert the cubic immediately after any prefix of a reached query and
transport it through the remaining actual stages. The prefix fixes the mesh
of the insertion, and the query fixes the terminal hat row and trace. -/
theorem reached_suffix_pairing_ge (q : ReachedQuery.Query N m) (b : ReachedQuery.Admitted N)
    (within : 2 * q.pairIndex + 1 < N) (inBracket : q.time ≤ 5 / 8)
    {earlier later : List (Stage (Node N))} (cut : (q.blocks b within).stages b.spacing_nonneg = earlier ++ later) :
    margin (spacing N) ≤ (q.blocks b within).ell ⬝ᵥ
      ((transport later).val *ᵥ sample N (meshAfter false earlier)) := by
  have chron := reached_query_chronological q b within
  rw [cut] at chron
  have helapsed : elapsed later ≤ 5 / 8 := by
    have h := q.elapsed_eq_time b within
    rw [cut, elapsed_append] at h
    linarith only [h, elapsed_nonneg earlier, inBracket]
  have hremaps : (remapCount later : ℝ) * spacing N ≤ 5 / 8 + spacing N := by
    have hc := reached_query_remapCount_le q b within
    rw [cut, remapCount_append] at hc
    have hcount : (remapCount later : ℝ) ≤ 2 * (q.pairIndex : ℝ) + 1 := by
      have hcount : remapCount later ≤ 2 * q.pairIndex + 1 := by omega
      exact_mod_cast hcount
    have htime : 2 * (q.pairIndex : ℝ) * spacing N ≤ 5 / 8 := by
      have hstop := q.stop.duration_nonneg b.spacing_nonneg
      unfold ReachedQuery.Query.time at inBracket
      linarith only [inBracket, hstop]
    have hscaled := mul_le_mul_of_nonneg_right hcount b.spacing_nonneg
    linarith only [hscaled, htime]
  exact chron.suffix.pairing_ge b.width helapsed hremaps

theorem reached_suffix_pairing_gt_one_div_128 (q : ReachedQuery.Query N m) (b : ReachedQuery.Admitted N)
    (width : 64 ≤ N) (inBracket : q.time ≤ 5 / 8) {earlier later : List (Stage (Node N))}
    (cut : (q.blocks b (q.within_of_time_le (by omega) inBracket)).stages b.spacing_nonneg = earlier ++ later) :
    1 / 128 < (q.blocks b (q.within_of_time_le (by omega) inBracket)).ell ⬝ᵥ
      ((transport later).val *ᵥ sample N (meshAfter false earlier)) :=
  (one_div_128_lt_margin_of_width width).trans_le (reached_suffix_pairing_ge q b _ inBracket cut)

end ReachedSuffix

end

end Navier.TransportedCorrectors.Cubic

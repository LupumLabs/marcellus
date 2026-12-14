import Navier.Analysis.PeakCell
import Navier.Analysis.TrialSeparation
import Navier.Analysis.ReducedCurvature
import Navier.CyclicTail.Capture.Funs

/-! A strict outward-rounded budget for the motion of a maximizing direction. -/

namespace Navier.CyclicTail

open Aeneas Aeneas.Std WP Result NavierCyclicTailCapture
open hom_poly.cyclic hom_poly.kernel

set_option autoImplicit false

private theorem word_bound (x : U64) : x.val ≤ 2 ^ 64 - 1 := by
  have := U64.lt_succ_max x
  omega

private theorem word_mul (x : U128) (y : U64) (hx : x.val ≤ 2 ^ 64 - 1) :
    ∃ z : U128, x * UScalar.cast .U128 y = ok z ∧ z.val = x.val * y.val := by
  simpa only [U64.cast_U128_val_eq] using spec_imp_exists (U128.mul_spec
    (x := x) (y := UScalar.cast .U128 y)
    (by rw [U64.cast_U128_val_eq, U128.max_eq]
        exact (Nat.mul_le_mul hx (word_bound y)).trans (by decide)))

theorem check_peak_curvature_exact (b : PeakCurvature) :
    check_peak_curvature b = ok
      (if b.gap_floor.val = 0 then HomStatus.InvalidScale
       else if 2 * b.residual_cap.val ^ 2 <
           (b.fixed_drop.val - (b.target_charge.val + 2 * b.energy_cap.val)) * b.gap_floor.val
         then HomStatus.Ok else HomStatus.BracketFailed) := by
  obtain ⟨e, he, ev⟩ := word_mul 2#u128 b.energy_cap (by decide)
  rw [UScalar.ofNatCore_val_eq] at ev
  obtain ⟨c, hc, cv⟩ := spec_imp_exists (U128.add_spec
    (x := UScalar.cast .U128 b.target_charge) (y := e)
    (by rw [U64.cast_U128_val_eq, ev, U128.max_eq]
        have := word_bound b.target_charge
        have := word_bound b.energy_cap
        omega))
  rw [U64.cast_U128_val_eq, ev] at cv
  simp only [check_peak_curvature, UScalar.eq_equiv, UScalar.ofNatCore_val_eq, lift, bind_tc_ok,
    he, hc, ge_iff_le, UScalar.le_equiv, U64.cast_U128_val_eq, cv, sq]
  split
  · rfl
  split
  next h => simp [Nat.sub_eq_zero_of_le h]
  next h =>
    obtain ⟨d, hd, dv, _⟩ := spec_imp_exists (U128.sub_spec
      (x := UScalar.cast .U128 b.fixed_drop) (y := c) (by rw [U64.cast_U128_val_eq, cv]; omega))
    rw [U64.cast_U128_val_eq, cv] at dv
    obtain ⟨p, hp, pv⟩ := word_mul d b.gap_floor
      (by rw [dv]; exact (Nat.sub_le ..).trans (word_bound _))
    rw [dv] at pv
    obtain ⟨r, hr, rv⟩ := word_mul (UScalar.cast .U128 b.residual_cap) b.residual_cap
      (by rw [U64.cast_U128_val_eq]; exact word_bound _)
    rw [U64.cast_U128_val_eq] at rv
    simp only [hd, hp, hr, bind_tc_ok, pv, rv]
    split
    · rw [if_neg (by omega)]
    · obtain ⟨s, hs, sv, _⟩ := spec_imp_exists (U128.sub_spec (x := p) (y := r)
        (by rw [pv, rv]; omega))
      simp only [hs, bind_tc_ok, UScalar.lt_equiv, sv, pv, rv]
      split_ifs <;> first | rfl | omega

theorem check_peak_curvature_iff (b : PeakCurvature) :
    check_peak_curvature b = ok HomStatus.Ok ↔
      0 < b.gap_floor.val ∧ 2 * b.residual_cap.val ^ 2 <
        (b.fixed_drop.val - (b.target_charge.val + 2 * b.energy_cap.val)) * b.gap_floor.val := by
  rw [check_peak_curvature_exact, Result.ok.injEq]
  split_ifs <;> simp <;> omega

open Filter Topology Navier.Analysis.ReducedCurvature
open scoped InnerProductSpace

/-- The numerical words are meaningful only for one common positive unit
and bounds on the same differentiable eigenbranch and trial solve. -/
theorem peak_curvature_sound {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (b : PeakCurvature) (run : check_peak_curvature b = ok HomStatus.Ok)
    {u t c : ℝ} (hu : 0 < u)
    {M : ℝ → E →L[ℝ] E} {v : ℝ → E} {μ : ℝ → ℝ}
    (h : ∀ᶠ s in 𝓝 t, EigenpairAt M v μ s)
    (dd : DifferentiableAt ℝ (deriv M) t) (pos : 0 < μ t)
    (gap : ∀ x, ⟪v t, x⟫_ℝ = 0 →
      (b.gap_floor.val : ℝ) * u * ‖x‖ ^ 2 ≤ ⟪x, shift (μ t) (M t) x⟫_ℝ)
    (z : E) (fixed : ⟪v t, deriv (deriv M) t (v t)⟫_ℝ ≤ -((b.fixed_drop.val : ℝ) * u))
    (target : 2 * c * μ t ≤ (b.target_charge.val : ℝ) * u)
    (trial : trialEnergy (forcing (deriv M t) (v t)) z (shift (μ t) (M t) z) ≤
      (b.energy_cap.val : ℝ) * u)
    (err : ‖forcing (deriv M t) (v t) - shift (μ t) (M t) z‖ ≤ (b.residual_cap.val : ℝ) * u) :
    deriv (deriv (fun s => Real.log (μ s) / 2)) t < -c := by
  obtain ⟨positive, sep⟩ := (check_peak_curvature_iff b).mp run
  have payable : b.target_charge.val + 2 * b.energy_cap.val ≤ b.fixed_drop.val := by
    by_contra! bad
    rw [Nat.sub_eq_zero_of_le bad.le, zero_mul] at sep
    omega
  have budget := (Nat.cast_lt (α := ℝ)).mpr sep
  rw [Nat.cast_mul _ b.gap_floor.val, Nat.cast_sub payable] at budget
  push_cast at budget
  refine log_curvature_lt_of_bounds h dd pos (mul_pos (by exact_mod_cast positive) hu)
    gap z fixed target trial err ?_
  nlinarith only [mul_lt_mul_of_pos_right budget (sq_pos_of_pos hu)]

theorem curvature_budget_example :
    check_peak_curvature ⟨6200#u64, 174000#u64, 36100#u64, 34#u64, 101200#u64⟩ = ok HomStatus.Ok :=
  (check_peak_curvature_iff _).mpr (by decide)

open Navier.Analysis

/-- One closed cell, with a trial complement bound instead of a gap on
the unknown true complement. The eigenbranch and actions remain inputs. -/
theorem sector_peak_cell {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {M : ℝ → E →L[ℝ] E} {v : ℝ → E} {μ : ℝ → ℝ}
    (branch : ∀ t ∈ Set.Icc (0.27608 : ℝ) 0.27610, ∀ᶠ s in 𝓝 t, EigenpairAt M v μ s)
    (dd : ∀ t ∈ Set.Icc (0.27608 : ℝ) 0.27610, DifferentiableAt ℝ (deriv M) t)
    (high : ∀ t ∈ Set.Icc (0.27608 : ℝ) 0.27610, 257 / 250 ≤ μ t)
    (cap : ∀ t ∈ Set.Icc (0.27608 : ℝ) 0.27610, ∃ w : E, ∀ x : E,
      ⟪w, x⟫_ℝ = 0 → ⟪x, M t x⟫_ℝ ≤ 483 / 500 * ‖x‖ ^ 2)
    (fixed : ∀ t ∈ Set.Icc (0.27608 : ℝ) 0.27610, ⟪v t, deriv (deriv M) t (v t)⟫_ℝ ≤ -1.74)
    (upper : ∀ t ∈ Set.Icc (0.27608 : ℝ) 0.27610, μ t ≤ 1.03231)
    (solve : ∀ t ∈ Set.Icc (0.27608 : ℝ) 0.27610, ∃ z : E,
      trialEnergy (forcing (deriv M t) (v t)) z (shift (μ t) (M t) z) ≤ 0.361 ∧
      ‖forcing (deriv M t) (v t) - shift (μ t) (M t) z‖ ≤ 0.00034)
    (slope : |deriv (fun t => Real.log (μ t) / 2) 0.27609| ≤ 0.00000344) :
    PeakCell.Certificate (fun t => Real.log (μ t) / 2) 0.27608 0.27610 0.27609 0.00000344 0.49 := by
  have pos (t : ℝ) (ht : t ∈ Set.Icc (0.27608 : ℝ) 0.27610) : 0 < μ t :=
    lt_of_lt_of_le (by norm_num) (high t ht)
  refine PeakCell.peak_cell_certificate (fun t ht =>
    (((eigenvalue_deriv (branch t ht)).log (pos t ht).ne').div_const 2).differentiableAt)
    (fun t ht => (log_second (branch t ht) (dd t ht) (pos t ht)).differentiableAt) ?_ slope
  intro t ht
  obtain ⟨w, hw⟩ := cap t ht
  obtain ⟨z, energy, err⟩ := solve t ht
  have pair := (branch t ht).self_of_nhds
  have gap := trial_coercive (M := M t) pair.sym hw pair.unit pair.eigen (by norm_num) (high t ht)
  refine (peak_curvature_sound _ curvature_budget_example (u := 0.00001) (by norm_num)
    (branch t ht) (dd t ht) (pos t ht) ?_ z ?_ ?_ ?_ ?_).le
  · intro x hx
    refine le_trans (mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)) (gap x hx)
    norm_num [UScalar.ofNatCore_val_eq]
  · exact (fixed t ht).trans (by norm_num [UScalar.ofNatCore_val_eq])
  · norm_num [UScalar.ofNatCore_val_eq]
    linarith only [upper t ht]
  · exact energy.trans (by norm_num [UScalar.ofNatCore_val_eq])
  · exact err.trans (by norm_num [UScalar.ofNatCore_val_eq])

/-- The row (1 − t², 2t) has a strict local minimum in squared norm
where its maximizing input at zero has a strict local maximum.
Its gap is 1 and the exact motion energy is 4. Omitting that energy
would falsely certify negative curvature even with zero residual. -/
theorem frozen_direction_reversal :
    (∀ t : ℝ, IsGreatest {g : ℝ | ∃ x y : ℝ, x ^ 2 + y ^ 2 = 1 ∧
      ((1 - t ^ 2) * x + 2 * t * y) ^ 2 = g} ((1 + t ^ 2) ^ 2)) ∧
    deriv (deriv (fun t : ℝ => (1 - t ^ 2) ^ 2)) 0 = -4 ∧
    deriv (deriv (fun t : ℝ => (1 + t ^ 2) ^ 2)) 0 = 4 ∧
    check_peak_curvature ⟨1#u64, 4#u64, 4#u64, 0#u64, 0#u64⟩ = ok HomStatus.BracketFailed ∧
    check_peak_curvature ⟨1#u64, 4#u64, 0#u64, 0#u64, 0#u64⟩ = ok HomStatus.Ok := by
  have second (a : ℝ) : deriv (deriv (fun t : ℝ => (1 + a * t ^ 2) ^ 2)) 0 = 4 * a := by
    have first : deriv (fun t : ℝ => (1 + a * t ^ 2) ^ 2) =
        fun t => 2 * (1 + a * t ^ 2) * (a * (2 * t)) := by
      funext t
      simpa using! (((((hasDerivAt_id' t).pow 2).const_mul a).const_add 1).pow 2).deriv
    rw [first]
    have d := (((((hasDerivAt_id' (0 : ℝ)).pow 2).const_mul a).const_add 1).const_mul 2).mul
      (((hasDerivAt_id' (0 : ℝ)).const_mul 2).const_mul a)
    exact d.deriv.trans (by norm_num; ring)
  refine ⟨?_, by simpa [sub_eq_add_neg] using second (-1), by simpa using second 1,
    by norm_num [check_peak_curvature_exact, UScalar.ofNatCore_val_eq],
    (check_peak_curvature_iff _).mpr (by decide)⟩
  intro t
  constructor
  · refine ⟨(1 - t ^ 2) / (1 + t ^ 2), 2 * t / (1 + t ^ 2), ?_, ?_⟩ <;>
      field_simp <;> ring
  · rintro _ ⟨x, y, unit, rfl⟩
    calc
      _ ≤ ((1 - t ^ 2) * x + 2 * t * y) ^ 2 + ((1 - t ^ 2) * y - 2 * t * x) ^ 2 :=
        le_add_of_nonneg_right (sq_nonneg _)
      _ = (1 + t ^ 2) ^ 2 * (x ^ 2 + y ^ 2) := by ring
      _ = _ := by rw [unit, mul_one]

end Navier.CyclicTail

/-- info: 'Navier.CyclicTail.curvature_budget_example' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.CyclicTail.curvature_budget_example

/-- info: 'Navier.CyclicTail.sector_peak_cell' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.CyclicTail.sector_peak_cell

/-- info: 'Navier.CyclicTail.frozen_direction_reversal' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.CyclicTail.frozen_direction_reversal

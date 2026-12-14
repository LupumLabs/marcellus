import Navier.Analysis.ShearJetTransfer
import Navier.Analysis.ShearRelative

/-!
# Finite budgets for the nonlinear sign test

Growth of the initial displacement and response to the trial residual
are kept separate. Only the former has to be absorbed by the ball loss.
The Fourier bounds and the identification of the cubic moment remain
inputs, as do the testing identities and existence of a lower witness.
-/

namespace Navier.Shear.Nonlinear

open Set Real MeasureTheory
open scoped InnerProductSpace

set_option autoImplicit false
noncomputable section

variable {H V : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
  [AddCommGroup V] [Module ℝ V] {ε t : ℝ}

private theorem exp_six : exp 6 ≤ 404 := by
  have h := pow_le_pow_left₀ (exp_pos _).le exp_one_lt_d9.le 6
  rw [← exp_nat_mul] at h
  norm_num at h
  linarith

/-- Specialize the energy argument to a trial with both ordered third-order
interactions and a fourth-order self interaction. -/
theorem EnergyTests.jet_budget {P : EnergyForms V H} {u f g : ℝ → V} {v : ℝ → H} {k : H}
    (tests : EnergyTests P v (fun s => ε • P.lift (f s) + ε^2 • P.lift (g s)) u
      (fun s => ε • f s + ε^2 • g s) (fun s => P.jetResidual (f s) (g s) ε) t)
    (ht : t ≤ 1) (hε : ε ∈ Icc (0 : ℝ) (2 / 10^8))
    (linear : ∀ x, P.L x x ≤ 5 * ‖P.lift x‖ ^ 2)
    (grad : ∀ᵐ s ∂volume.restrict (Icc 0 t), ∀ x,
      P.B x (f s) x ≤ 17 * ‖P.lift x‖ ^ 2 ∧ P.B x (g s) x ≤ 43 * ‖P.lift x‖ ^ 2)
    (size : ∀ᵐ s ∂volume.restrict (Icc 0 t), ∀ x,
      |P.B (f s) (g s) x| + |P.B (g s) (f s) x| + |P.B (g s) (g s) x| ≤ 42 * ‖P.lift x‖)
    (init : v 0 = ε • k) {s : ℝ} (hs : s ∈ Icc 0 t) :
    ‖v s - (ε • P.lift (f s) + ε^2 • P.lift (g s))‖ ≤
      404 * ε * ‖k - (P.lift (f 0) + ε • P.lift (g 0))‖ + 17000 * ε^3 := by
  have ep := hε.1
  have strain : 17 * ε + 43 * ε^2 ≤ 1 / 2 := by
    linarith only [hε.2, pow_le_pow_left₀ ep hε.2 2]
  refine (tests.jet_bound ht ⟨ep, by linarith [hε.2]⟩ (by norm_num : (0 : ℝ) ≤ 42)
    linear ?_ size init rfl hs).trans ?_
  · filter_upwards [grad] with r hr
    intro x
    simp only [map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul]
    linarith only [mul_le_mul_of_nonneg_left (hr x).1 ep,
      mul_le_mul_of_nonneg_left (hr x).2 (sq_nonneg ε),
      mul_le_mul_of_nonneg_right strain (sq_nonneg ‖P.lift x‖)]
  · have : exp 6 * 42 ≤ 17000 := by linarith [exp_six]
    exact add_le_add (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right exp_six ep) (norm_nonneg _))
      (mul_le_mul_of_nonneg_right this (by positivity))

variable {S : Set (ℝ → H)} {C : H → ℂ}

namespace JetSlab

structure Matches (j : JetSlab S C ε t) : Prop where
  linear : j.a^2 = G t
  cubic : 2 * j.a * j.beta = quartic t
  size : j.size ≤ 12
  growth : j.growth ≤ 404
  residual : j.residual ≤ 17000

variable {j : JetSlab S C ε t}

private theorem bounds (m : j.Matches) :
    0 ≤ j.growth ∧ 0 ≤ j.residual ∧ 0 ≤ j.size ∧
    4 / 5 ≤ j.a ∧ j.a ≤ 2 ∧ ‖j.g 0‖ ≤ 12 ∧ |j.beta| ≤ 2000 := by
  obtain ⟨v, hv, _⟩ := j.witness
  obtain ⟨_, _, comp⟩ := j.compare v hv
  obtain ⟨_, _, c, _, eq, size⟩ := comp.testing
  have ht := comp.time
  have range := gain_range ht
  rw [← m.linear] at range
  have lo : 4 / 5 ≤ j.a := by nlinarith [range.1, j.positive]
  have hi : j.a ≤ 2 := by nlinarith [range.2]
  have z := (size 0 (left_mem_Icc.mpr ht.1)).2.1.trans m.size
  have frozen : |j.frozen| ≤ 12^3 := by
    rw [eq, ← Real.norm_eq_abs]
    refine (intervalIntegral.norm_integral_le_of_norm_le_const (C := (12 : ℝ)^3) ?_).trans ?_
    · intro s hs
      rw [uIoc_of_le ht.1] at hs
      obtain ⟨hf, _, _, hc⟩ := size s (Ioc_subset_Icc_self hs)
      rw [Real.norm_eq_abs, show (12 : ℝ)^3 = 12 * 12 * 12 by ring]
      have := hf.trans m.size
      exact (hc _ _).trans (by gcongr; exact m.size)
    · rw [sub_zero, abs_of_nonneg ht.1]
      exact mul_le_of_le_one_right (by positivity) ht.2
  refine ⟨comp.nonneg.1, comp.nonneg.2.1, comp.nonneg.2.2, lo, hi, z, ?_⟩
  have term : j.a / 2 * ‖j.g 0‖^2 ≤ 2 / 2 * 12^2 := by gcongr
  have := j.positive
  unfold beta jetBeta
  exact abs_le.mpr ⟨by linarith [(abs_le.mp frozen).1,
    show 0 ≤ j.a / 2 * ‖j.g 0‖^2 by positivity], by linarith [(abs_le.mp frozen).2]⟩

theorem Matches.energy (m : j.Matches) (hε : ε ∈ Ioc (0 : ℝ) (2 / 10^8)) :
    |sSup (energies S C t) - ε^2 * G t - ε^4 * quartic t| ≤ 10^12 * ε^6 := by
  obtain ⟨cg, cr, cm, lo, hi, z, b⟩ := bounds m
  have ep := hε.1
  have eu := hε.2
  have ap := j.positive
  have gm := m.growth
  have rm := m.residual
  have sm := m.size
  have small : 16 * j.size * j.growth^2 * ε ≤ j.a := calc
    _ ≤ 16 * 12 * 404^2 * (2 / 10^8 : ℝ) := by gcongr
    _ ≤ j.a := by linarith
  have allowance : j.allowance ≤ 2 * 10^11 := calc
    _ ≤ 4 * 12 * (17000:ℝ)^2 + 6 * 12^2 * 17000 + 12^3 +
        36 * 12^4 * 404^2 / (4/5) + 2 * 12^4 / 4 := by
      unfold JetSlab.allowance jetError
      gcongr
    _ ≤ _ := by norm_num
  have nonneg : 0 ≤ j.allowance := by unfold JetSlab.allowance jetError; positivity
  have amp : |j.a + ε^2 * j.beta| ≤ 2 + (2 / 10^8 : ℝ)^2 * 2000 := by
    refine (abs_add_le _ _).trans ?_
    rw [abs_of_pos ap, abs_mul, abs_of_nonneg (sq_nonneg ε)]
    gcongr
  rw [← m.linear, ← m.cubic]
  refine (j.energy ⟨ep, by linarith⟩ small).trans (mul_le_mul_of_nonneg_right ?_ (by positivity))
  unfold energyCost
  rw [← sq_abs j.beta]
  calc
    _ ≤ (2000:ℝ)^2 + 2 * 10^11 * (2 * (2 + (2 / 10^8)^2 * 2000) +
        (2 / 10^8)^4 * (2 * 10^11)) := by gcongr
    _ ≤ _ := by norm_num

end JetSlab

def JetCover (S : Set (ℝ → H)) (C : H → ℂ) (ε : ℝ) : Prop :=
  ∀ t ∈ Icc (0 : ℝ) 1, ∃ j : JetSlab S C ε t, j.Matches

theorem LinearPeak.jet_optimized {T : ℝ} (p : LinearPeak T)
    (hε : ε ∈ Ioc (0 : ℝ) (2 / 10^8)) (cover : JetCover S C ε) :
    |sSup ((fun t => sSup (energies S C t)) '' Icc (0 : ℝ) 1) -
      ε^2 * G T - ε^4 * quartic T| ≤ 26 * 10^11 * ε^6 := by
  have err : ∀ t ∈ Icc (0 : ℝ) 1,
      |sSup (energies S C t) - ε^2 * G t - ε^4 * quartic t| ≤ 10^12 * ε^6 := by
    intro t ht
    obtain ⟨j, m⟩ := cover t ht
    exact m.energy hε
  obtain ⟨lo, hi⟩ := p.sup_bounds_of_upper (fun _ ht => p.quartic_rise ht) err
  have := show 0 ≤ ε^6 by positivity
  exact abs_le.mpr ⟨by linarith, by linarith⟩

end
end Navier.Shear.Nonlinear

/-- info: 'Navier.Shear.Nonlinear.EnergyTests.jet_budget' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Shear.Nonlinear.EnergyTests.jet_budget

/-- info: 'Navier.Shear.Nonlinear.JetSlab.Matches.energy' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Shear.Nonlinear.JetSlab.Matches.energy

/-- info: 'Navier.Shear.Nonlinear.LinearPeak.jet_optimized' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Shear.Nonlinear.LinearPeak.jet_optimized

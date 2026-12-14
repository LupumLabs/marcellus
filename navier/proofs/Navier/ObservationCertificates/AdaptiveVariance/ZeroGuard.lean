import Navier.ObservationCertificates.AdaptiveVariance.Suffix
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Data.Int.Init
import Mathlib.Tactic.NormNum

/-! Exact payoff guards can read information absent from the joint moment rows. -/

namespace Navier.ObservationCertificates.AdaptiveVariance

private def sign (plus : Bool) : ℚ := if plus then 1 else -1

private abbrev SignHistory := Bool × Bool × Bool × Bool × Bool

/-- Four independent paid signs, followed by a fresh observation of weight zero. -/
private def fourSigns : WeightedPaths Bool SignHistory where
  state s := s.2.2.2.2
  payoff s := sign s.1 + sign s.2.1 + sign s.2.2.1 + sign s.2.2.2.1
  weight _ := 1 / 32

/-- The same source and times, with weight two at the first reading only. -/
private def doubleSign : WeightedPaths Bool SignHistory where
  state s := s.2.2.2.2
  payoff s := 2 * sign s.1
  weight _ := 1 / 32

/-- Split each signed path weight evenly, and pay the fresh sign when the old payoff is zero. -/
def WeightedPaths.payFairSignOnZero {J : Type*} (z : WeightedPaths Bool J) :
    WeightedPaths Bool (J × Bool) where
  state s := s.2
  payoff s := z.payoff s.1 + if z.payoff s.1 = 0 then sign s.2 else 0
  weight s := z.weight s.1 / 2

private theorem fairSign_mass {J : Type*} [Fintype J] (z : WeightedPaths Bool J) :
    (∑ a : J × Bool, z.payFairSignOnZero.weight a) = ∑ j, z.weight j := by
  simp only [WeightedPaths.payFairSignOnZero, Fintype.sum_prod_type, Fintype.sum_bool]
  exact Finset.sum_congr rfl fun j _ => by ring

/-- Splitting each path equally between the two fresh signs preserves admission. -/
def PathSublaw.payFairSignOnZero {J : Type*} [Fintype J] (p : PathSublaw Bool J) :
    PathSublaw Bool (J × Bool) where
  paths := p.paths.payFairSignOnZero
  nonneg a := div_nonneg (p.nonneg a.1) (by decide)
  mass_le_one := (fairSign_mass p.paths).trans_le p.mass_le_one

theorem PathSublaw.payFairSignOnZero_mass {J : Type*} [Fintype J] (p : PathSublaw Bool J) :
    p.payFairSignOnZero.mass = p.mass := fairSign_mass p.paths

private theorem equal_cut_moments : fourSigns.moments = doubleSign.moments := by
  ext j <;> cases j <;>
    norm_num [WeightedPaths.moments, WeightedPaths.cellMoment, Fintype.sum_prod_type,
      Fintype.sum_bool, fourSigns, doubleSign, sign]

/-- Two normalized cuts of the same fair-sign source agree in every joint moment row.
A visible zero guard yields unequal terminal variances after one more reading. -/
theorem zeroGuard_counterexample :
    let word : List (RoutedTable Bool Bool) := []
    ∃ x y : PathSublaw Bool SignHistory, ∃ hx : x.mass = 1, ∃ hy : y.mass = 1,
      x.paths.moments = y.paths.moments ∧ x.pathVariance word (by simp [word]) hx = 4 ∧
      x.payFairSignOnZero.pathVariance word (by simp [word]) (x.payFairSignOnZero_mass.trans hx) = 35 / 8 ∧
      y.payFairSignOnZero.pathVariance word (by simp [word]) (y.payFairSignOnZero_mass.trans hy) = 4 := by
  refine ⟨⟨fourSigns, fun _ => (by decide +kernel : (0 : ℚ) ≤ 1 / 32), by decide +kernel⟩,
    ⟨doubleSign, fun _ => (by decide +kernel : (0 : ℚ) ≤ 1 / 32), by decide +kernel⟩,
    by decide +kernel, by decide +kernel, equal_cut_moments, ?_, ?_, ?_⟩ <;> decide +kernel

/-- Compatibility with both unit increments and exact zero recognition forces an
integer guard state to distinguish every reachable sum. -/
theorem zeroGuardClass_injective {C : Type*} (classify : ℤ → C) (up down : C → C)
    (readZero : C → Prop) (stepUp : ∀ n, classify (n + 1) = up (classify n))
    (stepDown : ∀ n, classify (n - 1) = down (classify n))
    (reads : ∀ n, readZero (classify n) ↔ n = 0) : Function.Injective classify := by
  have translate (k : ℤ) : ∀ a b, classify a = classify b → classify (a + k) = classify (b + k) := by
    induction k using Int.induction_on with
    | zero => simp
    | succ k ih =>
      intro a b h
      simpa only [← add_assoc, stepUp] using congrArg up (ih a b h)
    | pred k ih =>
      intro a b h
      simpa only [← add_sub_assoc, stepDown] using congrArg down (ih a b h)
  intro a b hab
  have h := translate (-a) a b hab
  rw [add_neg_cancel] at h
  have hzero := (reads (b + -a)).1 (h ▸ (reads 0).2 rfl)
  exact (sub_eq_zero.mp hzero).symm

theorem no_finite_zeroGuardClass {C : Type*} [Finite C] (classify : ℤ → C) (up down : C → C)
    (readZero : C → Prop) (stepUp : ∀ n, classify (n + 1) = up (classify n))
    (stepDown : ∀ n, classify (n - 1) = down (classify n))
    (reads : ∀ n, readZero (classify n) ↔ n = 0) : False := by
  letI := Finite.of_injective classify (zeroGuardClass_injective classify up down readZero
    stepUp stepDown reads)
  exact not_finite ℤ

end Navier.ObservationCertificates.AdaptiveVariance

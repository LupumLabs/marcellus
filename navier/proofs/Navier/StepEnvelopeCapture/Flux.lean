import Navier.StepEnvelopeCapture.Rescan
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-! Directed cube roots and the constituent rates of the prescribed-flux bound. -/

namespace Navier.StepEnvelopeCapture.Flux

open Aeneas Aeneas.Std Result WP NavierStepEnvelopeCapture
open Navier.StepReciprocalCapture

set_option autoImplicit false
set_option exponentiation.threshold 4096
noncomputable section

def root (x : ℝ) := x ^ (1 / 3 : ℝ)

theorem root_nonneg {x : ℝ} (hx : 0 ≤ x) : 0 ≤ root x := Real.rpow_nonneg hx _

theorem root_power {x : ℝ} (hx : 0 ≤ x) : root x ^ 3 = x := by
  rw [root, ← Real.rpow_mul_natCast hx]
  norm_num

theorem root_zero : root 0 = 0 := Real.zero_rpow (by norm_num)

theorem directed_up (h : Hints) {a : Amount} {x : ℝ} (hx : 0 ≤ x) (ha : Covers a x) :
    cubeRoot h .Up a ⦃ b => Covers b (root x) ⦄ := by
  induction a with
  | zero =>
    rw [le_antisymm (show x ≤ 0 from ha) hx, root_zero, cubeRoot, spec_ok]
    exact le_rfl
  | overflow => simp [cubeRoot, Covers]
  | finite a =>
    obtain ⟨b, run, high⟩ := cube_spec h .Up a
    rw [run, spec_ok]
    exact le_of_pow_le_pow_left₀ (by decide : 3 ≠ 0) b.pos.le
      ((root_power hx).le.trans ((show x ≤ a.value from ha).trans high))

theorem directed_down (h : Hints) (a : Positive) :
    ∃ b : Positive, cubeRoot h .Down (.finite a) = ok (.finite b) ∧ b.value ≤ root a.value := by
  obtain ⟨b, run, low⟩ := cube_spec h .Down a
  refine ⟨b, run, le_of_pow_le_pow_left₀ (by decide : 3 ≠ 0) (root_nonneg a.pos.le) ?_⟩
  rw [root_power a.pos.le]
  exact low

structure Component where
  magnitude : Magnitude
  half : Magnitude

def Component.effective (b : Component) : ℝ := max b.magnitude.value (2 * b.half.value)

theorem Component.nonneg (b : Component) : 0 ≤ b.effective :=
  b.magnitude.nonneg.trans (le_max_left _ _)

def component (h : Hints) (s : Amount) (b : Component) : Result Amount := do
  let two ← decode 4611686018427387904#u64
  envelope.buoyancy_norm (arithmetic h) s b.magnitude.stored b.half.stored two

theorem component_spec (h : Hints) (b : Component) {x : ℝ} {s : Amount}
    (hx : 0 ≤ x) (hs : Covers s (Real.sqrt x)) :
    component h s b ⦃ t => Covers t (Real.sqrt (x + b.effective ^ 2)) ⦄ := by
  obtain ⟨two, load, value⟩ := positive 4611686018427387904#u64 (by decide) (by decide)
  have eq : two.value = 2 := by
    rw [value, seconds, show Navier.SourceProofs.Word.magnitude 4611686018427387904#u64 =
      2 * 2 ^ 1074 by decide]
    norm_num
  have pos : (0:ℝ) ≤ 2 := by norm_num
  obtain ⟨p, twice, half⟩ := spec_imp_exists (mul_spec two pos b.half.nonneg eq.ge b.half.covers)
  obtain ⟨q, choose, bound⟩ := spec_imp_exists
    (max_spec b.magnitude.nonneg (mul_nonneg pos b.half.nonneg) b.magnitude.covers half)
  have le := hypot_spec h (Real.sqrt_nonneg _) b.nonneg hs bound
  rw [Real.sq_sqrt hx] at le
  simp only [component, load, envelope.buoyancy_norm, arithmetic, twice, choose, bind_tc_ok]
  exact le

variable {n : ℕ}

def strength (b : Fin n → Component) : ℝ := Real.sqrt (∑ i, (b i).effective ^ 2)

def norm (h : Hints) (b : Fin n → Component) : Result Amount :=
  (List.finRange n).foldlM (fun s i => component h s (b i)) .zero

theorem norm_spec (h : Hints) (b : Fin n → Component) :
    norm h b ⦃ t => Covers t (strength b) ⦄ := by
  exact axes_sum Real.sqrt Real.sqrt_zero _ (fun i => (b i).effective ^ 2)
    (fun i => sq_nonneg _) (fun i _ _ => component_spec h (b i))


/-- Maximum wall magnitude on one axis and, separately, the largest
finite rounded injection. A missing wall has no charge. -/
structure Charge where
  flux : Magnitude
  applied : Option Magnitude

def Charge.rate (c : Charge) (a : Axis) : ℝ :=
  max (c.flux.value / a.spacing.value) ((c.applied.map Magnitude.value).getD 0)

theorem Charge.nonneg (c : Charge) (a : Axis) : 0 ≤ c.rate a :=
  (div_nonneg c.flux.nonneg a.spacing.pos.le).trans (le_max_left _ _)

def larger (x y : Magnitude) : Magnitude := if x.value ≤ y.value then y else x

theorem larger_value (x y : Magnitude) : (larger x y).value = max x.value y.value := by
  unfold larger
  split
  · exact (max_eq_right ‹_›).symm
  · exact (max_eq_left (le_of_not_ge ‹_›)).symm

def finitePeak : Option Magnitude → Option Magnitude → Option Magnitude
  | none, y => y
  | x, none => x
  | some x, some y => some (larger x y)

def Charge.pair (x y : Charge) : Charge :=
  ⟨larger x.flux y.flux, finitePeak x.applied y.applied⟩

/-- The exact and the finite rounded peaks can come from different walls. -/
theorem pair_rate (a : Axis) (x y : Charge) :
    (x.pair y).rate a = max (x.rate a) (y.rate a) := by
  have applied (u v : Option Magnitude) :
      ((finitePeak u v).map Magnitude.value).getD 0 =
        max ((u.map Magnitude.value).getD 0) ((v.map Magnitude.value).getD 0) := by
    cases u <;> cases v <;>
      simp [finitePeak, larger_value, max_eq_right (Magnitude.nonneg _),
        max_eq_left (Magnitude.nonneg _)]
  have quotient : max x.flux.value y.flux.value / a.spacing.value =
      max (x.flux.value / a.spacing.value) (y.flux.value / a.spacing.value) := by
    rcases le_total x.flux.value y.flux.value with h | h
    · rw [max_eq_right h, max_eq_right (div_le_div_of_nonneg_right h a.spacing.pos.le)]
    · rw [max_eq_left h, max_eq_left (div_le_div_of_nonneg_right h a.spacing.pos.le)]
  simp only [Charge.pair, Charge.rate, applied, larger_value, quotient]
  ac_rfl

theorem injection_spec (h : Hints) (a : Axis) (c : Charge) {s : Amount} {x : ℝ}
    (hx : 0 ≤ x) (hs : Covers s x) :
    envelope.injection (arithmetic h) s c.flux.stored (.finite a.spacing)
      (c.applied.map Magnitude.stored) ⦃ t => Covers t (x + root (c.rate a)) ⦄ := by
  obtain ⟨q, run, quotient⟩ := spec_imp_exists
    (div_spec a.spacing c.flux.nonneg c.flux.covers le_rfl)
  have pos := div_nonneg c.flux.nonneg a.spacing.pos.le
  simp only [envelope.injection, arithmetic, run, bind_tc_ok, Charge.rate]
  induction c.applied with
  | none =>
    obtain ⟨r, cube, le⟩ := spec_imp_exists (directed_up h pos quotient)
    simp only [Option.map_none, Option.getD_none, cube, bind_tc_ok, max_eq_left pos]
    exact add_spec hx (root_nonneg pos) hs le
  | some k =>
    obtain ⟨v, choose, high⟩ := spec_imp_exists (max_spec pos k.nonneg quotient k.covers)
    have nonneg := pos.trans (le_max_left _ k.value)
    obtain ⟨r, cube, le⟩ := spec_imp_exists (directed_up h nonneg high)
    simp only [Option.map_some, Option.getD_some, choose, cube, bind_tc_ok]
    exact add_spec hx (root_nonneg nonneg) hs le

def rate (a : Axis) : Option Charge → ℝ
  | none => 0
  | some c => c.rate a

theorem rate_nonneg (a : Axis) (c : Option Charge) : 0 ≤ rate a c := by
  cases c with
  | none => exact le_rfl
  | some c => exact c.nonneg a

def inject (h : Hints) (a : Axis) (s : Amount) : Option Charge → Result Amount
  | none => ok s
  | some c => envelope.injection (arithmetic h) s c.flux.stored (.finite a.spacing)
      (c.applied.map Magnitude.stored)

def roots (a : Fin n → Axis) (c : Fin n → Option Charge) : ℝ :=
  ∑ i, root (rate (a i) (c i))

theorem roots_nonneg (a : Fin n → Axis) (c : Fin n → Option Charge) : 0 ≤ roots a c :=
  Finset.sum_nonneg fun i _ => root_nonneg (rate_nonneg (a i) (c i))

def collect (h : Hints) (a : Fin n → Axis) (c : Fin n → Option Charge) : Result Amount :=
  (List.finRange n).foldlM (fun s i => inject h (a i) s (c i)) .zero

theorem collect_spec (h : Hints) (a : Fin n → Axis) (c : Fin n → Option Charge) :
    collect h a c ⦃ t => Covers t (roots a c) ⦄ := by
  unfold collect
  refine axes_sum id rfl _ (fun i => root (rate (a i) (c i)))
    (fun i => root_nonneg (rate_nonneg _ _)) ?_
  intro i s x hx hs
  induction c i with
  | none => simp only [inject, spec_ok, rate, root_zero, add_zero]; exact hs
  | some y => exact injection_spec h (a i) y hx hs

/-- A corner may receive one signed injection on every axis. Bounding
the sum of cube roots covers the magnitude of their combined rate. -/
theorem corner (a : Fin n → Axis) (c : Fin n → Option Charge) (q : Fin n → ℝ)
    (bounded : ∀ i, |q i| ≤ rate (a i) (c i)) : |∑ i, q i| ≤ roots a c ^ 3 := by
  let f := fun i => root (rate (a i) (c i))
  have pos (i) : 0 ≤ f i := root_nonneg (rate_nonneg _ _)
  have le (s : Finset (Fin n)) : ∑ i ∈ s, f i ^ 3 ≤ (∑ i ∈ s, f i) ^ 3 := by
    induction s using Finset.induction_on with
    | empty => simp
    | @insert i s fresh ih =>
      rw [Finset.sum_insert fresh, Finset.sum_insert fresh]
      have total : 0 ≤ ∑ i ∈ s, f i := Finset.sum_nonneg fun j _ => pos j
      exact (add_le_add le_rfl ih).trans (by
        nlinarith [mul_nonneg (sq_nonneg (f i)) total,
          mul_nonneg (pos i) (sq_nonneg (∑ j ∈ s, f j))])
  exact (Finset.abs_sum_le_sum_abs _ _).trans
    ((Finset.sum_le_sum fun i _ => (bounded i).trans_eq (root_power (rate_nonneg _ _)).symm).trans
      (le Finset.univ))

end

/-- info: 'Navier.StepEnvelopeCapture.Flux.directed_up' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms directed_up

/-- info: 'Navier.StepEnvelopeCapture.Flux.directed_down' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms directed_down

/-- info: 'Navier.StepEnvelopeCapture.Flux.norm_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms norm_spec

/-- info: 'Navier.StepEnvelopeCapture.Flux.pair_rate' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms pair_rate

/-- info: 'Navier.StepEnvelopeCapture.Flux.collect_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms collect_spec

/-- info: 'Navier.StepEnvelopeCapture.Flux.corner' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms corner

end Navier.StepEnvelopeCapture.Flux

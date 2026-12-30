import Navier.StepEnvelopeCapture.Rescan
import Navier.StaggeredCapture.Buoyancy

/-! Rounded face buoyancy between endpoint samples. Nearest rounding
to finite values extends overflow by saturation for the bound only. -/

namespace Navier.StepEnvelopeCapture.Buoyancy

open Aeneas Aeneas.Std Result WP NavierStaggeredCapture
open Navier.StaggeredCapture (copyReal)

set_option autoImplicit false
noncomputable section

/-- The chosen value is at least as close as any other output.
Ties may go either way if the rule is a function. -/
structure Rounding where
  round : ℝ → ℝ
  zero : round 0 = 0
  nearest : ∀ x y, |x - round x| ≤ |x - round y|

namespace Rounding

variable (r : Rounding)

theorem monotone : Monotone r.round := by
  intro x y le
  rcases le.eq_or_lt with rfl | lt
  · exact le_rfl
  by_contra! backwards
  have a := pow_le_pow_left₀ (abs_nonneg _) (r.nearest x y) 2
  have b := pow_le_pow_left₀ (abs_nonneg _) (r.nearest y x) 2
  rw [sq_abs, sq_abs] at a b
  nlinarith [mul_pos (sub_pos.mpr lt) (sub_pos.mpr backwards)]

def add : core.ops.arith.Add ℝ ℝ ℝ := ⟨fun x y => ok (r.round (x+y))⟩
def sub : core.ops.arith.Sub ℝ ℝ ℝ := ⟨fun x y => ok (r.round (x-y))⟩
def mul : core.ops.arith.Mul ℝ ℝ ℝ := ⟨fun x y => ok (r.round (x*y))⟩

def localSum (neutral x y : ℝ) :=
  r.round (r.round (x-neutral) + r.round (y-neutral))

def face (half neutral x y : ℝ) := r.round (half * r.localSum neutral x y)

theorem extracted (half neutral x y : ℝ) :
    stencil.buoyancy copyReal r.add r.sub r.mul half x y neutral =
      ok (r.face half neutral x y) := rfl

theorem ordered (neutral : ℝ) {x y u v : ℝ} (hx : x ≤ u) (hy : y ≤ v) :
    r.localSum neutral x y ≤ r.localSum neutral u v :=
  r.monotone (add_le_add (r.monotone (sub_le_sub_right hx _)) (r.monotone (sub_le_sub_right hy _)))

private theorem magnitude_between {a x b : ℝ} (left : a ≤ x) (right : x ≤ b) (base : ℝ) :
    |x - base| ≤ max |a - base| |b - base| := by
  rw [abs_le]
  constructor
  · have h := neg_le_abs (a-base) |>.trans (le_max_left _ |b-base|)
    linarith
  · exact (sub_le_sub_right right base).trans ((le_abs_self _).trans (le_max_right _ _))

def excursions (half neutral lo hi base : ℝ) : ℝ :=
  max |r.face half neutral lo lo - base| |r.face half neutral hi hi - base|

/-- Use the same signed reference at both endpoints. This includes
a negated uniform periodic push or a pressure-balanced wall offset. -/
theorem between (half neutral lo hi base x y : ℝ)
    (hx : lo ≤ x ∧ x ≤ hi) (hy : lo ≤ y ∧ y ≤ hi) :
    |r.face half neutral x y - base| ≤ r.excursions half neutral lo hi base := by
  have lower := r.ordered neutral hx.1 hy.1
  have upper := r.ordered neutral hx.2 hy.2
  unfold face excursions
  rcases le_total 0 half with pos|neg
  · exact magnitude_between (r.monotone (mul_le_mul_of_nonneg_left lower pos))
      (r.monotone (mul_le_mul_of_nonneg_left upper pos)) base
  · rw [max_comm]
    exact magnitude_between (r.monotone (mul_le_mul_of_nonpos_left upper neg))
      (r.monotone (mul_le_mul_of_nonpos_left lower neg)) base

theorem face_bound (half neutral lo hi base x y : ℝ)
    (hx : lo ≤ x ∧ x ≤ hi) (hy : lo ≤ y ∧ y ≤ hi) :
    stencil.buoyancy copyReal r.add r.sub r.mul half x y neutral
      ⦃ p => |p - base| ≤ r.excursions half neutral lo hi base ⦄ := by
  rw [r.extracted, spec_ok]
  exact r.between half neutral lo hi base x y hx hy

/-- Either reason to skip the wall correction makes the residual zero. -/
theorem constant (half neutral lo hi z x y : ℝ)
    (hx : lo ≤ x ∧ x ≤ hi) (hy : lo ≤ y ∧ y ≤ hi) (hz : lo ≤ z ∧ z ≤ hi)
    (uniform : half = 0 ∨ lo = hi) :
    r.face half neutral x y - r.face half neutral z z = 0 := by
  rcases uniform with h|h
  · simp [face, h]
  · rw [show x = z by linarith, show y = z by linarith, sub_self]

end Rounding

theorem mathematical (b lo hi x y : ℝ)
    (hx : lo ≤ x ∧ x ≤ hi) (hy : lo ≤ y ∧ y ≤ hi) :
    |b * ((x + y) / 2)| ≤ |b| * max |lo| |hi| := by
  rw [abs_mul]
  apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
  simpa only [sub_zero] using Rounding.magnitude_between
    (show lo ≤ (x+y)/2 by linarith) (show (x+y)/2 ≤ hi by linarith) 0


structure Endpoints where
  low : Magnitude
  high : Magnitude

def Endpoints.stored (p : Endpoints) : Aeneas.Std.Array Amount 2#usize :=
  ⟨[p.low.stored, p.high.stored], by rfl⟩

def Endpoints.peak (p : Endpoints) : ℝ := max p.low.value p.high.value

theorem Endpoints.nonneg (p : Endpoints) : 0 ≤ p.peak := p.low.nonneg.trans (le_max_left _ _)

theorem Endpoints.first (p : Endpoints) :
    Aeneas.Std.Array.index_usize p.stored 0#usize = ok p.low.stored := rfl

theorem Endpoints.second (p : Endpoints) :
    Aeneas.Std.Array.index_usize p.stored 1#usize = ok p.high.stored := rfl

open Navier.StepSignificandCapture.Drag (velocity)

structure Sample where
  word : U64
  live : Navier.SourceProofs.Word.exponent word < 2047

def Sample.value (s : Sample) : ℝ := velocity s.word

def distances (lo hi base : Sample) : Result (Aeneas.Std.Array Amount 2#usize) := do
  let a ← separation lo.word base.word
  let b ← separation hi.word base.word
  ok ⟨[a,b], by rfl⟩

/-- Bridge the signed binary64 words to every pair in the scalar range.
The two diagonal samples and the reference come from the Rust adapter. -/
theorem endpoints (r : Rounding) (half neutral lo hi : ℝ) (a b base : Sample)
    (left : a.value = r.face half neutral lo lo) (right : b.value = r.face half neutral hi hi) :
    distances a b base ⦃ v => ∃ p : Endpoints, p.stored = v ∧
      p.peak = r.excursions half neutral lo hi base.value ∧
      ∀ x y, lo ≤ x ∧ x ≤ hi → lo ≤ y ∧ y ≤ hi →
        |r.face half neutral x y - base.value| ≤ p.peak ⦄ := by
  obtain ⟨s, first, low⟩ := spec_imp_exists (separation_spec _ _ a.live base.live)
  obtain ⟨t, second, high⟩ := spec_imp_exists (separation_spec _ _ b.live base.live)
  let p : Endpoints := ⟨⟨s, |a.value - base.value|, abs_nonneg _, low⟩,
    ⟨t, |b.value - base.value|, abs_nonneg _, high⟩⟩
  have exactPeak : p.peak = r.excursions half neutral lo hi base.value := by
    simp only [p, Endpoints.peak, left, right, Rounding.excursions]
  simp only [distances, first, second, bind_tc_ok, spec_ok]
  refine ⟨p, rfl, exactPeak, ?_⟩
  rw [exactPeak]
  exact r.between half neutral lo hi base.value

end

/-- info: 'Navier.StepEnvelopeCapture.Buoyancy.Rounding.monotone' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Rounding.monotone

/-- info: 'Navier.StepEnvelopeCapture.Buoyancy.Rounding.face_bound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Rounding.face_bound

/-- info: 'Navier.StepEnvelopeCapture.Buoyancy.Rounding.constant' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Rounding.constant

/-- info: 'Navier.StepEnvelopeCapture.Buoyancy.endpoints' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms endpoints

end Navier.StepEnvelopeCapture.Buoyancy

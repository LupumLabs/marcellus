import Navier.StepEnvelopeCapture.Funs
import Navier.StepSignificandCapture.Difference
import Navier.StepSignificandCapture.Sum
import Navier.StepRootsCapture.Hypot
import Navier.StepRootsCapture.Cube

/-! Interpretation of the `Scaled` adapter. The significand is a raw
binary64 word. Only finite positive entries carry an exponent. -/

namespace Navier.StepEnvelopeCapture

open Aeneas Aeneas.Std Result WP NavierStepReciprocalCapture
open Navier.StepReciprocalCapture

set_option autoImplicit false
noncomputable section

structure Positive where
  sig : U64
  exp : I32
  m : ℕ
  norm : Normal sig m

def Positive.value (x : Positive) : ℝ := rate x.m x.exp.val

theorem Positive.pos (x : Positive) : 0 < x.value := by
  have lo : 0 < x.m := lt_of_lt_of_le (by decide) x.norm.low
  exact mul_pos (by exact_mod_cast lo) (zpow_pos (by norm_num) _)

inductive Amount
  | zero
  | finite (x : Positive)
  | overflow

def Covers (x : Amount) (v : ℝ) : Prop :=
  match x with
  | .zero => v ≤ 0
  | .finite a => v ≤ a.value
  | .overflow => True

theorem Covers.weaken {x : Amount} {v w : ℝ} (h : Covers x v) (le : w ≤ v) :
    Covers x w := by
  cases x with
  | overflow => trivial
  | zero | finite => exact le.trans h

abbrev bottom : ℤ := -2147483648
abbrev top : ℤ := 2147483647

def exponent (e : ℤ) (h : bottom ≤ e ∧ e ≤ top) : I32 := IScalar.ofInt e h

theorem exponent_eq (e : ℤ) (h : bottom ≤ e ∧ e ≤ top) : (exponent e h).val = e :=
  IScalar.ofInt_val_eq (IScalar.bound_suffices .I32 e h)

def floorValue : Positive :=
  ⟨4607182418800017408#u64, exponent bottom ⟨le_rfl, by decide⟩, bit, by constructor <;> decide⟩

/-- `Scaled::upper` includes the carry before deciding if the exponent
fits. The sentinel on overflow rejects every positive step. -/
def upper (base : ℤ) (p : U64 × I32) : Result Amount := by
  classical
  exact if h : ∃ m, Normal p.1 m then
    let e := base + p.2.val
    if lo : bottom ≤ e then
      if hi : e ≤ top then
        ok (.finite ⟨p.1, exponent e ⟨lo,hi⟩, h.choose, h.choose_spec⟩)
      else ok .overflow
    else ok (.finite floorValue)
  else fail .panic

theorem stored (p : U64 × I32) (base : ℤ) (m : ℕ) (norm : Normal p.1 m)
    (fits : bottom ≤ base+p.2.val ∧ base+p.2.val ≤ top) :
    ∃ x : Positive, upper base p = ok (.finite x) ∧ x.value = rate m (base+p.2.val) := by
  have h : ∃ m, Normal p.1 m := ⟨m,norm⟩
  have digits := h.choose_spec.encoded
  have eq : h.choose = m := by rw [norm.encoded] at digits; omega
  simp only [upper, dif_pos h, dif_pos fits.1, dif_pos fits.2]
  refine ⟨_, rfl, ?_⟩
  simp only [Positive.value, exponent_eq, eq]

theorem upper_spec (p : U64 × I32) (base : ℤ) (m : ℕ) (norm : Normal p.1 m) :
    upper base p ⦃ x => Covers x (rate m (base+p.2.val)) ⦄ := by
  by_cases lo : bottom ≤ base+p.2.val
  · by_cases hi : base+p.2.val ≤ top
    · obtain ⟨x, run, v⟩ := stored p base m norm ⟨lo,hi⟩
      rw [run, spec_ok, Covers, v]
    · simp only [upper, dif_pos (show ∃ m, Normal p.1 m from ⟨m,norm⟩), dif_pos lo, dif_neg hi,
        spec_ok, Covers]
  simp only [upper, dif_pos (show ∃ m, Normal p.1 m from ⟨m,norm⟩), dif_neg lo, spec_ok, Covers,
    Positive.value, floorValue, exponent_eq]
  have exp : base + p.2.val - 52 ≤ bottom - 52 - 1 := by omega
  calc
    rate m (base+p.2.val) ≤ (↑(2*bit : ℕ) : ℝ) * 2^(bottom-52-1) :=
      mul_le_mul (Nat.cast_le.mpr norm.high.le) (zpow_le_zpow_right₀ (by norm_num) exp)
        (zpow_pos (by norm_num) _).le (by positivity)
    _ = rate bit bottom := by
      rw [rate, Nat.cast_mul, Nat.cast_ofNat, zpow_sub₀ (by norm_num : (2:ℝ) ≠ 0) (bottom-52) 1,
        zpow_one]
      ring

/-- Exponent difference even across the full signed range. -/
def gap (x y : Positive) : U32 :=
  UScalar.ofNatCore (x.exp.val - y.exp.val).toNat (by scalar_tac)

theorem gap_eq (x y : Positive) (h : y.exp.val ≤ x.exp.val) :
    x.exp.val - ((gap x y).val : ℤ) = y.exp.val := by
  rw [gap, UScalar.ofNatCore_val_eq]
  omega

def limit : Amount → Result U64
  | .zero => ok 9218868437227405312#u64
  | .overflow => ok 0#u64
  | .finite x => reciprocal.bits x.sig x.exp

theorem accepts (x : Amount) (r : ℝ) (h : Covers x r) :
    limit x ⦃ bound => ∀ dt : U64, dt.val < infinity → dt.val ≤ bound.val →
      seconds dt * r ≤ 1 ⦄ := by
  cases x with
  | zero =>
    rw [limit, spec_ok]
    exact fun dt _ _ => (mul_nonpos_of_nonneg_of_nonpos (duration_nonneg dt) h).trans zero_le_one
  | overflow =>
    rw [limit, spec_ok]
    intro dt _ le
    have eq : dt = 0#u64 := by scalar_tac
    have zero : seconds 0#u64 = 0 := by
      rw [seconds, show Navier.SourceProofs.Word.magnitude 0#u64 = 0 by decide]
      simp
    rw [eq, zero, zero_mul]
    exact zero_le_one
  | finite a =>
    obtain ⟨l, run, _, fits⟩ := reciprocal_floor a.sig a.exp a.m a.norm
    rw [limit, run, spec_ok]
    exact fun dt live safe =>
      (mul_le_mul_of_nonneg_left (show r ≤ rate a.m a.exp.val from h) (duration_nonneg dt)).trans ((fits dt live).1.mp safe)

theorem ceiling_upper (p : U64 × I32) (base : ℤ) (v : ℝ)
    (h : StepSignificandCapture.Ceiling v p.1 (base+p.2.val)) :
    upper base p ⦃ x => Covers x v ⦄ := by
  obtain ⟨m, norm, _, le⟩ := h
  obtain ⟨a, run, encloses⟩ := spec_imp_exists (upper_spec p base m norm)
  rw [run, spec_ok]
  exact encloses.weaken le
end
/-- info: 'Navier.StepEnvelopeCapture.upper_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms upper_spec

/-- info: 'Navier.StepEnvelopeCapture.accepts' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms accepts

end Navier.StepEnvelopeCapture

import Navier.FreeSurfaceResponse.ExposureCovariance.Joint
import Navier.Semantics.FreeSurfaceExposureCovariance

/-! Enclosure premises, admission facts and stage soundness. The producer premise is
`Encloses`: that the words enclose the moments of the named acquisition is not checked here. -/

namespace Navier.FreeSurfaceResponse.ExposureCovariance

open Navier.Semantics.FreeSurfaceExposureCovariance (Admissible Weights)

set_option autoImplicit false

noncomputable section

/-! ### Enclosure premises -/

/-- `x` lies in the word interval over `2^q`. -/
def InWords (q : ℕ) (interval : ℤ × ℤ) (x : ℝ) : Prop :=
  (interval.1 : ℝ) / 2 ^ q ≤ x ∧ x ≤ interval.2 / 2 ^ q

structure MomentEvidence.Encloses (w : MomentEvidence) (er es ers ess v : ℝ) : Prop where
  retained_mean : InWords w.fractional_bits w.retained_mean er
  omitted_mean : InWords w.fractional_bits w.omitted_mean es
  cross : InWords w.fractional_bits w.cross ers
  omitted_square : InWords w.fractional_bits w.omitted_square ess
  retained_variance : ∀ upper, w.retained_variance_upper = some upper →
    v ≤ upper / 2 ^ w.fractional_bits

structure BallEvidence.Encloses (w : BallEvidence) (v t : ℝ) : Prop where
  retained_variance : v ≤ w.retained_variance_upper / 2 ^ w.fractional_bits
  omitted_variance : t ≤ w.omitted_variance_upper / 2 ^ w.fractional_bits

/-- The evidence encloses the source `(E r, E s, E[r s], E[s^2], v)`. -/
def ExposureEvidence.Encloses : ExposureEvidence → ℝ → ℝ → ℝ → ℝ → ℝ → Prop
  | .Moments w, er, es, ers, ess, v => w.Encloses er es ers ess v
  | .Ball w, _, es, _, ess, v => w.Encloses v (ess - es ^ 2)

/-- `ΔV = 2 m + t` of a moment tuple. -/
def exposureChange (er es ers ess : ℝ) : ℝ := 2 * (ers - er * es) + (ess - es ^ 2)

/-! ### Except plumbing -/

theorem bind_ok {ε α β : Type} {x : Except ε α} {f : α → Except ε β} {b : β}
    (h : (x >>= f) = .ok b) : ∃ a, x = .ok a ∧ f a = .ok b := by
  cases x with
  | error e => exact absurd h (by simp [bind, Except.bind])
  | ok a => exact ⟨a, rfl, h⟩

theorem bind_error {ε α β : Type} {x : Except ε α} {f : α → Except ε β} {e : ε}
    (h : (x >>= f) = .error e) : x = .error e ∨ ∃ a, x = .ok a ∧ f a = .error e := by
  cases x with
  | error e' =>
    left
    simp only [bind, Except.bind, Except.error.injEq] at h
    rw [h]
  | ok a => exact Or.inr ⟨a, rfl, h⟩

theorem admitted_iff (word : ℤ) : admitted word = true ↔ -LIMIT < word ∧ word < LIMIT := by
  rw [admitted, Bool.and_eq_true, decide_eq_true_eq, decide_eq_true_eq]

theorem admit_interval_ok {interval : ℤ × ℤ} {word : ExposureWord}
    (h : admit_interval interval word = .ok ()) :
    -LIMIT < interval.1 ∧ interval.1 < LIMIT ∧ -LIMIT < interval.2 ∧ interval.2 < LIMIT ∧
      interval.1 ≤ interval.2 := by
  unfold admit_interval at h
  split_ifs at h with h1 h2
  have hab : admitted interval.1 = true ∧ admitted interval.2 = true := by simpa using h1
  push Not at h2
  obtain ⟨a, b⟩ := hab
  rw [admitted_iff] at a b
  exact ⟨a.1, a.2, b.1, b.2, h2⟩

theorem admit_upper_ok {upper : ℤ} {word : ExposureWord} {sign : ExposureInconsistency}
    (h : admit_upper upper word sign = .ok ()) : 0 ≤ upper ∧ upper < LIMIT := by
  unfold admit_upper at h
  split_ifs at h with h1 h2
  have h1' : admitted upper = true := by simpa using h1
  rw [admitted_iff] at h1'
  push Not at h2
  exact ⟨h2, h1'.2⟩

theorem admit_upper_inconsistent {upper : ℤ} {word : ExposureWord} {sign c : ExposureInconsistency}
    (h : admit_upper upper word sign = .error (.Inconsistent c)) : upper < 0 := by
  unfold admit_upper at h
  split_ifs at h with h1 h2
  · exact absurd h (by simp)
  · exact h2

theorem admit_bits_error {fractional_bits : ℕ} {e : ExposureRefusal}
    (h : admit_bits fractional_bits = .error e) : e = .Range .FractionalBits := by
  unfold admit_bits at h
  split_ifs at h
  simp only [Except.error.injEq] at h
  exact h.symm

theorem admit_interval_error {interval : ℤ × ℤ} {word : ExposureWord} {e : ExposureRefusal}
    (h : admit_interval interval word = .error e) : e = .Range word ∨ e = .Malformed word := by
  unfold admit_interval at h
  split_ifs at h <;> simp only [Except.error.injEq] at h <;> [exact Or.inl h.symm;
    exact Or.inr h.symm]

/-- What admission of moment evidence guarantees about the words the arithmetic reads. -/
structure MomentAdmitted (w : MomentEvidence) : Prop where
  bits : w.fractional_bits ≤ 62
  retained_mean : -LIMIT < w.retained_mean.1 ∧ w.retained_mean.2 < LIMIT ∧
    w.retained_mean.1 ≤ w.retained_mean.2
  omitted_mean : -LIMIT < w.omitted_mean.1 ∧ w.omitted_mean.2 < LIMIT ∧
    w.omitted_mean.1 ≤ w.omitted_mean.2
  cross : -LIMIT < w.cross.1 ∧ w.cross.2 < LIMIT ∧ w.cross.1 ≤ w.cross.2
  omitted_square : -LIMIT < w.omitted_square.1 ∧ w.omitted_square.2 < LIMIT ∧
    w.omitted_square.1 ≤ w.omitted_square.2
  variance : ∀ upper, w.retained_variance_upper = some upper → 0 ≤ upper ∧ upper < LIMIT

theorem admit_moments_ok {w : MomentEvidence} (h : admit_moments w = .ok ()) : MomentAdmitted w := by
  unfold admit_moments at h
  obtain ⟨_, hb, h⟩ := bind_ok h
  obtain ⟨_, h1, h⟩ := bind_ok h
  obtain ⟨_, h2, h⟩ := bind_ok h
  obtain ⟨_, h3, h⟩ := bind_ok h
  obtain ⟨_, h4, h⟩ := bind_ok h
  have hb' : w.fractional_bits ≤ 62 := by
    unfold admit_bits at hb
    split_ifs at hb with hq
    exact not_lt.mp hq
  have a1 := admit_interval_ok h1
  have a2 := admit_interval_ok h2
  have a3 := admit_interval_ok h3
  have a4 := admit_interval_ok h4
  refine ⟨hb', ⟨a1.1, a1.2.2.2.1, a1.2.2.2.2⟩, ⟨a2.1, a2.2.2.2.1, a2.2.2.2.2⟩,
    ⟨a3.1, a3.2.2.2.1, a3.2.2.2.2⟩, ⟨a4.1, a4.2.2.2.1, a4.2.2.2.2⟩, ?_⟩
  intro upper hu
  rw [hu] at h
  exact admit_upper_ok h

structure BallAdmitted (w : BallEvidence) : Prop where
  bits : w.fractional_bits ≤ 62
  retained : 0 ≤ w.retained_variance_upper ∧ w.retained_variance_upper < LIMIT
  omitted : 0 ≤ w.omitted_variance_upper ∧ w.omitted_variance_upper < LIMIT

theorem admit_ball_ok {w : BallEvidence} (h : admit_ball w = .ok ()) : BallAdmitted w := by
  unfold admit_ball at h
  obtain ⟨_, hb, h⟩ := bind_ok h
  obtain ⟨_, h1, h⟩ := bind_ok h
  have hb' : w.fractional_bits ≤ 62 := by
    unfold admit_bits at hb
    split_ifs at hb with hq
    exact not_lt.mp hq
  exact ⟨hb', admit_upper_ok h1, admit_upper_ok h⟩

/-! ### Scaled enclosures -/

theorem square_fst_nonneg (b : ℤ × ℤ) : 0 ≤ (square b).1 := by
  unfold square
  simp only
  split_ifs
  · exact mul_self_nonneg _
  · exact mul_self_nonneg _
  · exact le_rfl

theorem scale_eq (q : ℕ) : ((1 : ℤ) <<< q) = 2 ^ q := by
  rw [Int.shiftLeft_eq, one_mul]

theorem inWords_scaled {q : ℕ} {interval : ℤ × ℤ} {x : ℝ} (h : InWords q interval x) :
    (interval.1 : ℝ) ≤ x * 2 ^ q ∧ x * 2 ^ q ≤ interval.2 := by
  have hD : (0 : ℝ) < 2 ^ q := by positivity
  exact ⟨(div_le_iff₀ hD).mp h.1, (le_div_iff₀ hD).mp h.2⟩

end

end Navier.FreeSurfaceResponse.ExposureCovariance

/-- info: 'Navier.FreeSurfaceResponse.ExposureCovariance.bind_ok' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.FreeSurfaceResponse.ExposureCovariance.bind_ok

/-- info: 'Navier.FreeSurfaceResponse.ExposureCovariance.bind_error' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.FreeSurfaceResponse.ExposureCovariance.bind_error

/-- info: 'Navier.FreeSurfaceResponse.ExposureCovariance.admitted_iff' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.FreeSurfaceResponse.ExposureCovariance.admitted_iff

/-- info: 'Navier.FreeSurfaceResponse.ExposureCovariance.admit_interval_ok' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.FreeSurfaceResponse.ExposureCovariance.admit_interval_ok

/-- info: 'Navier.FreeSurfaceResponse.ExposureCovariance.admit_upper_ok' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.FreeSurfaceResponse.ExposureCovariance.admit_upper_ok

/-- info: 'Navier.FreeSurfaceResponse.ExposureCovariance.admit_upper_inconsistent' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.FreeSurfaceResponse.ExposureCovariance.admit_upper_inconsistent

/-- info: 'Navier.FreeSurfaceResponse.ExposureCovariance.admit_bits_error' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.FreeSurfaceResponse.ExposureCovariance.admit_bits_error

/-- info: 'Navier.FreeSurfaceResponse.ExposureCovariance.admit_interval_error' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.FreeSurfaceResponse.ExposureCovariance.admit_interval_error

/-- info: 'Navier.FreeSurfaceResponse.ExposureCovariance.admit_moments_ok' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.FreeSurfaceResponse.ExposureCovariance.admit_moments_ok

/-- info: 'Navier.FreeSurfaceResponse.ExposureCovariance.admit_ball_ok' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.FreeSurfaceResponse.ExposureCovariance.admit_ball_ok

/-- info: 'Navier.FreeSurfaceResponse.ExposureCovariance.square_fst_nonneg' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.FreeSurfaceResponse.ExposureCovariance.square_fst_nonneg

/-- info: 'Navier.FreeSurfaceResponse.ExposureCovariance.scale_eq' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.FreeSurfaceResponse.ExposureCovariance.scale_eq

/-- info: 'Navier.FreeSurfaceResponse.ExposureCovariance.inWords_scaled' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.FreeSurfaceResponse.ExposureCovariance.inWords_scaled

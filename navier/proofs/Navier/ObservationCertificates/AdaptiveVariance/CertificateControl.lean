import Navier.ObservationCertificates.AdaptiveVariance.CompactLift

/-! An exact two-word certificate for a free reset and a state-dependent fair
payment. The coefficient identities hold on every compact carrier value.
Their order effect is witnessed by a normalized finite path law. -/

namespace Navier.ObservationCertificates.AdaptiveVariance.CertificateControl

open scoped Sym2

inductive Command
  | reset
  | pay
  deriving DecidableEq

/-- Reset sends both states to false for free. Pay preserves the state and adds
a fresh fair sign exactly when the incoming state is true. -/
def table (command : Command) : RoutedTable Bool Bool where
  probability _ _ := 1 / 2
  route i _ := match command with | .reset => false | .pay => i
  gain i o := match command with
    | .reset => 0
    | .pay => if i then (if o then 1 else -1) else 0

theorem stochastic (command : Command) : (table command).Stochastic where
  nonneg _ _ := (by decide +kernel : (0 : ℚ) ≤ 1 / 2)
  row_sum _ := (by decide +kernel : (∑ _ : Bool, (1 / 2 : ℚ)) = 1)

private theorem first_zero (command : Command) (i : Bool) :
    (∑ j, (table command).firstReward i j) = 0 := by
  cases command <;> cases i <;> decide +kernel

private theorem second_eq (command : Command) (i : Bool) :
    (∑ j, (table command).secondReward i j) = if command = .pay ∧ i = true then 1 else 0 := by
  cases command <;> cases i <;> decide +kernel

private theorem transition_eq (command : Command) (i j : Bool) :
    (table command).transition i j = if j = (match command with | .reset => false | .pay => i) then 1 else 0 := by
  cases command <;> cases i <;> cases j <;> decide +kernel

noncomputable section

private abbrev advance (command : Command) := compactAdvance false (table command)

private def trueMass (s : CompactState false) : ℚ :=
  s.1 s(true, false) + s.1 s(true, true)

private theorem variance_advance (command : Command) (s : CompactState false) :
    compactOutput false (advance command s) =
      compactOutput false s + (match command with | .reset => 0 | .pay => trueMass s) := by
  -- The expanded centered coordinate is multiplied by a zero first-reward row.
  change s.2.2 + (2 : ℚ) * (∑ i : Bool, _ * (∑ j, (table command).firstReward i j)) +
    (∑ ij : Bool × Bool, s.1 s(ij.1, ij.2) * ((∑ j, (table command).secondReward ij.1 j) * 1)) -
    (∑ ij : Bool × Bool, s.1 s(ij.1, ij.2) *
      ((∑ j, (table command).firstReward ij.1 j) * (∑ j, (table command).firstReward ij.2 j))) = _
  simp only [first_zero, second_eq]
  cases command <;> simp [Fintype.sum_prod_type, trueMass, compactOutput, add_comm]

private theorem pair_advance (command : Command) (s : CompactState false) (i j : Bool) :
    (advance command s).1 s(i, j) = ∑ ab : Bool × Bool,
      s.1 s(ab.1, ab.2) * ((table command).transition ab.1 i * (table command).transition ab.2 j) := by
  have hout : s(s(i, j).out.1, s(i, j).out.2) = s(i, j) := Quot.out_eq _
  change (∑ ab : Bool × Bool, s.1 s(ab.1, ab.2) *
    ((table command).transition ab.1 s(i, j).out.1 * (table command).transition ab.2 s(i, j).out.2)) = _
  rcases (Sym2.mk_eq_mk_iff (p := s(i, j).out) (q := (i, j))).mp hout with h | h
  · rw [h]
  · rw [h]
    change (∑ ab : Bool × Bool, s.1 s(ab.1, ab.2) *
      ((table command).transition ab.1 j * (table command).transition ab.2 i)) = _
    apply Fintype.sum_equiv (Equiv.prodComm Bool Bool)
    intro ab
    simp only [Equiv.prodComm_apply, Prod.fst_swap, Prod.snd_swap, mul_comm ((table command).transition ab.1 j)]
    rw [Sym2.eq_swap]

private theorem trueMass_advance (command : Command) (s : CompactState false) :
    trueMass (advance command s) = match command with | .reset => 0 | .pay => trueMass s := by
  cases command <;> simp [trueMass, pair_advance, transition_eq, Fintype.sum_prod_type]

/-- The empty terminal test and the one-payment test. -/
def words (i : Fin 2) : List Command := if i = 0 then [] else [.pay]

private def seed (j : Fin 2) : ℚ := if j = 0 then 1 else 0

private def prepend (c : Command) (i j : Fin 2) : ℚ := match c with
  | .reset => seed j
  | .pay => if i = 0 then (if j = 0 then 0 else 1) else (if j = 0 then -1 else 2)

private theorem trueMass_compactLift (z : MomentRows Bool) (normalized : z.totalMass = 1) :
    trueMass (z.compactLift false) = z.mass true := by
  have pair (i j : Bool) : (z.compactLift false).1 s(i, j) = z.mass i * z.mass j := by
    change z.mass s(i, j).out.1 * z.mass s(i, j).out.2 = _
    have hout : s(s(i, j).out.1, s(i, j).out.2) = s(i, j) := Quot.out_eq _
    rcases (Sym2.mk_eq_mk_iff (p := s(i, j).out) (q := (i, j))).mp hout with h | h
    · rw [h]
    · rw [h]
      exact mul_comm _ _
  have sum : z.mass false + z.mass true = 1 := by
    simpa [MomentRows.totalMass, add_comm] using normalized
  rw [trueMass, pair, pair, ← mul_add, sum, mul_one]

private theorem test_zero (s : CompactState false) :
    wordTest advance (compactOutput false) (words 0) s = compactOutput false s := rfl

private theorem test_one (s : CompactState false) :
    wordTest advance (compactOutput false) (words 1) s = compactOutput false s + trueMass s :=
  variance_advance .pay s

/-- On a unit-mass lift the extra variance from one payment is exactly the
incoming mass assigned to the true state. -/
theorem pay_test_eq_variance_add_mass (z : MomentRows Bool) (normalized : z.totalMass = 1) :
    wordTest (fun c => compactAdvance false (table c)) (compactOutput false) [.pay]
      (z.compactLift false) = z.variancePolynomial + z.mass true := by
  have output : compactOutput false (z.compactLift false) = z.variancePolynomial := rfl
  have h := test_one (z.compactLift false)
  rw [trueMass_compactLift z normalized, output] at h
  exact h

/-- Reset sends both tests to the empty test. Pay sends the empty test to the
one-payment test, and the latter to twice itself minus the empty test. -/
def certificate :
    WordCertificate (fun c => compactAdvance false (table c)) (compactOutput false) 2 where
  words := words
  seed := seed
  prepend := prepend
  seed_eq := by simp [seed, words, wordTest]
  prepend_eq c i := by
    apply LinearMap.ext
    intro s
    change (wordTest advance (compactOutput false) (words i)).comp (advance c) s =
      (∑ j, prepend c i j • wordTest advance (compactOutput false) (words j)) s
    cases c <;> fin_cases i <;>
      simp [Fin.sum_univ_two, prepend, seed, test_zero, test_one, variance_advance,
        trueMass_advance, smul_eq_mul]
    ring

/-- The probability law with unit mass in the true state and no accrued payment. -/
def start : PathSublaw Bool Unit where
  paths := { state _ := true, payoff _ := 0, weight _ := 1 }
  nonneg _ := zero_le_one
  mass_le_one := by decide +kernel

theorem start_normalized : start.mass = 1 := by decide +kernel

/-- A stochastic word is evaluated on the admitted path law. -/
def variance {X : Type*} [Fintype X] (p : PathSublaw Bool X) (normalized : p.mass = 1)
    (w : List Command) : ℚ :=
  p.pathVariance (w.map table) (RoutedTable.mappedWord_stochastic stochastic w) normalized

/-- Paying before the reset yields variance one. Resetting first prevents payment. -/
theorem order_sensitive :
    variance start start_normalized [.reset, .pay] = 0 ∧
    variance start start_normalized [.pay, .reset] = 1 := by decide +kernel

/-- Compact word tests realize the same two ordered outcomes on the lifted start. -/
theorem compact_order_sensitive :
    let initial := start.paths.moments.compactLift false
    wordTest (fun c => compactAdvance false (table c)) (compactOutput false) [.reset, .pay] initial = 0 ∧
    wordTest (fun c => compactAdvance false (table c)) (compactOutput false) [.pay, .reset] initial = 1 := by
  have compute (w : List Command) :
      wordTest advance (compactOutput false) w (start.paths.moments.compactLift false) =
        variance start start_normalized w :=
    (wordTest_compactLift false stochastic w _ (start.moments_totalMass.trans start_normalized)).trans
      (start.replay_variance_eq_pathVariance _ (RoutedTable.mappedWord_stochastic stochastic w) start_normalized).2
  exact ⟨(compute _).trans order_sensitive.1, (compute _).trans order_sensitive.2⟩

/-- These two replayed suffixes characterize agreement of all word variances for
any two admitted normalized starts in this table library. -/
theorem all_variances_iff_empty_and_pay {X Y : Type*} [Fintype X] [Fintype Y]
    (x : PathSublaw Bool X) (y : PathSublaw Bool Y) (hx : x.mass = 1) (hy : y.mass = 1) :
    (∀ w : List Command, variance x hx w = variance y hy w) ↔
    variance x hx [] = variance y hy [] ∧ variance x hx [.pay] = variance y hy [.pay] := by
  rw [show (∀ w : List Command, variance x hx w = variance y hy w) ↔
      ∀ i, variance x hx (certificate.words i) = variance y hy (certificate.words i) from
    variance_agrees_iff_compactCertificate false stochastic certificate x y hx hy]
  exact ⟨fun h => ⟨h 0, h 1⟩, fun h i => by fin_cases i <;> first | exact h.1 | exact h.2⟩

end

end Navier.ObservationCertificates.AdaptiveVariance.CertificateControl

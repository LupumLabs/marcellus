import Navier.ExactSumCapture.Population
import Navier.ExactSumCapture.GroupGrid
import Navier.ProbeCapture.Blend

/-! Exact weighted sums at physical coordinates. Nonnegative values let
the count division read the unsigned active prefix directly. -/

namespace Navier.LineCapture

open Aeneas Aeneas.Std Result WP
open Navier.ExactSumCapture
open Navier.ExactSumCapture.Worker (OnGrid)
open Navier.ExactRoundCapture (Correct nearestEven integer magnitude)
open Navier.ProbeCapture (Finite)

set_option autoImplicit false
set_option exponentiation.threshold 16384
noncomputable section
open scoped Classical

def count (n : U32) : U64 := core.convert.num.FromU64U32.from n

theorem count_val (n : U32) : (count n).val = n.val :=
  core.convert.num.FromU64U32.from_val_eq _

def add (p : Plan) (k : U32) (a : U64) : Plan :=
  if k.val = 0 ∨ realValue a = 0 then p
  else p.product (.triple (nearestEven 1 false) (nearestEven k.val false) a)

private theorem factor (k : U32) :
    Finite (nearestEven k.val false) ∧ realValue (nearestEven k.val false) = k.val := by
  have h : k.val < 2^32 := k.hmax
  exact integer _ (by omega)

private theorem one :
    Finite (nearestEven 1 false) ∧ realValue (nearestEven 1 false) = 1 := by
  simpa only [Navier.ProbeCapture.Finite, Nat.cast_one] using integer 1 (by decide)

private theorem admit {p : Plan} {a : U64} (hp : p.admitted) (ha : Finite a) (k : U32) :
    (add p k a).admitted := by
  unfold add
  split
  · exact hp
  · exact ⟨hp, one.1, (factor k).1, ha⟩

private theorem contribution (p : Plan) (k : U32) (a : U64) :
    (add p k a).real = p.real + k.val * realValue a := by
  unfold add
  split
  next h => rcases h with z | z <;> simp [z]
  next => simp [Plan.real, Contribution.real, one.2, (factor k).2]

def numerator (l r : U32) (a b : U64) := add (add .zero l a) r b

def weighted (l r : U32) (a b : U64) : ℝ := l.val * realValue a + r.val * realValue b

def mean (l r : U32) (a b : U64) (n : U32) : Result U64 := do
  let (w, xs) ← (numerator l r a b).run
  Report.dividedTotal (front xs w) false [count n]

private theorem integral (n : U32) : OnGrid 0 (n.val : ℝ) :=
  ⟨n.val, by simp⟩

/-- A nonzero integer combination of binary64 inputs is at least one
subnormal unit. All low words below that unit are zero. -/
private theorem grid {xs : Storage} {w : Window} {l r : U32} {a b : U64}
    (eq : (stored xs w : ℝ) / 2^4352 = weighted l r a b)
    (value : (magnitude (front xs w) : ℤ) = stored xs w) :
    magnitude (front xs w) = 0 ∨ 2^2202 ≤ magnitude (front xs w) := by
  have lattice : OnGrid 1074 (weighted l r a b) :=
    ((integral l).mul (OnGrid.word a)).add ((integral r).mul (OnGrid.word b))
  have divides := lattice.divides (r := (w, xs)) (k := 35) eq (by decide)
  change base^35 ∣ stored xs w at divides
  rw [← value] at divides
  rcases Nat.eq_zero_or_pos (magnitude (front xs w)) with zero | pos
  · exact .inl zero
  have size := Int.le_of_dvd (by exact_mod_cast pos) divides
  have lower : (2:ℤ)^2202 ≤ base^35 := by decide
  exact .inr (by exact_mod_cast lower.trans size)

/-- Instantiate the count division with the actual inserted words. -/
theorem mean_spec {l r n : U32} {a b : U64} (ha : Finite a) (hb : Finite b)
    (na : 0 ≤ realValue a) (nb : 0 ≤ realValue b) (hn : 0 < n.val) :
    mean l r a b n ⦃ word => Correct (weighted l r a b / n.val) false word ⦄ := by
  let p := numerator l r a b
  have ready : p.admitted := admit (admit (p := .zero) trivial ha l) hb r
  have small : p.smallPartials := by
    unfold p numerator add
    split_ifs <;> simp [Plan.smallPartials]
  have room : p.terms.length < 2^192 := by
    unfold p numerator add
    split_ifs <;> simp [Plan.terms]
  obtain ⟨w, xs, run, good, sum⟩ := p.exact_sum ready (p.capacity ready small room)
  have eq : (stored xs w : ℝ) / 2^4352 = weighted l r a b := by
    rw [sum, p.denotes ready]
    simp [p, numerator, contribution, weighted, Plan.real]
  have pos : 0 ≤ weighted l r a b := by unfold weighted; positivity
  have signZero : w.sign_ext = 0#u64 := by
    have h := sign_of_stored xs w
    rw [eq, decide_eq_false (not_lt.mpr pos)] at h
    simpa [Worker.neg] using h
  have value : (magnitude (front xs w) : ℤ) = stored xs w := by
    have h := front_value good.1
    rw [signed, sign, if_pos signZero, zero_mul, add_zero] at h
    exact h
  have width : (front xs w).val.length ≤ 136 := by rw [front_size good.1]; exact good.1.high
  have live : ∀ d ∈ [count n], 0 < d.val := by simpa [count_val] using hn
  have countEq : Report.population [count n] = n.val := by simp [Report.population, count_val]
  have bound : Report.population [count n] ≤ 2^192 := by
    have : n.val < 2^32 := n.hmax
    rw [countEq]
    omega
  obtain ⟨v, result, exactWord⟩ := spec_imp_exists
    (Report.divided_total _ false _ width live (grid eq value) bound)
  have scale : (magnitude (front xs w) : ℝ) / 2^4352 = weighted l r a b := by
    rw [← eq, ← value, Int.cast_natCast]
  rw [scale, countEq] at exactWord
  unfold p at run
  simp! only [mean, run, bind_tc_ok, result, spec_ok]
  exact exactWord

end
/-- info: 'Navier.LineCapture.mean_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms mean_spec

end Navier.LineCapture

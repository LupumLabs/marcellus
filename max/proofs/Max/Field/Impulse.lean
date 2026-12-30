import Max.Field.Restart
import Max.Field.Stencil

/-! The part of the discrete energy residual due to rounding edge impulses. -/

namespace Max.Field.Impulse

open Aeneas Aeneas.Std Result Max.CompactBinary64 Max.FastTwoSum
open Max.Field.Energy Max.Field.Quantum Max.Field.Quantum.Lattice

set_option autoImplicit false
noncomputable section

/-- One binary64 minimum subnormal in webers. -/
def tick : ℝ := 1 / (2 : ℝ)^1074
def spacing (q : Lattice) : ℝ := q.unit * tick
def webers (x : U64) : ℝ := valueUnits x * tick

/-- One signed edge product, before and after rounding to the flux lattice. -/
structure Edge (q : Lattice) (shift : U64) where
  product : U64
  impulse : U64
  bound : |valueUnits product| ≤ cap * q.unit
  rounded : quantize product shift = ok impulse

variable {q : Lattice} {shift : U64}

theorem Edge.error (h : q.Whole shift center) (e : Edge q shift) :
    |webers e.impulse - webers e.product| ≤ spacing q / 2 := by
  obtain ⟨w, k, run, value, near⟩ := q.rounded h e.bound
  have eq : valueUnits e.impulse = k * q.unit := by
    rw [Result.ok.inj (e.rounded.symm.trans run), value.value]
  have integer := near.error e.bound
  rw [← eq] at integer
  have bound : 2 * |(valueUnits e.product : ℝ) - valueUnits e.impulse| ≤ q.unit := by
    exact_mod_cast integer
  have positive : 0 < tick := by unfold tick; positivity
  unfold webers spacing
  rw [← sub_mul, abs_mul, abs_of_pos positive, abs_sub_comm]
  linarith only [mul_le_mul_of_nonneg_right bound positive.le]

/-- Slots are the upper and lower edge of each of the two oriented differences.
Supply zero products for missing components. -/
abbrev Sweep (q : Lattice) (shift : U64) := Fin 4 → Edge q shift

def change (s : Sweep q shift) (read : Edge q shift → U64) :=
  (webers (read (s 0)) - webers (read (s 1))) -
  (webers (read (s 2)) - webers (read (s 3)))

private theorem Edge.opposed (h : q.Whole shift center) (e : Edge q shift) :
    ∃ b k, q.Opposed e.impulse b k ∧ |k| ≤ cap := by
  obtain ⟨a, b, k, run, _, pair, size⟩ :=
    edge h e.bound (valueUnits_opposite e.product)
  rw [Result.ok.inj (e.rounded.symm.trans run)]
  exact ⟨b, k, pair, size⟩

/-- For four incident edges the binary64 update realizes exactly the
change used in the energy estimate. -/
theorem advance (h : q.Whole shift center) (s : Sweep q shift)
    {w : U64} {i : ℤ} (old : q.Whole w i) (zero : Canonical w) (size : |i| < 2^49) :
    ∃ p r delta out,
      roundedSub (s 0).impulse (s 1).impulse = some p ∧
      roundedSub (s 2).impulse (s 3).impulse = some r ∧
      roundedSub p r = some delta ∧ roundedAdd w delta = some out ∧
      Canonical out ∧ webers out - webers w = change s Edge.impulse := by
  obtain ⟨_, _, a, ha⟩ := (s 0).opposed h
  obtain ⟨_, _, b, hb⟩ := (s 1).opposed h
  obtain ⟨_, _, c, hc⟩ := (s 2).opposed h
  obtain ⟨_, _, d, hd⟩ := (s 3).opposed h
  obtain ⟨p, _, first, _, hp⟩ := span a b ha hb
  obtain ⟨r, _, second, _, hr⟩ := span c d hc hd
  obtain ⟨delta, _, out, diff, _, add, whole, valid, _⟩ := face old zero size hp hr
  refine ⟨p, r, delta, out, first, second, diff, add, valid, ?_⟩
  simp only [change, webers, whole.value, old.value, a.first.value, b.first.value,
    c.first.value, d.first.value, Int.cast_mul, Int.cast_add, Int.cast_sub]
  ring

theorem sweep_error (h : q.Whole shift center) (s : Sweep q shift) :
    |change s Edge.impulse - change s Edge.product| ≤ 2 * spacing q := by
  have bound (k : Fin 4) := abs_le.mp (Edge.error h (s k))
  unfold change
  rw [abs_le]
  constructor <;> linarith only [bound 0, bound 1, bound 2, bound 3]

variable {E F L : Type} [Fintype E] [Fintype F] [Fintype L]

/-- Hold the observed states fixed. Replace only the two rounded circulations
by their evaluated products in the residual identity. -/
def beforeRounding (lines : L → Stencil.Line E F) (dt volume : ℝ)
    (e : E → Step) (f : F → Face) (r : F → ℝ) (a b : F → Sweep q shift) :=
  let s := dt * volume / 4
  let H := fun j => r j * (f j).middle
  (∑ i, ((e i).defect s + (2*s*(e i).curl - 2*s*Stencil.curl lines H i) * (e i).twice)) +
    ∑ j, (change (a j) Edge.product + change (b j) Edge.product +
      Stencil.circulation lines dt (fun i => (e i).twice) j) * (f j).intensity

/-- At most four quanta per face over both Faraday sweeps, weighted by
the staggered magnetic intensity. Excludes rounding of the final reductions. -/
theorem poynting_error (lines : L → Stencil.Line E F) (dt volume : ℝ)
    (e : E → Step) (f : F → Face) (r : F → ℝ) (a b : F → Sweep q shift)
    (fit : ∀ l, (lines l).Matches volume f r) (h : q.Whole shift center)
    (old : ∀ j, (f j).middle - (f j).previous = change (a j) Edge.impulse)
    (new : ∀ j, (f j).next - (f j).middle = change (b j) Edge.impulse) :
    ∃ residual, total (dt * volume / 4) e f = ok residual ∧
      |residual - beforeRounding lines dt volume e f r a b| ≤
      4 * spacing q * ∑ j, |(f j).intensity| := by
  have bound (j : F) :
      |(f j).next - (f j).previous -
        (change (a j) Edge.product + change (b j) Edge.product)| ≤ 4 * spacing q := by
    rw [abs_le]
    have u := abs_le.mp (sweep_error h (a j))
    have v := abs_le.mp (sweep_error h (b j))
    constructor <;> linarith only [u, v, old j, new j]
  refine ⟨_, Stencil.residual_identity lines dt volume e f r fit, ?_⟩
  unfold beforeRounding
  rw [add_sub_add_left_eq_sub, ← Finset.sum_sub_distrib, Finset.mul_sum]
  apply (Finset.abs_sum_le_sum_abs ..).trans
  apply Finset.sum_le_sum
  intro j _
  rw [← sub_mul, add_sub_add_right_eq_sub, abs_mul]
  exact mul_le_mul_of_nonneg_right (bound j) (abs_nonneg _)

/-- With exact edge updates, drive and products, impulse rounding is the
only remaining source of error in the real-valued ledger. -/
theorem poynting_bound (lines : L → Stencil.Line E F) (dt volume : ℝ)
    (e : E → Step) (f : F → Face) (r : F → ℝ) (a b : F → Sweep q shift)
    (fit : ∀ l, (lines l).Matches volume f r) (h : q.Whole shift center)
    (step : ∀ i, (e i).Realized)
    (ampere : ∀ i, (e i).curl = Stencil.curl lines (fun j => r j * (f j).middle) i)
    (old : ∀ j, (f j).middle - (f j).previous = change (a j) Edge.impulse)
    (new : ∀ j, (f j).next - (f j).middle = change (b j) Edge.impulse)
    (first : ∀ j, change (a j) Edge.product = -Stencil.circulation lines dt (fun i => (e i).old) j)
    (last : ∀ j, change (b j) Edge.product = -Stencil.circulation lines dt (fun i => (e i).new) j) :
    ∃ residual, total (dt * volume / 4) e f = ok residual ∧
      |residual| ≤ 4 * spacing q * ∑ j, |(f j).intensity| := by
  obtain ⟨residual, run, bound⟩ := poynting_error lines dt volume e f r a b fit h old new
  have sums (i : E) := (Step.equation (step i)).1
  have matchDrive (j : F) :
      change (a j) Edge.product + change (b j) Edge.product +
        Stencil.circulation lines dt (fun i => (e i).twice) j = 0 := by
    rw [first, last]
    simp only [Stencil.circulation, sums, Stencil.Line.ahead_add, Finset.sum_add_distrib]
    abel
  have exactStep (i : E) := Step.defect_zero (step i) (dt * volume / 4)
  exact ⟨residual, run, by simpa [beforeRounding, exactStep, ampere, matchDrive] using bound⟩

end
end Max.Field.Impulse

/-- info: 'Max.Field.Impulse.Edge.error' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.Field.Impulse.Edge.error

/-- info: 'Max.Field.Impulse.advance' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.Field.Impulse.advance

/-- info: 'Max.Field.Impulse.sweep_error' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.Field.Impulse.sweep_error

/-- info: 'Max.Field.Impulse.poynting_error' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.Field.Impulse.poynting_error

/-- info: 'Max.Field.Impulse.poynting_bound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.Field.Impulse.poynting_bound

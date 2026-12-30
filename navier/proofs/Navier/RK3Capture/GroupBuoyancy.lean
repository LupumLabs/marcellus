import Navier.RK3Capture.GroupSamples

/-! The two local accumulators in add_buoyancy_work_in.
Subtract a walled reference twice before the half and the stage weight. -/

namespace Navier.RK3Capture

open Aeneas Aeneas.Std Result WP NavierRK3Capture rk3
open Navier.ExactSumCapture Navier.StaggeredCapture
open Navier.SourceProofs.Word (exponent)
open Navier.ExactRoundCapture (Correct errorBound)

set_option autoImplicit false
set_option exponentiation.threshold 16384
noncomputable section

open Navier.ExactSumCapture.Worker

namespace Weighted

structure Row where
  lo : Sample
  hi : Sample
  speed : Sample

namespace Row

def base (z : Option Sample) : ℝ := (z.map Sample.value).getD 0

def raw (z : Option Sample) (r : Row) : ℝ :=
  (r.lo.value + r.hi.value - base z - base z) * r.speed.value

def products (r : Row) : List Increment :=
  [Increment.triple one r.lo.bits r.speed.bits one_finite r.lo.finite r.speed.finite,
   Increment.triple one r.hi.bits r.speed.bits one_finite r.hi.finite r.speed.finite]

theorem raw_grid (z : Option Sample) (r : Row) : OnGrid 2148 (raw z r) := by
  have ref : OnGrid 1074 (base z) := by
    cases z with
    | none => exact OnGrid.zero _
    | some s => exact OnGrid.word s.bits
  rw [raw, sub_eq_add_neg, sub_eq_add_neg]
  exact ((((OnGrid.word r.lo.bits).add (OnGrid.word r.hi.bits)).add ref.neg).add ref.neg).mul
    (OnGrid.word r.speed.bits)

theorem raw_size (z : Option Sample) (r : Row) : |raw z r| ≤ 2^2050 := by
  have ref : |base z| ≤ 2^1024 := by
    cases z with
    | none => simp [base]
    | some s => exact s.size
  have pairs : |r.lo.value + r.hi.value - base z - base z| ≤ 2^1026 := by
    rw [show (1026:ℕ) = 1024 + 2 by decide, pow_add]
    apply (abs_sub _ _).trans
    apply (add_le_add ((abs_sub _ _).trans (add_le_add ((abs_add_le _ _).trans
      (add_le_add r.lo.size r.hi.size)) ref)) ref).trans
    exact le_of_eq (by ring)
  rw [raw, abs_mul]
  exact (mul_le_mul pairs r.speed.size (abs_nonneg _) (by positivity)).trans (by rw [← pow_add])

theorem raw_sum (xs : List Row) (z : Option Sample) :
    ((xs.flatMap products).map Increment.value).sum -
      base z * ((xs.map speed).map Sample.value).sum -
      base z * ((xs.map speed).map Sample.value).sum = (xs.map (raw z)).sum := by
  induction xs with
  | nil => simp
  | cons r xs ih =>
    simp only [List.flatMap_cons, List.map_append, List.sum_append, List.map_cons, List.sum_cons]
    rw [← ih]
    simp only [products, List.map_cons, List.sum_cons, List.map_nil, List.sum_nil,
      Increment.triple, one_value, raw, Sample.value]
    ring

end Row

/-- The count includes both scalar products and the optional two corrections. -/
structure Slab where
  rows : List Row
  count : 2 * rows.length + 2 < 2^64

namespace Slab

variable (g : Slab) (z : Option Sample)

theorem length : g.rows.length < 2^64 := by have := g.count; omega

def steps : List Increment :=
  let terms := g.rows.flatMap Row.products
  match z with
  | none => terms
  | some ref =>
    let adjust := correction ref (g.rows.map Row.speed) (by rw [List.length_map]; exact g.length)
    terms ++ [adjust, adjust]

theorem steps_count : (g.steps z).length < 2^64 := by
  have len (xs : List Row) : (xs.flatMap Row.products).length = 2 * xs.length := by
    induction xs with
    | nil => simp
    | cons x xs ih =>
      rw [List.flatMap_cons, List.length_append, ih, List.length_cons,
        show x.products.length = 2 by rfl]
      omega
  have := g.count
  cases z <;> simp only [steps, List.length_append, len, List.length_cons, List.length_nil] <;> omega

def raw : ℝ := (g.rows.map (Row.raw z)).sum

theorem steps_sum : Represents (Execution.serial (g.steps z)) (g.raw z) := by
  have eq : ((g.steps z).map Increment.value).sum = g.raw z := by
    rw [raw, ← Row.raw_sum]
    cases z <;> simp [steps, Row.base, correction_value, sub_eq_add_neg, add_assoc]
  rw [← eq]
  exact (Execution.serial_spec _).represents (g.steps_count z)

theorem raw_grid : OnGrid 2148 (g.raw z) :=
  OnGrid.sum g.rows _ (Row.raw_grid z)

theorem raw_size : |g.raw z| ≤ 2^2114 :=
  sum_size g.rows _ g.length (Row.raw_size z)

variable (b : Sample)

def thermal : ℝ := realValue half * b.value * g.raw z

theorem thermal_size : |g.thermal z b| ≤ 2^3139 := by
  have first : |realValue half * b.value| ≤ 2^1024 := by
    rw [abs_mul, half_value]
    exact (mul_le_of_le_one_left (abs_nonneg _) (by norm_num)).trans b.size
  rw [thermal, abs_mul]
  apply (mul_le_mul first (g.raw_size z) (abs_nonneg _) (by positivity)).trans
  rw [← pow_add]
  exact pow_le_pow_right₀ (by norm_num) (by decide)

theorem thermal_grid : OnGrid 3223 (g.thermal z b) := by
  have h : OnGrid 1 (realValue half) := ⟨1, by rw [half_value]; norm_num⟩
  exact (h.mul (OnGrid.word b.bits)).mul (g.raw_grid z)

def scaled : Increment :=
  .scaled half b.bits half_finite b.finite (g.steps_sum z)
    (Margin.general (g.raw_grid z) (g.raw_size z) (by decide) (by decide))
    ((g.thermal_size z b).trans (pow_le_pow_right₀ (by norm_num) (by decide)))

theorem scaled_sum : Represents (Execution.serial [g.scaled z b]) (g.thermal z b) := by
  have p := (Execution.serial_spec [g.scaled z b]).represents (by rw [List.length_singleton]; decide)
  rw [List.map_singleton, List.sum_singleton] at p
  exact p

def buoyancy (s : Stage) : Increment :=
  .scaled (weight s) one (weight_spec s).1 one_finite (g.scaled_sum z b)
    (weight_margin s (g.thermal_grid z b) (g.thermal_size z b)) (by
      rw [one_value, mul_one, abs_mul]
      apply (mul_le_mul (weight_size s) (g.thermal_size z b) (abs_nonneg _) (by positivity)).trans
      rw [show (4:ℝ) = 2^2 by norm_num, ← pow_add]
      exact pow_le_pow_right₀ (by norm_num) (by decide))

theorem power (s : Stage) :
    (g.buoyancy z b s).value = (g.rows.map fun r =>
      realValue (weight s) * Navier.StaggeredCapture.lift b.value r.lo.value r.hi.value
        (Row.base z) * r.speed.value).sum := by
  change realValue (weight s) * realValue one * g.thermal z b = _
  rw [one_value, mul_one, thermal, half_value, raw]
  generalize g.rows = xs
  induction xs with
  | nil => simp
  | cons r xs ih =>
    rw [List.map_cons, List.sum_cons, List.map_cons, List.sum_cons, ← ih, Row.raw,
      Navier.StaggeredCapture.lift]
    ring

end Slab
end Weighted

/-- info: 'Navier.RK3Capture.Weighted.Slab.steps_sum' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Weighted.Slab.steps_sum

/-- info: 'Navier.RK3Capture.Weighted.Slab.thermal_grid' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Weighted.Slab.thermal_grid

/-- info: 'Navier.RK3Capture.Weighted.Slab.scaled_sum' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Weighted.Slab.scaled_sum

/-- info: 'Navier.RK3Capture.Weighted.Slab.power' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Weighted.Slab.power

end
end Navier.RK3Capture

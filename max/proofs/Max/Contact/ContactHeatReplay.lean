import Max.Contact.ContactHeatRC
import Max.Contact.ContactHeatWords

/-! Interpret the exact integer equations and energy of a registered contact event. -/

namespace Max.ContactHeatReplay

open ContactHeatRC Matrix
open scoped BigOperators

set_option autoImplicit false

structure EventWords (n m : ℕ) where
  graph : Contacts (Fin n) (Fin m)
  capacitances : Fin n → ℕ
  capacitanceDenominator : ℕ
  voltages : Fin n → ℤ
  voltageDenominator : ℕ
  rates : Fin m → ℕ

structure WitnessWords (n : ℕ) where
  coefficients : Fin n → Fin n → ℤ
  denominator : ℕ

variable {n m : ℕ}

noncomputable def EventWords.capacity (w : EventWords n m) (i : Fin n) : ℝ :=
  w.capacitances i / (w.capacitanceDenominator : ℝ)

noncomputable def EventWords.start (w : EventWords n m) (i : Fin n) : ℝ :=
  w.voltages i / (w.voltageDenominator : ℝ)

noncomputable def WitnessWords.matrix (f : WitnessWords n) : Matrix (Fin n) (Fin n) ℝ :=
  fun i j => f.coefficients i j / (f.denominator : ℝ)

def EventWords.incidence (w : EventWords n m) (e : Fin m) (i : Fin n) : ℤ :=
  (if w.graph.tail e = i then 1 else 0) - (if w.graph.head e = i then 1 else 0)

def EventWords.laplacian (w : EventWords n m) (i j : Fin n) : ℤ :=
  ∑ e, w.incidence e i * (w.rates e * w.incidence e j)

def RowEquation (w : EventWords n m) (f : WitnessWords n) (marked : Fin m)
    (i j : Fin n) : Prop :=
  (∑ k, w.laplacian i k * f.coefficients j k) * w.capacitances j +
    (∑ k, w.laplacian j k * f.coefficients i k) * w.capacitances i =
    (w.rates marked : ℤ) * w.capacitanceDenominator * f.denominator *
      w.incidence marked i * w.incidence marked j

private theorem incidence_value (w : EventWords n m) (e : Fin m) (i : Fin n) :
    (w.incidence e i : ℝ) = w.graph.incidence e i := by
  unfold EventWords.incidence Contacts.incidence
  push_cast
  split_ifs <;> norm_num

private theorem laplacian_value (w : EventWords n m) (i j : Fin n) :
    (w.laplacian i j : ℝ) = w.graph.laplacian (fun e => w.rates e) i j := by
  simp [EventWords.laplacian, Contacts.laplacian_entries, incidence_value]

private theorem dot_value (w : EventWords n m) (f : WitnessWords n)
    (scale : f.denominator ≠ 0) (i j : Fin n) :
    (↑(∑ k, w.laplacian i k * f.coefficients j k : ℤ) : ℝ) =
      (f.denominator : ℝ) * ∑ k,
        w.graph.laplacian (fun e => w.rates e) i k * f.matrix j k := by
  have hn : (f.denominator : ℝ) ≠ 0 := by exact_mod_cast scale
  simp only [Int.cast_sum, Int.cast_mul, laplacian_value, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro k _
  unfold WitnessWords.matrix
  field_simp

theorem decoded_row (w : EventWords n m) (f : WitnessWords n)
    (capScale : w.capacitanceDenominator ≠ 0) (witnessScale : f.denominator ≠ 0)
    (marked : Fin m) (i j : Fin n) (checked : RowEquation w f marked i j) :
    (w.graph.laplacian (fun e => w.rates e) i ⬝ᵥ f.matrix j) * w.capacity j +
      (w.graph.laplacian (fun e => w.rates e) j ⬝ᵥ f.matrix i) * w.capacity i =
      (w.rates marked : ℝ) * w.graph.incidence marked i * w.graph.incidence marked j := by
  have hc : (w.capacitanceDenominator : ℝ) ≠ 0 := by exact_mod_cast capScale
  have hw : (f.denominator : ℝ) ≠ 0 := by exact_mod_cast witnessScale
  have h := congrArg (fun value : ℤ => (value : ℝ)) checked
  push_cast only [Int.cast_add, Int.cast_mul, Int.cast_natCast] at h
  rw [dot_value w f witnessScale i j, dot_value w f witnessScale j i,
    incidence_value, incidence_value] at h
  unfold EventWords.capacity dotProduct
  field_simp
  apply mul_left_cancel₀ hw
  linear_combination h

theorem decoded_form (w : EventWords n m) (f : WitnessWords n)
    (capScale : w.capacitanceDenominator ≠ 0) (witnessScale : f.denominator ≠ 0)
    (marked : Fin m) (symmetric : ∀ i j, f.coefficients i j = f.coefficients j i)
    (checked : ∀ i j, j ≤ i → RowEquation w f marked i j) :
    ExactForm (w.graph.laplacian (fun e => w.rates e)) w.capacity f.matrix
      (w.rates marked) (w.graph.incidence marked) := by
  have hs : f.matrixᵀ = f.matrix := by
    ext i j
    simp only [transpose_apply, WitnessWords.matrix, symmetric j i]
  exact exactForm_of_lower_rows (w.graph.laplacian_transpose _) hs
    (fun i j lower => decoded_row w f capScale witnessScale marked i j (checked i j lower))

open Aeneas.Std
open CurlBudgetScans (entry32 entry64)

/-- The three row views supplied by the wrapper to the captured equation. -/
structure CapturedRow (w : EventWords n m) (f : WitnessWords n) (i : Fin n) where
  laplacian : Slice I32
  witness : Slice I64
  capacity : U16
  laplacianWidth : laplacian.length = n
  witnessWidth : witness.length = n
  laplacianValue : ∀ k : Fin n, entry32 laplacian k.val = w.laplacian i k
  witnessValue : ∀ k : Fin n, entry64 witness k.val = f.coefficients i k
  capacityValue : capacity.val = w.capacitances i

private theorem captured_dot {w : EventWords n m} {f : WitnessWords n} {i j : Fin n}
    (left : CapturedRow w f i) (right : CapturedRow w f j) :
    ContactHeatWords.rowDot left.laplacian right.witness =
      ∑ k, w.laplacian i k * f.coefficients j k := by
  rw [ContactHeatWords.rowDot, right.witnessWidth, ← Fin.sum_univ_eq_sum_range]
  simp only [left.laplacianValue, right.witnessValue]

theorem checked_captured_row {w : EventWords n m} {f : WitnessWords n} {i j : Fin n}
    (width : n ≤ 16) (marked : Fin m)
    (left : CapturedRow w f i) (right : CapturedRow w f j) (rhs : I128)
    (rhsValue : rhs.val = (w.rates marked : ℤ) * w.capacitanceDenominator * f.denominator *
      w.incidence marked i * w.incidence marked j)
    (checked : MaxContactHeatSource.contact_heat.kernel.equation_matches left.laplacian
      right.laplacian left.witness right.witness left.capacity right.capacity rhs = .ok true) :
    RowEquation w f marked i j := by
  have value := (ContactHeatWords.equation_matches_true_iff left.laplacian right.laplacian
    left.witness right.witness left.capacity right.capacity rhs
    (left.laplacianWidth.trans right.witnessWidth.symm)
    (right.laplacianWidth.trans left.witnessWidth.symm)
    (by simpa only [left.witnessWidth] using width)
    (by simpa only [right.witnessWidth] using width)).mp checked
  simpa only [ContactHeatWords.equationValue, captured_dot left right, captured_dot right left,
    left.capacityValue, right.capacityValue, rhsValue, RowEquation] using value

/-- Successful checks of the registered lower triangle against one witness. -/
structure CapturedEquations (w : EventWords n m) (f : WitnessWords n) (marked : Fin m) where
  rows : ∀ i, CapturedRow w f i
  rhs : Fin n → Fin n → I128
  rhsValue : ∀ i j, (rhs i j).val =
    (w.rates marked : ℤ) * w.capacitanceDenominator * f.denominator *
      w.incidence marked i * w.incidence marked j
  checked : ∀ i j, j ≤ i →
    MaxContactHeatSource.contact_heat.kernel.equation_matches (rows i).laplacian
      (rows j).laplacian (rows i).witness (rows j).witness (rows i).capacity
      (rows j).capacity (rhs i j) = .ok true

theorem CapturedEquations.exactForm {w : EventWords n m} {f : WitnessWords n} {marked : Fin m}
    (certificate : CapturedEquations w f marked) (width : n ≤ 16)
    (capScale : w.capacitanceDenominator ≠ 0) (witnessScale : f.denominator ≠ 0)
    (symmetric : ∀ i j, f.coefficients i j = f.coefficients j i) :
    ExactForm (w.graph.laplacian (fun e => w.rates e)) w.capacity f.matrix
      (w.rates marked) (w.graph.incidence marked) :=
  decoded_form w f capScale witnessScale marked symmetric (fun i j lower =>
    checked_captured_row width marked (certificate.rows i) (certificate.rows j)
      (certificate.rhs i j) (certificate.rhsValue i j) (certificate.checked i j lower))

def EventWords.totalCapacity (w : EventWords n m) : ℤ :=
  ∑ i, w.capacitances i

def EventWords.totalCharge (w : EventWords n m) : ℤ :=
  ∑ i, w.capacitances i * w.voltages i

def EventWords.centeredCharge (w : EventWords n m) (i : Fin n) : ℤ :=
  w.capacitances i * (w.totalCapacity * w.voltages i - w.totalCharge)

def EventWords.chargeDenominator (w : EventWords n m) : ℤ :=
  w.totalCapacity * w.capacitanceDenominator * w.voltageDenominator

private theorem capacity_sum (w : EventWords n m) :
    ∑ i, w.capacity i = (w.totalCapacity : ℝ) / w.capacitanceDenominator := by
  simp [EventWords.capacity, EventWords.totalCapacity, Finset.sum_div]

private theorem charge_sum (w : EventWords n m) :
    ∑ i, w.capacity i * w.start i = (w.totalCharge : ℝ) /
      ((w.capacitanceDenominator : ℝ) * w.voltageDenominator) := by
  simp [EventWords.capacity, EventWords.start, EventWords.totalCharge,
    div_mul_div_comm, Finset.sum_div]

theorem reset_voltage (w : EventWords n m) (capScale : w.capacitanceDenominator ≠ 0)
    (voltScale : w.voltageDenominator ≠ 0) (total : w.totalCapacity ≠ 0) :
    mean w.capacity w.start =
      (w.totalCharge : ℝ) / ((w.totalCapacity : ℝ) * w.voltageDenominator) := by
  have hc : (w.capacitanceDenominator : ℝ) ≠ 0 := by exact_mod_cast capScale
  have hv : (w.voltageDenominator : ℝ) ≠ 0 := by exact_mod_cast voltScale
  have ht : (w.totalCapacity : ℝ) ≠ 0 := by exact_mod_cast total
  rw [mean, capacity_sum, charge_sum]
  field_simp

theorem centered_charge (w : EventWords n m) (capScale : w.capacitanceDenominator ≠ 0)
    (voltScale : w.voltageDenominator ≠ 0) (total : w.totalCapacity ≠ 0) (i : Fin n) :
    w.capacity i * centered w.capacity w.start i =
      (w.centeredCharge i : ℝ) / w.chargeDenominator := by
  have hc : (w.capacitanceDenominator : ℝ) ≠ 0 := by exact_mod_cast capScale
  have hv : (w.voltageDenominator : ℝ) ≠ 0 := by exact_mod_cast voltScale
  have ht : (w.totalCapacity : ℝ) ≠ 0 := by exact_mod_cast total
  simp only [centered, reset_voltage w capScale voltScale total, EventWords.capacity,
    EventWords.start, EventWords.centeredCharge, EventWords.chargeDenominator, Int.cast_mul,
    Int.cast_sub, Int.cast_natCast]
  field_simp

def heatNumerator (w : EventWords n m) (f : WitnessWords n) : ℤ :=
  ∑ i, ∑ j, w.centeredCharge i * w.centeredCharge j * f.coefficients i j

def heatDenominator (w : EventWords n m) (f : WitnessWords n) : ℤ :=
  w.chargeDenominator ^ 2 * f.denominator

theorem named_heat_value (w : EventWords n m) (f : WitnessWords n)
    (capScale : w.capacitanceDenominator ≠ 0) (voltScale : w.voltageDenominator ≠ 0)
    (total : w.totalCapacity ≠ 0) :
    potential w.capacity f.matrix (centered w.capacity w.start) =
      (heatNumerator w f : ℝ) / heatDenominator w f := by
  let q := diagonal w.capacity *ᵥ centered w.capacity w.start
  have hq : q = fun i => (w.centeredCharge i : ℝ) / w.chargeDenominator := by
    funext i
    have h := centered_charge w capScale voltScale total i
    simpa [q, Matrix.mulVec, dotProduct, diagonal_apply, ite_mul] using h
  change q ⬝ᵥ (f.matrix *ᵥ q) = _
  rw [hq]
  simp only [Matrix.mulVec, dotProduct, WitnessWords.matrix, heatNumerator,
    heatDenominator, Int.cast_mul, Int.cast_pow, Int.cast_sum, Int.cast_natCast,
    Finset.mul_sum, Finset.sum_div]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  ring

/-- The captured factored readout denotes the unbounded exact heat rational. -/
theorem captured_heat_fraction (w : EventWords n m) (f : WitnessWords n)
    {numerator charge outNumerator outDenominator : U128} {coefficient : U64}
    (chargePos : 0 < charge.val) (coefficientPos : 0 < coefficient.val)
    (numeratorValue : (numerator.val : ℤ) = heatNumerator w f)
    (chargeValue : (charge.val : ℤ) = w.chargeDenominator)
    (coefficientValue : coefficient.val = f.denominator)
    (run : MaxContactHeatSource.contact_heat.kernel.heat_fraction numerator charge coefficient =
      .ok (some (outNumerator, outDenominator))) :
    (outNumerator.val : ℝ) / outDenominator.val =
      (heatNumerator w f : ℝ) / heatDenominator w f := by
  obtain ⟨denominatorPos, fraction, _⟩ :=
    ContactHeatWords.heat_fraction_value chargePos coefficientPos run
  have chargeReal : (charge.val : ℝ) = (w.chargeDenominator : ℝ) := by
    exact_mod_cast chargeValue
  have numeratorReal : (numerator.val : ℝ) = (heatNumerator w f : ℝ) := by
    exact_mod_cast numeratorValue
  have denominatorReal : (ContactHeatWords.denominatorValue charge.val coefficient.val : ℝ) =
      (heatDenominator w f : ℝ) := by
    simp [ContactHeatWords.denominatorValue, heatDenominator, chargeReal, coefficientValue, pow_two]
  have hOut : (outDenominator.val : ℝ) ≠ 0 := by exact_mod_cast denominatorPos.ne'
  have hCharge : (charge.val : ℝ) ≠ 0 := by exact_mod_cast chargePos.ne'
  have hCoefficient : (coefficient.val : ℝ) ≠ 0 := by exact_mod_cast coefficientPos.ne'
  have hDenominator : (heatDenominator w f : ℝ) ≠ 0 := by
    rw [← denominatorReal]
    simp [ContactHeatWords.denominatorValue, hCharge, hCoefficient]
  apply (div_eq_div_iff hOut hDenominator).2
  have h := congrArg (fun value : ℕ => (value : ℝ)) fraction
  simpa only [Nat.cast_mul, numeratorReal, denominatorReal] using h

def EventWords.storedEnergy (w : EventWords n m) : ℤ :=
  ∑ i, w.capacitances i * w.voltages i ^ 2

def totalHeatNumerator (w : EventWords n m) : ℤ :=
  w.totalCapacity * w.storedEnergy - w.totalCharge ^ 2

def totalHeatDenominator (w : EventWords n m) : ℤ :=
  2 * w.totalCapacity * w.capacitanceDenominator * (w.voltageDenominator : ℤ)^2

theorem total_heat_value (w : EventWords n m) (capScale : w.capacitanceDenominator ≠ 0)
    (voltScale : w.voltageDenominator ≠ 0) (total : w.totalCapacity ≠ 0) :
    (∑ i, w.capacity i * (centered w.capacity w.start i)^2) / 2 =
      (totalHeatNumerator w : ℝ) / totalHeatDenominator w := by
  have hc : (w.capacitanceDenominator : ℝ) ≠ 0 := by exact_mod_cast capScale
  have hv : (w.voltageDenominator : ℝ) ≠ 0 := by exact_mod_cast voltScale
  have ht : (w.totalCapacity : ℝ) ≠ 0 := by exact_mod_cast total
  have squareSum : ∑ i, w.capacity i * (w.start i)^2 = (w.storedEnergy : ℝ) /
      ((w.capacitanceDenominator : ℝ) * (w.voltageDenominator : ℝ)^2) := by
    simp [EventWords.capacity, EventWords.start, EventWords.storedEnergy, div_pow,
      div_mul_div_comm, Finset.sum_div]
  let avg := mean w.capacity w.start
  have expansion : (∑ i, w.capacity i * (centered w.capacity w.start i)^2) =
      (∑ i, w.capacity i * (w.start i)^2) -
        2 * avg * (∑ i, w.capacity i * w.start i) + avg^2 * (∑ i, w.capacity i) := by
    calc
      _ = ∑ i, (w.capacity i * (w.start i)^2 - 2 * avg * (w.capacity i * w.start i) +
          avg^2 * w.capacity i) := by
        apply Finset.sum_congr rfl
        intro i _
        unfold centered avg
        ring
      _ = _ := by simp [Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.mul_sum]
  unfold avg at expansion
  rw [expansion, squareSum, reset_voltage w capScale voltScale total, charge_sum, capacity_sum]
  simp only [totalHeatNumerator, totalHeatDenominator, Int.cast_sub, Int.cast_mul,
    Int.cast_pow, Int.cast_ofNat, Int.cast_natCast]
  field_simp
  ring

open Filter
open scoped Topology

/-- Successful captured equations give the integrated heat for the registered fast law. -/
theorem captured_marked_heat [Nonempty (Fin n)] (w : EventWords n m) (f : WitnessWords n)
    (width : n ≤ 16) (connected : w.graph.Connected)
    (hc : ∀ i, 0 < w.capacity i) (hr : ∀ e, 0 < w.rates e)
    (rateScale : ℝ) (positiveRateScale : 0 < rateScale)
    (capScale : w.capacitanceDenominator ≠ 0) (voltScale : w.voltageDenominator ≠ 0)
    (witnessScale : f.denominator ≠ 0) (total : w.totalCapacity ≠ 0) (marked : Fin m)
    (symmetric : ∀ i j, f.coefficients i j = f.coefficients j i)
    (rows : ∀ i, CapturedRow w f i) (rhs : Fin n → Fin n → I128)
    (rhsValue : ∀ i j, (rhs i j).val =
      (w.rates marked : ℤ) * w.capacitanceDenominator * f.denominator *
        w.incidence marked i * w.incidence marked j)
    (checked : ∀ i j, j ≤ i →
      MaxContactHeatSource.contact_heat.kernel.equation_matches (rows i).laplacian
        (rows j).laplacian (rows i).witness (rows j).witness (rows i).capacity
        (rows j).capacity (rhs i j) = .ok true)
    {v : ℝ → Fin n → ℝ} (start : v 0 = w.start)
    (ode : Follows w.capacity (w.graph.laplacian (fun e => rateScale * w.rates e)) v) :
    Tendsto (fun t : ℝ => ∫ s in 0..t,
      rateScale * w.rates marked * (v s (w.graph.tail marked) - v s (w.graph.head marked))^2)
      atTop (𝓝 ((heatNumerator w f : ℝ) / heatDenominator w f)) := by
  have certificate : CapturedEquations w f marked := ⟨rows, rhs, rhsValue, checked⟩
  have form := certificate.exactForm width capScale witnessScale symmetric
  have positiveRates (e : Fin m) : 0 < rateScale * (w.rates e : ℝ) :=
    mul_pos positiveRateScale (by exact_mod_cast hr e)
  have result := w.graph.marked_heat_limit connected hc positiveRates
    marked (w.graph.exactForm_scale form rateScale) ode
  rw [start, named_heat_value w f capScale voltScale total] at result
  exact result

/-- The registered initial words determine the final voltage and total heat. -/
theorem registered_reset_and_total_heat [Nonempty (Fin n)] (w : EventWords n m)
    (connected : w.graph.Connected) (hc : ∀ i, 0 < w.capacity i)
    (capScale : w.capacitanceDenominator ≠ 0) (voltScale : w.voltageDenominator ≠ 0)
    (total : w.totalCapacity ≠ 0) {r : Fin m → ℝ} (hr : ∀ e, 0 < r e)
    {v : ℝ → Fin n → ℝ} (start : v 0 = w.start)
    (ode : Follows w.capacity (w.graph.laplacian r) v) :
    (∀ i, Tendsto (fun t => v t i) atTop
      (𝓝 ((w.totalCharge : ℝ) / ((w.totalCapacity : ℝ) * w.voltageDenominator)))) ∧
    Tendsto (fun t : ℝ => ∫ s in 0..t, w.graph.loss r (v s)) atTop
      (𝓝 ((totalHeatNumerator w : ℝ) / totalHeatDenominator w)) := by
  constructor
  · intro i
    have h := w.graph.reset_limit connected hc hr ode i
    rw [start, reset_voltage w capScale voltScale total] at h
    exact h
  · have h := w.graph.total_heat_limit connected hc hr ode
    rw [start, total_heat_value w capScale voltScale total] at h
    exact h

/--
info: 'Max.ContactHeatReplay.captured_marked_heat' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms captured_marked_heat

/--
info: 'Max.ContactHeatReplay.captured_heat_fraction' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms captured_heat_fraction

/--
info: 'Max.ContactHeatReplay.registered_reset_and_total_heat' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms registered_reset_and_total_heat

end Max.ContactHeatReplay

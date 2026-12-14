import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Order.Ring.Int
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! Exact targets of the Hall-CT energy diagnostic and its modular replay. -/

namespace Mhd.Hall.ExactBalanceSolverModel

abbrev Axis := Fin 3

/-- Fields from the energy gate for one trial. `external` holds the four signed terms in
`forward_curl_f64_terms`, or zeros for an unforced calculation. `backward` is `model.minus`. -/
structure Inputs (α : Type*) (n : ℕ) where
  spacing : Axis → α
  before : Fin n → Axis → α
  after : Fin n → Axis → α
  external : Fin n → Axis → Fin 4 → α
  timestep : α
  resistivity : α
  backward : Fin n → Axis → Fin n

def Inputs.map {α β : Type*} {n : ℕ} (x : Inputs α n) (f : α → β) : Inputs β n where
  spacing a := f (x.spacing a)
  before q a := f (x.before q a)
  after q a := f (x.after q a)
  external q a i := f (x.external q a i)
  timestep := f x.timestep
  resistivity := f x.resistivity
  backward := x.backward

def jAxis (a : Axis) : Axis := a + 1

def kAxis (a : Axis) : Axis := a + 2

def volume {α : Type*} [Mul α] (h : Axis → α) : α := h 0 * h 1 * h 2

theorem volume_cyclic {α : Type*} [CommSemigroup α] (h : Axis → α) (a : Axis) :
    volume h = h a * h (jAxis a) * h (kAxis a) := by
  fin_cases a
  · rfl
  · change h 0 * h 1 * h 2 = h 1 * h 2 * h 0
    ac_rfl
  · change h 0 * h 1 * h 2 = h 2 * h 0 * h 1
    ac_rfl

def midpointSum {α : Type*} [Add α] {n : ℕ} (x : Inputs α n) (q : Fin n) (a : Axis) : α :=
  x.after q a + x.before q a

def externalCurl {α : Type*} [AddCommMonoid α] {n : ℕ}
    (x : Inputs α n) (q : Fin n) (a : Axis) : α :=
  ∑ i, x.external q a i

theorem externalCurl_four {α : Type*} [AddCommMonoid α] {n : ℕ}
    (x : Inputs α n) (q : Fin n) (a : Axis) :
    externalCurl x q a = x.external q a 0 + x.external q a 1 + x.external q a 2 + x.external q a 3 := by
  simp [externalCurl, Fin.sum_univ_four, add_assoc]

def workTerm {α : Type*} [CommRing α] {n : ℕ}
    (x : Inputs α n) (Q : α) (q : Fin n) (a : Axis) : α :=
  2 * volume x.spacing ^ 2 * x.spacing a ^ 2 * midpointSum x q a *
    (Q * (x.after q a - x.before q a) + x.timestep * externalCurl x q a)

def ohmicTerm {α : Type*} [CommRing α] {n : ℕ}
    (x : Inputs α n) (Q : α) (q : Fin n) (a : Axis) : α :=
  let j := jAxis a
  let k := kAxis a
  Q * x.timestep * x.resistivity * x.spacing a ^ 2 *
    (x.spacing k ^ 2 * (midpointSum x q k - midpointSum x (x.backward q j) k) -
      x.spacing j ^ 2 * (midpointSum x q j - midpointSum x (x.backward q k) j)) ^ 2

def axisResidue {α : Type*} [CommRing α] {n : ℕ}
    (x : Inputs α n) (Q : α) (q : Fin n) (a : Axis) : α :=
  workTerm x Q q a + ohmicTerm x Q q a

def residue {α : Type*} [CommRing α] {n : ℕ} (x : Inputs α n) (Q : α) : α :=
  ∑ q, ∑ a, axisResidue x Q q a

theorem axisResidue_map {α β : Type*} [CommRing α] [CommRing β] {n : ℕ}
    (f : α →+* β) (x : Inputs α n) (Q : α) (q : Fin n) (a : Axis) :
    axisResidue (x.map f) (f Q) q a = f (axisResidue x Q q a) := by
  simp [axisResidue, workTerm, ohmicTerm, midpointSum, volume, externalCurl, map_sum,
    map_ofNat, Inputs.map]

theorem residue_map {α β : Type*} [CommRing α] [CommRing β] {n : ℕ}
    (f : α →+* β) (x : Inputs α n) (Q : α) :
    residue (x.map f) (f Q) = f (residue x Q) := by
  simp only [residue, map_sum, axisResidue_map]

def workNumeratorTerm {α : Type*} [Field α] {n : ℕ}
    (x : Inputs α n) (q : Fin n) (a : Axis) : α :=
  x.spacing a ^ 2 * midpointSum x q a *
    (x.after q a - x.before q a + x.timestep * externalCurl x q a) / 2

/-- The Hodge bilinear scan can accumulate each signed external term separately. -/
theorem workNumeratorTerm_expanded {α : Type*} [Field α] {n : ℕ}
    (x : Inputs α n) (q : Fin n) (a : Axis) :
    workNumeratorTerm x q a =
      (x.spacing a ^ 2 / 2) * midpointSum x q a * (x.after q a - x.before q a) +
      ∑ i, (x.spacing a ^ 2 / 2) * midpointSum x q a * (x.timestep * x.external q a i) := by
  simp only [workNumeratorTerm, externalCurl, div_eq_mul_inv, ← Finset.mul_sum]
  ring

def backwardDelta {α : Type*} [Field α] {n : ℕ}
    (x : Inputs α n) (q : Fin n) (direction component : Axis) : α :=
  midpointSum x q component / 2 - midpointSum x (x.backward q direction) component / 2

def curlSquare {α : Type*} [Field α] (hj hk dj dk : α) : α :=
  (hk / hj * dj - hj / hk * dk) ^ 2

/-- The common squared spacing denominator in the general Ohmic branch. -/
theorem curlSquare_common {α : Type*} [Field α] {hj hk : α} (hj0 : hj ≠ 0) (hk0 : hk ≠ 0)
    (dj dk : α) :
    curlSquare hj hk dj dk = (hk ^ 2 * dj - hj ^ 2 * dk) ^ 2 / (hj * hk) ^ 2 := by
  unfold curlSquare
  field_simp

theorem curlSquare_equal {α : Type*} [Field α] {h : α} (hh : h ≠ 0) (dj dk : α) :
    curlSquare h h dj dk = (dj - dk) ^ 2 := by
  simp [curlSquare, hh]

theorem curlSquare_left {α : Type*} [Field α] (hj hk dj : α) :
    curlSquare hj hk dj 0 = dj ^ 2 * hk ^ 2 / hj ^ 2 := by
  simp only [curlSquare, mul_zero, sub_zero, mul_pow, div_pow]
  ring

theorem curlSquare_right {α : Type*} [Field α] (hj hk dk : α) :
    curlSquare hj hk 0 dk = dk ^ 2 * hj ^ 2 / hk ^ 2 := by
  simp only [curlSquare, mul_zero, zero_sub, neg_sq, mul_pow, div_pow]
  ring

theorem curlSquare_zero {α : Type*} [Field α] (hj hk : α) : curlSquare hj hk 0 0 = 0 := by
  simp [curlSquare]

/-- The exact numerators and denominators selected by `ohmic_dissipation_v` for one axis.
The zero flags refer to the scanned derivative representations. -/
def groupedOhmicAxis {α : Type*} [Field α] [DecidableEq α] {n : ℕ}
    (hj hk dtEta : α) (dj dk : Fin n → α) (hasJ hasK : Bool) : α :=
  if hj = hk then
    (∑ q, (dj q - dk q) ^ 2) * dtEta
  else if hasJ && hasK then
    (∑ q, (hk ^ 2 * dj q - hj ^ 2 * dk q) ^ 2) * dtEta / (hj * hk) ^ 2
  else if hasJ then
    (∑ q, dj q ^ 2) * hk ^ 2 * dtEta / hj ^ 2
  else if hasK then
    (∑ q, dk q ^ 2) * hj ^ 2 * dtEta / hk ^ 2
  else 0

/-- Each grouped branch targets the same exact Ohmic sum. An omitted direction has
identically zero exact differences. -/
theorem groupedOhmicAxis_eq {α : Type*} [Field α] [DecidableEq α] {n : ℕ} {hj hk : α}
    (hj0 : hj ≠ 0) (hk0 : hk ≠ 0) (dtEta : α) (dj dk : Fin n → α) (hasJ hasK : Bool)
    (hjZero : hasJ = false → ∀ q, dj q = 0) (hkZero : hasK = false → ∀ q, dk q = 0) :
    groupedOhmicAxis hj hk dtEta dj dk hasJ hasK = ∑ q, dtEta * curlSquare hj hk (dj q) (dk q) := by
  by_cases heq : hj = hk
  · subst hk
    simp only [groupedOhmicAxis, if_true, curlSquare_equal hj0, Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro q _
    exact mul_comm _ _
  · cases hasJ <;> cases hasK
    · simp [groupedOhmicAxis, heq, hjZero rfl, hkZero rfl, curlSquare_zero]
    · simp only [groupedOhmicAxis, heq, if_false, Bool.false_and, Bool.false_eq_true,
        if_true, hjZero rfl, curlSquare_right, div_eq_mul_inv, Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro q _
      ring
    · simp only [groupedOhmicAxis, heq, if_false, Bool.and_false, Bool.false_eq_true,
        if_true, hkZero rfl, curlSquare_left, div_eq_mul_inv, Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro q _
      ring
    · simp only [groupedOhmicAxis, heq, if_false, Bool.and_self, if_true, curlSquare_common hj0 hk0,
        div_eq_mul_inv, Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro q _
      ring

/-- Replacing the item denominators by a shared spacing keeps the exact value of
`ResistiveScale::combine_terms`, including a group containing only some of the terms. -/
theorem grouped_scale {α ι : Type*} [Field α] (s : Finset ι) (value spacing : ι → α)
    (dtEta L : α) (hL : L ≠ 0) (hspacing : ∀ i ∈ s, spacing i ≠ 0) :
    (∑ i ∈ s, value i * (L / spacing i) ^ 2) * dtEta / L ^ 2 =
      ∑ i ∈ s, value i * dtEta / spacing i ^ 2 := by
  simp only [div_eq_mul_inv, Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro i hi
  specialize hspacing i hi
  field_simp

/-- Separate spacing divisions give the same exact quotient when the combined spacing
coefficient is too wide to normalize as one binary64 value. -/
theorem split_spacing {α : Type*} [Field α] (value dtEta hj hk : α) :
    value * dtEta / hj ^ 2 / hk ^ 2 = value * dtEta / (hj * hk) ^ 2 := by
  rw [div_div, mul_pow]

theorem merge_spacing {α : Type*} [Field α] (v w dtEta h : α) :
    (v + w) * dtEta / h ^ 2 = v * dtEta / h ^ 2 + w * dtEta / h ^ 2 := by
  rw [add_mul, add_div]

def ohmicNumeratorTerm {α : Type*} [Field α] {n : ℕ}
    (x : Inputs α n) (q : Fin n) (a : Axis) : α :=
  let j := jAxis a
  let k := kAxis a
  x.timestep * x.resistivity *
    curlSquare (x.spacing j) (x.spacing k) (backwardDelta x q j k) (backwardDelta x q k j)

def workNumerator {α : Type*} [Field α] {n : ℕ} (x : Inputs α n) : α :=
  ∑ q, ∑ a, workNumeratorTerm x q a

def ohmicNumerator {α : Type*} [Field α] {n : ℕ} (x : Inputs α n) : α :=
  ∑ q, ∑ a, ohmicNumeratorTerm x q a

theorem ohmicNumerator_eq_grouped {α : Type*} [Field α] [DecidableEq α] {n : ℕ}
    (x : Inputs α n) (hspacing : ∀ a, x.spacing a ≠ 0) (hasJ hasK : Axis → Bool)
    (hjZero : ∀ a, hasJ a = false → ∀ q, backwardDelta x q (jAxis a) (kAxis a) = 0)
    (hkZero : ∀ a, hasK a = false → ∀ q, backwardDelta x q (kAxis a) (jAxis a) = 0) :
    ohmicNumerator x = ∑ a, groupedOhmicAxis (x.spacing (jAxis a)) (x.spacing (kAxis a))
      (x.timestep * x.resistivity) (fun q => backwardDelta x q (jAxis a) (kAxis a))
      (fun q => backwardDelta x q (kAxis a) (jAxis a)) (hasJ a) (hasK a) := by
  unfold ohmicNumerator
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro a _
  exact (groupedOhmicAxis_eq (hspacing _) (hspacing _) _ _ _ _ _ (hjZero a) (hkZero a)).symm

/-- The exact target of `(net_v + ohmic_v) / V` in the solver's energy gate. -/
def defect {α : Type*} [Field α] {n : ℕ} (x : Inputs α n) : α :=
  (workNumerator x + ohmicNumerator x) / volume x.spacing

theorem defect_map {α β : Type*} [Field α] [Field β] {n : ℕ}
    (f : α →+* β) (x : Inputs α n) : defect (x.map f) = f (defect x) := by
  simp [defect, workNumerator, ohmicNumerator, workNumeratorTerm, ohmicNumeratorTerm, backwardDelta,
    curlSquare, midpointSum, volume, externalCurl, map_sum, map_ofNat, Inputs.map]

private def scaleDown {α : Type*} [Div α] {n : ℕ} (x : Inputs α n) (Q : α) : Inputs α n :=
  x.map (· / Q)

/-- Interpret integer input coefficients using the common inverse quantum `Q`. -/
def physical {α : Type*} [Field α] {n : ℕ} (x : Inputs ℤ n) (Q : ℤ) : Inputs α n :=
  scaleDown (x.map (Int.castRingHom α)) (Q : α)

theorem physical_eq_map {α : Type*} [Field α] {n : ℕ} (x : Inputs ℤ n) (Q : ℤ) :
    physical (α := α) x Q = x.map (fun z => (z : α) / (Q : α)) := rfl

private theorem volume_scaleDown {α : Type*} [Field α] {n : ℕ} (x : Inputs α n) (Q : α) :
    volume (scaleDown x Q).spacing = volume x.spacing / Q ^ 3 := by
  simp only [volume, scaleDown, Inputs.map, div_eq_mul_inv, mul_inv_rev, pow_succ, pow_zero, one_mul]
  ring

private theorem midpointSum_scaleDown {α : Type*} [Field α] {n : ℕ}
    (x : Inputs α n) (Q : α) (q : Fin n) (a : Axis) :
    midpointSum (scaleDown x Q) q a = midpointSum x q a / Q := by
  simp only [midpointSum, scaleDown, Inputs.map, add_div]

private theorem externalCurl_scaleDown {α : Type*} [Field α] {n : ℕ}
    (x : Inputs α n) (Q : α) (q : Fin n) (a : Axis) :
    externalCurl (scaleDown x Q) q a = externalCurl x q a / Q := by
  simp only [externalCurl, scaleDown, Inputs.map, div_eq_mul_inv, Finset.sum_mul]

private theorem backwardDelta_scaleDown {α : Type*} [Field α] {n : ℕ}
    (x : Inputs α n) (Q : α) (q : Fin n) (j k : Axis) :
    backwardDelta (scaleDown x Q) q j k =
      (midpointSum x q k - midpointSum x (x.backward q j) k) / (Q * 2) := by
  unfold backwardDelta
  rw [midpointSum_scaleDown, midpointSum_scaleDown, div_div, div_div, sub_div]
  rfl

private theorem workTerm_scaleDown {α : Type*} [Field α] [CharZero α] {n : ℕ}
    (x : Inputs α n) {Q : α} (hQ : Q ≠ 0) (q : Fin n) (a : Axis) :
    4 * Q ^ 11 * volume (scaleDown x Q).spacing ^ 2 *
      workNumeratorTerm (scaleDown x Q) q a = workTerm x Q q a := by
  rw [workNumeratorTerm, volume_scaleDown, midpointSum_scaleDown, externalCurl_scaleDown]
  simp only [workTerm, scaleDown, Inputs.map]
  field_simp
  ring

private theorem ohmicTerm_scaleDown {α : Type*} [Field α] [CharZero α] {n : ℕ}
    (x : Inputs α n) {Q : α} (hQ : Q ≠ 0) (hspacing : ∀ a, x.spacing a ≠ 0)
    (q : Fin n) (a : Axis) :
    4 * Q ^ 11 * volume (scaleDown x Q).spacing ^ 2 *
      ohmicNumeratorTerm (scaleDown x Q) q a = ohmicTerm x Q q a := by
  have hj := hspacing (jAxis a)
  have hk := hspacing (kAxis a)
  rw [volume_cyclic (scaleDown x Q).spacing a, ohmicNumeratorTerm,
    backwardDelta_scaleDown, backwardDelta_scaleDown]
  simp only [curlSquare, ohmicTerm, scaleDown, Inputs.map]
  field_simp
  ring

private theorem residue_scaleDown {α : Type*} [Field α] [CharZero α] {n : ℕ}
    (x : Inputs α n) {Q : α} (hQ : Q ≠ 0) (hspacing : ∀ a, x.spacing a ≠ 0) :
    residue x Q = 4 * Q ^ 11 * volume (scaleDown x Q).spacing ^ 3 * defect (scaleDown x Q) := by
  have hV : volume (scaleDown x Q).spacing ≠ 0 := by
    rw [volume_scaleDown]
    exact div_ne_zero (mul_ne_zero (mul_ne_zero (hspacing 0) (hspacing 1)) (hspacing 2))
      (pow_ne_zero _ hQ)
  calc
    residue x Q = 4 * Q ^ 11 * volume (scaleDown x Q).spacing ^ 2 *
        (workNumerator (scaleDown x Q) + ohmicNumerator (scaleDown x Q)) := by
      simp only [residue, axisResidue, ← workTerm_scaleDown x hQ, ← ohmicTerm_scaleDown x hQ hspacing,
        workNumerator, ohmicNumerator, mul_add, Finset.mul_sum, Finset.sum_add_distrib]
    _ = _ := by
      unfold defect
      field_simp

/-- Multiplying the exact diagnostic by `4 Q^11 V^3` clears all spacing and midpoint
denominators. The result is the integer represented by the replay polynomial. -/
theorem intResidue_eq_scaled_defect {α : Type*} [Field α] [CharZero α] {n : ℕ}
    (x : Inputs ℤ n) {Q : ℤ} (hQ : Q ≠ 0) (hspacing : ∀ a, (physical (α := α) x Q).spacing a ≠ 0) :
    ((residue x Q : ℤ) : α) =
      4 * (Q : α) ^ 11 * volume (physical x Q).spacing ^ 3 * defect (physical x Q) := by
  have hspacing' (a : Axis) : ((x.spacing a : ℤ) : α) ≠ 0 := by
    intro h
    exact hspacing a (by simp [physical, scaleDown, Inputs.map, h])
  calc
    ((residue x Q : ℤ) : α) = residue (x.map (Int.castRingHom α)) (Q : α) :=
      (residue_map (Int.castRingHom α) x Q).symm
    _ = _ := residue_scaleDown _ (Int.cast_ne_zero.mpr hQ) hspacing'

theorem defect_eq_zero_of_bounded_residue {α : Type*} [Field α] [CharZero α] {n modulus : ℕ}
    (x : Inputs ℤ n) {Q : ℤ} (hQ : Q ≠ 0) (hspacing : ∀ a, (physical (α := α) x Q).spacing a ≠ 0)
    (hbound : (residue x Q).natAbs < modulus)
    (hzero : residue (x.map (Int.castRingHom (ZMod modulus))) (Q : ZMod modulus) = 0) :
    defect (physical (α := α) x Q) = 0 := by
  change residue (x.map (Int.castRingHom (ZMod modulus))) (Int.castRingHom (ZMod modulus) Q) = 0 at hzero
  rw [residue_map (Int.castRingHom (ZMod modulus)) x Q] at hzero
  have hdvd : modulus ∣ (residue x Q).natAbs := by
    simpa using Int.natAbs_dvd_natAbs.mpr ((ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp hzero)
  have hr := Int.natAbs_eq_zero.mp (Nat.eq_zero_of_dvd_of_lt hdvd hbound)
  have heq := intResidue_eq_scaled_defect x hQ hspacing
  rw [hr, Int.cast_zero] at heq
  have hV := mul_ne_zero (mul_ne_zero (hspacing 0) (hspacing 1)) (hspacing 2)
  exact (mul_eq_zero.mp heq.symm).resolve_left
    (mul_ne_zero (mul_ne_zero (by norm_num) (pow_ne_zero _ (Int.cast_ne_zero.mpr hQ)))
      (pow_ne_zero _ hV))

/-- Integer coefficient of the physical value one on the lattice with exponent `base ≤ 0`. -/
def inverseQuantum (base : ℤ) : ℤ := 2 ^ (-base).toNat

theorem inverseQuantum_cast {α : Type*} [Field α] {base : ℤ} (hbase : base ≤ 0) :
    ((inverseQuantum base : ℤ) : α) = (2 : α) ^ (-base) := by
  simp only [inverseQuantum, Int.cast_pow, Int.cast_ofNat]
  rw [← zpow_natCast, Int.toNat_of_nonneg (neg_nonneg.mpr hbase)]

theorem physical_eq_dyadic {α : Type*} [Field α] {n : ℕ} (x : Inputs ℤ n) {base : ℤ}
    (hbase : base ≤ 0) :
    physical (α := α) x (inverseQuantum base) = x.map (fun z => (z : α) * (2 : α) ^ base) := by
  simp only [physical_eq_map, inverseQuantum_cast hbase, zpow_neg, div_inv_eq_mul]

def boundExponent (base enclosureUpper : ℤ) (spacingUpper : Axis → ℤ) : ℤ :=
  2 - 11 * base + 3 * (spacingUpper 0 + spacingUpper 1 + spacingUpper 2) + enclosureUpper

section Bound

variable {α : Type*} [Field α] [LinearOrder α] [IsStrictOrderedRing α]

private theorem volume_dyadic_upper (h : Axis → α) (e : Axis → ℤ) (hpos : ∀ a, 0 < h a)
    (hupper : ∀ a, h a ≤ (2 : α) ^ e a) :
    volume h ≤ (2 : α) ^ (e 0 + e 1 + e 2) := by
  have htwo : 0 < (2 : α) := by norm_num
  rw [zpow_add₀ htwo.ne', zpow_add₀ htwo.ne', volume]
  exact mul_le_mul (mul_le_mul (hupper 0) (hupper 1) (hpos 1).le (zpow_nonneg htwo.le _))
    (hupper 2) (hpos 2).le (mul_nonneg (zpow_nonneg htwo.le _) (zpow_nonneg htwo.le _))

private theorem bound_power {base : ℤ} (hbase : base ≤ 0) (enclosureUpper : ℤ) (spacingUpper : Axis → ℤ) :
    4 * ((inverseQuantum base : ℤ) : α) ^ 11 *
      ((2 : α) ^ (spacingUpper 0 + spacingUpper 1 + spacingUpper 2)) ^ (3 : ℕ) *
      (2 : α) ^ enclosureUpper = (2 : α) ^ boundExponent base enclosureUpper spacingUpper := by
  let e := spacingUpper 0 + spacingUpper 1 + spacingUpper 2
  have h11 : ((2 : α) ^ (-base)) ^ (11 : ℕ) = (2 : α) ^ ((-base) * 11) := by
    rw [zpow_mul]
    exact (zpow_natCast _ 11).symm
  have h3 : ((2 : α) ^ e) ^ (3 : ℕ) = (2 : α) ^ (e * 3) := by
    rw [zpow_mul]
    exact (zpow_natCast _ 3).symm
  have htwo : (2 : α) ≠ 0 := by norm_num
  change 4 * ((inverseQuantum base : ℤ) : α) ^ 11 * ((2 : α) ^ e) ^ (3 : ℕ) *
    (2 : α) ^ enclosureUpper = _
  rw [inverseQuantum_cast hbase, h11, h3, show (4 : α) = (2 : α) ^ (2 : ℤ) by norm_num,
    ← zpow_add₀ htwo, ← zpow_add₀ htwo, ← zpow_add₀ htwo]
  congr 1
  unfold boundExponent e
  ring

/-- The exponents used by the kernel bound the magnitude of the signed scaled defect. -/
theorem dyadic_bound {n : ℕ} (x : Inputs ℤ n) {base enclosureUpper : ℤ} {spacingUpper : Axis → ℤ}
    (hbase : base ≤ 0)
    (hpos : ∀ a, 0 < (physical (α := α) x (inverseQuantum base)).spacing a)
    (hspacing : ∀ a, (physical (α := α) x (inverseQuantum base)).spacing a ≤ (2 : α) ^ spacingUpper a)
    (hdefect : |defect (physical (α := α) x (inverseQuantum base))| < (2 : α) ^ enclosureUpper)
    (hbound : boundExponent base enclosureUpper spacingUpper ≤ 128) :
    (residue x (inverseQuantum base)).natAbs < 2 ^ 128 := by
  let Q := inverseQuantum base
  let V := volume (physical (α := α) x Q).spacing
  let e := spacingUpper 0 + spacingUpper 1 + spacingUpper 2
  have htwo : 0 < (2 : α) := by norm_num
  have hQ0 : Q ≠ 0 := pow_ne_zero _ (by decide)
  have hQ : 0 < (Q : α) := by
    rw [inverseQuantum_cast hbase]
    exact zpow_pos htwo _
  have hV : 0 < V := mul_pos (mul_pos (hpos 0) (hpos 1)) (hpos 2)
  have hVupper : V ≤ (2 : α) ^ e := volume_dyadic_upper _ _ hpos hspacing
  have hfactor : 0 < (4 : α) * (Q : α) ^ 11 * V ^ 3 :=
    mul_pos (mul_pos (by norm_num) (pow_pos hQ _)) (pow_pos hV _)
  have hmag := congrArg abs (intResidue_eq_scaled_defect x hQ0 (fun a => (hpos a).ne'))
  rw [← Int.cast_abs, ← Int.natCast_natAbs, Int.cast_natCast, abs_mul, abs_of_pos hfactor] at hmag
  apply (Nat.cast_lt (α := α)).mp
  rw [Nat.cast_pow, Nat.cast_ofNat, ← zpow_natCast]
  calc
    ((residue x Q).natAbs : α) = 4 * (Q : α) ^ 11 * V ^ 3 * |defect (physical x Q)| := hmag
    _ < 4 * (Q : α) ^ 11 * V ^ 3 * (2 : α) ^ enclosureUpper :=
      mul_lt_mul_of_pos_left hdefect hfactor
    _ ≤ 4 * (Q : α) ^ 11 * ((2 : α) ^ e) ^ (3 : ℕ) * (2 : α) ^ enclosureUpper :=
      mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hV.le hVupper _) (mul_nonneg (by norm_num) (pow_nonneg hQ.le _)))
        (zpow_nonneg htwo.le _)
    _ = (2 : α) ^ boundExponent base enclosureUpper spacingUpper := bound_power hbase _ _
    _ ≤ (2 : α) ^ ((128 : ℕ) : ℤ) := zpow_le_zpow_right₀ (by norm_num) hbound

/-- Zero replay and a trusted outward enclosure imply exact balance. The solver supplies the
enclosure `|defect| ≤ enclosure`; the dyadic decoder supplies its strict power-of-two bound. -/
theorem defect_eq_zero_of_dyadic_replay {n : ℕ} (x : Inputs ℤ n)
    {base enclosureUpper : ℤ} {spacingUpper : Axis → ℤ} {enclosure : α} (hbase : base ≤ 0)
    (hpos : ∀ a, 0 < (physical (α := α) x (inverseQuantum base)).spacing a)
    (hspacing : ∀ a, (physical (α := α) x (inverseQuantum base)).spacing a ≤ (2 : α) ^ spacingUpper a)
    (houtward : |defect (physical x (inverseQuantum base))| ≤ enclosure)
    (henclosure : enclosure < (2 : α) ^ enclosureUpper)
    (hbound : boundExponent base enclosureUpper spacingUpper ≤ 128)
    (hzero : residue (x.map (Int.castRingHom (ZMod (2 ^ 128))))
      (inverseQuantum base : ZMod (2 ^ 128)) = 0) :
    defect (physical (α := α) x (inverseQuantum base)) = 0 :=
  defect_eq_zero_of_bounded_residue x (pow_ne_zero _ (by decide)) (fun a => (hpos a).ne')
    (dyadic_bound x hbase hpos hspacing (houtward.trans_lt henclosure) hbound) hzero

end Bound

end Mhd.Hall.ExactBalanceSolverModel

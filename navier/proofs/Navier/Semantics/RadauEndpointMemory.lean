import Mathlib.LinearAlgebra.Vandermonde
import Mathlib.Tactic

/-! Exact observations of a homogeneous scalar Radau IIA step. The stiffness is
the decay rate times the step length. -/

namespace Navier.Semantics.RadauEndpointMemory

set_option autoImplicit false

variable {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]

def denominator (x : K) : K := 1 + 2 * x / 3 + x ^ 2 / 6

theorem denominator_pos {x : K} (hx : 0 ≤ x) : 0 < denominator x := by
  unfold denominator
  positivity

def firstFactor (x : K) : K := (1 + x / 3) / denominator x

def endpointFactor (x : K) : K := (1 - x / 3) / denominator x

/-- The two-stage Radau IIA tableau applied to homogeneous decay. -/
structure DecayStep (x initial first endpoint : K) : Prop where
  firstRow : (1 + 5 * x / 12) * first - x / 12 * endpoint = initial
  endpointRow : 3 * x / 4 * first + (1 + x / 4) * endpoint = initial

theorem decayStep_iff {x initial first endpoint : K} (hx : 0 ≤ x) :
    DecayStep x initial first endpoint ↔
      first = firstFactor x * initial ∧ endpoint = endpointFactor x * initial := by
  have hd := (denominator_pos hx).ne'
  constructor
  · intro step
    constructor
    · rw [firstFactor, div_mul_eq_mul_div, eq_div_iff hd]
      unfold denominator
      linear_combination (1 + x / 4) * step.firstRow + (x / 12) * step.endpointRow
    · rw [endpointFactor, div_mul_eq_mul_div, eq_div_iff hd]
      unfold denominator
      linear_combination -(3 * x / 4) * step.firstRow + (1 + 5 * x / 12) * step.endpointRow
  · rintro ⟨rfl, rfl⟩
    constructor <;> unfold firstFactor endpointFactor <;> field_simp [hd] <;> unfold denominator <;> ring

/-- The stored scalar stage rate rows are the inverse of the tableau. -/
theorem decayStep_iff_rates {dt rate initial first endpoint : K} (hdt : dt ≠ 0) :
    DecayStep (dt * rate) initial first endpoint ↔
      (3 * first + endpoint - 4 * initial) / (2 * dt) = -rate * first ∧
      (-9 * first + 5 * endpoint + 4 * initial) / (2 * dt) = -rate * endpoint := by
  have scale : 2 * dt ≠ 0 := mul_ne_zero (by norm_num) hdt
  rw [div_eq_iff scale, div_eq_iff scale]
  constructor
  · intro step
    constructor
    · linear_combination 3 * step.firstRow + step.endpointRow
    · linear_combination -9 * step.firstRow + 5 * step.endpointRow
  · rintro ⟨firstRate, endpointRate⟩
    constructor
    · linear_combination (5 / 24 : K) * firstRate - (1 / 24 : K) * endpointRate
    · linear_combination (3 / 8 : K) * firstRate + (1 / 8 : K) * endpointRate

private theorem endpoint_cross (x y : K) :
    (1 - x / 3) * denominator y - (1 - y / 3) * denominator x =
      (y - x) * (27 - (x - 3) * (y - 3)) / 18 := by
  unfold denominator
  ring

/-- The distinct endpoint aliases are paired by a single hyperbola. -/
theorem endpointFactor_eq_iff {x y : K} (hx : 0 ≤ x) (hy : 0 ≤ y) :
    endpointFactor x = endpointFactor y ↔ x = y ∨ (x - 3) * (y - 3) = 27 := by
  unfold endpointFactor
  rw [div_eq_div_iff (denominator_pos hx).ne' (denominator_pos hy).ne',
    ← sub_eq_zero, endpoint_cross, div_eq_zero_iff, mul_eq_zero]
  have h18 : (18 : K) ≠ 0 := by norm_num
  simp only [sub_eq_zero, h18, or_false]
  exact or_congr eq_comm eq_comm

/-- The first stage distinguishes every pair of nonnegative stiffnesses
when the initial amplitude has been fixed and normalized. -/
theorem firstFactor_strict {x y : K} (hx : 0 ≤ x) (hxy : x < y) :
    firstFactor y < firstFactor x := by
  have hy := hx.trans hxy.le
  apply (div_lt_div_iff₀ (denominator_pos hy) (denominator_pos hx)).2
  have difference :
      (1 + x / 3) * denominator y - (1 + y / 3) * denominator x =
        (y - x) * (1 / 3 + (x + y) / 6 + x * y / 18) := by
    unfold denominator
    ring
  apply sub_pos.mp
  rw [difference]
  exact mul_pos (sub_pos.mpr hxy) (by positivity)

theorem firstFactor_injective_on {x y : K} (hx : 0 ≤ x) (hy : 0 ≤ y)
    (same : firstFactor x = firstFactor y) : x = y := by
  rcases lt_trichotomy x y with lt | eq | gt
  · exact False.elim ((firstFactor_strict hx lt).ne same.symm)
  · exact eq
  · exact False.elim ((firstFactor_strict hy gt).ne same)

theorem aliases_above_three {x y : K} (hx : 0 ≤ x) (hy : 0 ≤ y)
    (different : x ≠ y) (same : endpointFactor x = endpointFactor y) : 3 < x ∧ 3 < y := by
  have product := ((endpointFactor_eq_iff hx hy).mp same).resolve_left different
  have positive : 0 < (x - 3) * (y - 3) := product.symm ▸ (by norm_num : (0 : K) < 27)
  rcases (mul_pos_iff.mp positive) with ⟨a, b⟩ | ⟨a, b⟩
  · exact ⟨sub_pos.mp a, sub_pos.mp b⟩
  · have bound : (3 - x) * (3 - y) ≤ 3 * 3 :=
      mul_le_mul (sub_le_self _ hx) (sub_le_self _ hy) (by linarith) (by norm_num)
    nlinarith only [bound, product]

/-- At most two nonnegative rates give any endpoint factor. -/
theorem endpoint_alias_pair {x y z : K} (hx : 0 ≤ x) (hy : 0 ≤ y) (hz : 0 ≤ z)
    (different : x ≠ y) (first : endpointFactor x = endpointFactor y)
    (second : endpointFactor x = endpointFactor z) : z = x ∨ z = y := by
  rcases (endpointFactor_eq_iff hx hz).mp second with same | pair
  · exact Or.inl same.symm
  · have known := ((endpointFactor_eq_iff hx hy).mp first).resolve_left different
    have above := (aliases_above_three hx hy different first).1
    have equal := mul_left_cancel₀ (sub_pos.mpr above).ne' (pair.trans known.symm)
    exact Or.inr (by linarith only [equal])

/-- A second distinct positive step length rules out every scalar endpoint alias. -/
theorem two_steps_identify {a b rate other : K} (ha : 0 < a) (hb : 0 < b) (steps : a ≠ b)
    (hr : 0 ≤ rate) (ho : 0 ≤ other)
    (first : endpointFactor (a * rate) = endpointFactor (a * other))
    (second : endpointFactor (b * rate) = endpointFactor (b * other)) : rate = other := by
  by_contra different
  have refuse (h : K) (hh : 0 < h) : h * rate ≠ h * other := fun same =>
    different (mul_left_cancel₀ hh.ne' same)
  have perStep (h : K) (hh : 0 < h)
      (same : endpointFactor (h * rate) = endpointFactor (h * other)) :
      (h * rate - 3) * (h * other - 3) = 27 :=
    ((endpointFactor_eq_iff (mul_nonneg hh.le hr) (mul_nonneg hh.le ho)).mp same).resolve_left
      (refuse h hh)
  have combined : (a - b) * (a * b * rate * other + 18) = 0 := by
    linear_combination b * perStep a ha first - a * perStep b hb second
  exact (mul_ne_zero (sub_ne_zero.mpr steps) (by positivity)) combined

/-- The stage equations eliminate the initial amplitude. -/
theorem DecayStep.stageBalance {x initial first endpoint : K}
    (step : DecayStep x initial first endpoint) :
    3 * (first - endpoint) = x * (first + endpoint) := by
  linear_combination 3 * step.firstRow - 3 * step.endpointRow

theorem DecayStep.stageSum {x initial first endpoint : K} (step : DecayStep x initial first endpoint)
    (hx : 0 ≤ x) : first + endpoint = 2 * initial / denominator x := by
  rw [(decayStep_iff hx).mp step |>.1, (decayStep_iff hx).mp step |>.2]
  unfold firstFactor endpointFactor
  ring

theorem DecayStep.recover {x initial first endpoint : K} (step : DecayStep x initial first endpoint)
    (hx : 0 ≤ x) (nonzero : initial ≠ 0) :
    3 * (first - endpoint) / (first + endpoint) = x := by
  have signal : first + endpoint ≠ 0 := by
    rw [step.stageSum hx]
    exact div_ne_zero (mul_ne_zero (by norm_num) nonzero) (denominator_pos hx).ne'
  exact (div_eq_iff signal).mpr step.stageBalance

/-- An absolute stiffness error bound scaled by the actual observed stage sum. -/
theorem DecayStep.error {x y initial proposed first endpoint a b : K}
    (actual : DecayStep x initial first endpoint) (candidate : DecayStep y proposed a b) :
    |x - y| * |first + endpoint| ≤ (3 + |y|) * (|first - a| + |endpoint - b|) := by
  have difference : (x - y) * (first + endpoint) =
      3 * ((first - a) - (endpoint - b)) - y * ((first - a) + (endpoint - b)) := by
    linear_combination -actual.stageBalance + candidate.stageBalance
  rw [← abs_mul, difference]
  calc
    _ ≤ |3 * ((first - a) - (endpoint - b))| + |y * ((first - a) + (endpoint - b))| := abs_sub _ _
    _ ≤ 3 * (|first - a| + |endpoint - b|) + |y| * (|first - a| + |endpoint - b|) := by
      rw [abs_mul, abs_mul, abs_of_nonneg (by norm_num : (0 : K) ≤ 3)]
      exact add_le_add (mul_le_mul_of_nonneg_left (abs_sub _ _) (by norm_num))
        (mul_le_mul_of_nonneg_left (abs_add_le _ _) (abs_nonneg _))
    _ = _ := by ring

/-- An unforced history obtained by repeating the same scalar step. -/
def endpointHistory (x initial : K) (n : ℕ) : K := endpointFactor x ^ n * initial

theorem endpointHistory_of_steps {x : K} (hx : 0 ≤ x) (ends firsts : ℕ → K)
    (steps : ∀ n, DecayStep x (ends n) (firsts n) (ends (n + 1))) (n : ℕ) :
    ends n = endpointHistory x (ends 0) n := by
  induction n with
  | zero => simp [endpointHistory]
  | succ n ih =>
    rw [(decayStep_iff hx).mp (steps n) |>.2, ih]
    unfold endpointHistory
    rw [pow_succ]
    ring

/-- Two distinct first-stage factors separate residues in the same endpoint bucket. -/
theorem paired_residues {x y a b c d : K} (hx : 0 ≤ x) (hy : 0 ≤ y) (distinct : x ≠ y)
    (endpoint : a + b = c + d)
    (first : firstFactor x * a + firstFactor y * b = firstFactor x * c + firstFactor y * d) :
    a = c ∧ b = d := by
  have separated : firstFactor x - firstFactor y ≠ 0 :=
    sub_ne_zero.mpr (fun same => distinct (firstFactor_injective_on hx hy same))
  have product : (a - c) * (firstFactor x - firstFactor y) = 0 := by
    linear_combination first - firstFactor y * endpoint
  have left := sub_eq_zero.mp ((mul_eq_zero.mp product).resolve_right separated)
  exact ⟨left, by linarith only [endpoint, left]⟩

section Finite

open scoped BigOperators

variable {n : ℕ}

omit [LinearOrder K] [IsStrictOrderedRing K] in
private theorem residues_eq_of_moments (gain a b : Fin n → K) (distinct : Function.Injective gain)
    (same : ∀ k : Fin n, (∑ i, gain i ^ k.val * a i) = ∑ i, gain i ^ k.val * b i) : a = b := by
  have det : (Matrix.vandermonde gain).transpose.det ≠ 0 := by
    rw [Matrix.det_transpose]
    exact Matrix.det_vandermonde_ne_zero_iff.mpr distinct
  have unit : IsUnit (Matrix.vandermonde gain).transpose :=
    (Matrix.isUnit_iff_isUnit_det _).mpr (isUnit_iff_ne_zero.mpr det)
  apply (Matrix.mulVec_injective_iff_isUnit.mpr unit)
  funext k
  simpa only [Matrix.mulVec, dotProduct, Matrix.transpose_apply, Matrix.vandermonde_apply] using same k

/-- A readout of two known lists of modes, at one fixed step length. Use the
constant one for endpoints and the first-stage factor for the next stage. -/
def pairedReadout (read : K → K) (x y a b : Fin n → K) (k : ℕ) : K :=
  ∑ i, (endpointFactor (x i) ^ k * (read (x i) * a i) +
    endpointFactor (y i) ^ k * (read (y i) * b i))

omit [LinearOrder K] [IsStrictOrderedRing K] in
private theorem pairedReadout_grouped (read : K → K) (x y a b : Fin n → K) (k : ℕ)
    (aliases : ∀ i, endpointFactor (x i) = endpointFactor (y i)) :
    pairedReadout read x y a b k =
      ∑ i, endpointFactor (x i) ^ k * (read (x i) * a i + read (y i) * b i) := by
  unfold pairedReadout
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← aliases i, mul_add]

/-- For `n` known pairs with distinct endpoint factors between pairs, the
first `n` endpoint readouts and the first `n` corresponding stage readouts
identify both residue lists. -/
theorem pairedReadout_identify (x y a b c d : Fin n → K)
    (hx : ∀ i, 0 ≤ x i) (hy : ∀ i, 0 ≤ y i) (different : ∀ i, x i ≠ y i)
    (aliases : ∀ i, endpointFactor (x i) = endpointFactor (y i))
    (distinct : Function.Injective fun i => endpointFactor (x i))
    (ends : ∀ k : Fin n, pairedReadout (fun _ => 1) x y a b k.val =
      pairedReadout (fun _ => 1) x y c d k.val)
    (firsts : ∀ k : Fin n, pairedReadout firstFactor x y a b k.val =
      pairedReadout firstFactor x y c d k.val) : a = c ∧ b = d := by
  have total : (fun i => a i + b i) = (fun i => c i + d i) := by
    apply residues_eq_of_moments (fun i => endpointFactor (x i)) _ _ distinct
    intro k
    simpa only [pairedReadout_grouped _ _ _ _ _ _ aliases, one_mul] using ends k
  have stage : (fun i => firstFactor (x i) * a i + firstFactor (y i) * b i) =
      (fun i => firstFactor (x i) * c i + firstFactor (y i) * d i) := by
    apply residues_eq_of_moments (fun i => endpointFactor (x i)) _ _ distinct
    intro k
    simpa only [pairedReadout_grouped _ _ _ _ _ _ aliases] using firsts k
  have individual (i : Fin n) : a i = c i ∧ b i = d i :=
    paired_residues (hx i) (hy i) (different i) (congrFun total i) (congrFun stage i)
  exact ⟨funext fun i => (individual i).1, funext fun i => (individual i).2⟩

end Finite

theorem four_thirty_steps :
    DecayStep (4 : ℚ) 1 (7 / 19) (-1 / 19) ∧
      DecayStep (30 : ℚ) 1 (11 / 171) (-1 / 19) := by
  constructor <;> constructor <;> norm_num

theorem four_thirty_endpoint_alias (n : ℕ) :
    endpointHistory (4 : ℚ) 1 n = endpointHistory 30 1 n := by
  norm_num [endpointHistory, endpointFactor, denominator]

theorem four_thirty_first_separates : firstFactor (4 : ℚ) ≠ firstFactor 30 := by
  norm_num [firstFactor, denominator]

/-- info: 'Navier.Semantics.RadauEndpointMemory.decayStep_iff_rates' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms decayStep_iff_rates

/-- info: 'Navier.Semantics.RadauEndpointMemory.endpoint_alias_pair' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms endpoint_alias_pair

/-- info: 'Navier.Semantics.RadauEndpointMemory.two_steps_identify' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms two_steps_identify

/-- info: 'Navier.Semantics.RadauEndpointMemory.DecayStep.error' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms DecayStep.error

/-- info: 'Navier.Semantics.RadauEndpointMemory.pairedReadout_identify' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms pairedReadout_identify

/-- info: 'Navier.Semantics.RadauEndpointMemory.four_thirty_endpoint_alias' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms four_thirty_endpoint_alias

/-- info: 'Navier.Semantics.RadauEndpointMemory.four_thirty_first_separates' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms four_thirty_first_separates

end Navier.Semantics.RadauEndpointMemory

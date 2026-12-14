import Mhd.Hall.NativeHallGuide
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Series
import Mathlib.Data.Fin.VecNotation
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Tactic.FinCases

/-!
# The fixed-grid Hall exchange obstruction

Both trajectories solve the native pure-Hall equation on the same physical
periodic box. The dyadic face restriction is stationary on the coarse grid.
The common coarse record therefore admits two signed exchanges.
The coarse spacing in this construction is two throughout.
-/

namespace Mhd.HallTerminalFixedGrid

noncomputable section

open HallAdjoint (Triple dot hallCross)
open HallAdjoint.Periodic (cartesian Field)
open NativeHallGuide
open scoped BigOperators

abbrev FineSite := Fin 2 × Fin 2 × Fin 4
abbrev CoarseSite := Fin 1 × Fin 1 × Fin 2

def fine : Grid FineSite := ⟨cartesian 2 2 4, (1, 1, 1), by norm_num⟩
def coarse : Grid CoarseSite := ⟨cartesian 1 1 2, (2, 2, 2), by norm_num⟩

def guide : Triple := (0, 0, 1)

private def blocks : Fin 4 → ℝ := ![1, 1, -1, -1]
private def pairs : Fin 4 → ℝ := ![1, -1, -1, 1]
private def parity : Fin 2 → ℝ := ![1, -1]

@[local simp] private theorem neg_one_fin_two : (-1 : Fin 2) = 1 := by decide
@[local simp] private theorem neg_one_fin_four : (-1 : Fin 4) = 3 := by decide

/-- Samples of the same smooth physical coefficient at the two sets of cell centers. -/
def coefficient (x : ℝ) : ℝ := 2 + Real.sin (Real.pi * x)
def fineCoefficient (q : FineSite) : ℝ := 2 + parity q.1
def coarseCoefficient (_ : CoarseSite) : ℝ := 2

theorem fine_cell_sample (q : FineSite) :
    coefficient ((q.1.val : ℝ) + 1 / 2) = fineCoefficient q := by
  obtain ⟨i, j, k⟩ := q
  fin_cases i
  · have h : Real.pi * ((0 : ℝ) + 1 / 2) = Real.pi / 2 := by ring
    simpa [coefficient, fineCoefficient, parity] using congrArg (fun x : ℝ ↦ 2 + Real.sin x) h
  · have h : Real.pi * ((1 : ℝ) + 1 / 2) = Real.pi / 2 + Real.pi := by ring
    have he : 2 + Real.sin (Real.pi * ((1 : ℝ) + 1 / 2)) = 2 + (-1) := by
      rw [h, Real.sin_add_pi, Real.sin_pi_div_two]
    simpa [coefficient, fineCoefficient, parity] using he

theorem coarse_cell_sample (q : CoarseSite) :
    coefficient (2 * ((q.1.val : ℝ) + 1 / 2)) = coarseCoefficient q := by
  obtain ⟨i, j, k⟩ := q
  fin_cases i
  norm_num [coefficient, coarseCoefficient, Real.sin_pi]

/-- The amplitudes of the field are r, b and v in the axial pair mode.
The stationary parts of the transverse components use the blocks mode. -/
def fineField (r b v : ℝ) : Density FineSite := fun q ↦
  (r * pairs q.2.2,
    blocks q.2.2 + b * pairs q.2.2 + parity q.1 * (-2 * blocks q.2.2 + v * pairs q.2.2),
    1)

def coarseField : Density CoarseSite := fun q ↦ (0, parity q.2.2, 1)

private def cellCross (r b v : ℝ) : Density FineSite := fun q ↦
  hallCross (fineCoefficient q)
    (-pairs q.2.2 + b * blocks q.2.2 + parity q.1 * (2 * pairs q.2.2 + v * blocks q.2.2),
      -r * blocks q.2.2, 0)
    (r * pairs q.2.2 / 2, (blocks q.2.2 + b * pairs q.2.2) / 2, 1)

set_option maxHeartbeats 1200000 in
private theorem fine_electric_eq_scatter (r b v : ℝ) :
    electricField fine fineCoefficient (fineField r b v) = scatter fine (cellCross r b v) := by
  have gatheredCurrent : gatherEdges fine (current fine (fineField r b v)) =
      fun q ↦ (-pairs q.2.2 + b * blocks q.2.2 +
        parity q.1 * (2 * pairs q.2.2 + v * blocks q.2.2), -r * blocks q.2.2, 0) := by
    funext q
    obtain ⟨i, j, k⟩ := q
    fin_cases i <;> fin_cases k <;>
      norm_num [gatherEdges, current, fine, cartesian, Module.End.mul_apply, fineField,
        Field.ofComponents, Field.x, Field.y, Field.z, parity, blocks, pairs, Fin.add_def, Fin.sub_def] <;>
      (try simp) <;> (repeat' apply And.intro) <;> ring
  have gatheredField : gatherEdges fine (pairing fine (fineField r b v)) =
      fun q ↦ (r * pairs q.2.2 / 2, (blocks q.2.2 + b * pairs q.2.2) / 2, 1) := by
    funext q
    obtain ⟨i, j, k⟩ := q
    fin_cases i <;> fin_cases k <;>
      norm_num [gatherEdges, pairing, scatter, gatherFaces, fine, cartesian,
        Module.End.mul_apply, fineField, Field.ofComponents, Field.x, Field.y, Field.z,
        parity, blocks, pairs, Fin.add_def, Fin.sub_def] <;>
      (try simp) <;> ring
  rw [electricField, gatheredCurrent, gatheredField]
  rfl

set_option maxHeartbeats 1200000 in
/-- Full native edge output, including the mean that cannot be read from its curl. -/
theorem fine_electric (r b v : ℝ) :
    electricField fine fineCoefficient (fineField r b v) = fun q ↦
      let k := q.2.2
      let axialMean := (blocks k + blocks (k - 1)) / 2
      (-r * fineCoefficient q * axialMean, -(2 * b + v) * axialMean,
        (2 * b + v) / 2 + ((2 * b + v) * b / 2 + r ^ 2) * blocks k * pairs k) := by
  rw [fine_electric_eq_scatter]
  funext q
  obtain ⟨i, j, k⟩ := q
  fin_cases i <;> fin_cases k <;>
    norm_num [scatter, fine, cartesian, Module.End.mul_apply, cellCross,
      hallCross, fineCoefficient, Field.ofComponents, Field.x, Field.y, Field.z, parity, blocks,
      pairs, Fin.add_def, Fin.sub_def] <;>
    (try simp) <;> (repeat' apply And.intro) <;> ring

set_option maxHeartbeats 1000000 in
/-- The exact right-hand side on the full fine staggered grid. -/
theorem fine_rhs (r b v : ℝ) :
    -curl fine (electricField fine fineCoefficient (fineField r b v)) = fun q ↦
      (-(2 * b + v) * pairs q.2.2, 2 * r * pairs q.2.2 + parity q.1 * (r * pairs q.2.2), 0) := by
  rw [fine_electric]
  funext q
  obtain ⟨i, j, k⟩ := q
  fin_cases i <;> fin_cases k <;>
    norm_num [curl, fine, cartesian, Module.End.mul_apply, fineCoefficient,
      Field.ofComponents, Field.x, Field.y, Field.z, parity, blocks, pairs, Fin.add_def, Fin.sub_def] <;>
    ring

/-- Face-area restriction on inherited normal planes. Each component averages
its four tangential children at spacing one. -/
def restrictFaces (b : Density FineSite) : Density CoarseSite := fun q ↦
  let k : Fin 4 := ⟨2 * q.2.2.val, by omega⟩
  (((b (0, 0, k)).1 + (b (0, 1, k)).1 + (b (0, 0, k + 1)).1 + (b (0, 1, k + 1)).1) / 4,
    ((b (0, 0, k)).2.1 + (b (1, 0, k)).2.1 + (b (0, 0, k + 1)).2.1 +
      (b (1, 0, k + 1)).2.1) / 4,
    ((b (0, 0, k)).2.2 + (b (0, 1, k)).2.2 + (b (1, 0, k)).2.2 + (b (1, 1, k)).2.2) / 4)

theorem restrict_fineField (r b v : ℝ) : restrictFaces (fineField r b v) = coarseField := by
  funext q
  obtain ⟨i, j, k⟩ := q
  fin_cases k <;>
    norm_num [restrictFaces, fineField, coarseField, parity, pairs, blocks, Fin.add_def] <;> ring

theorem coarse_electric : electricField coarse coarseCoefficient coarseField = 0 := by
  have h : gatherEdges coarse (current coarse coarseField) = 0 := by
    funext q
    obtain ⟨i, j, k⟩ := q
    fin_cases k <;>
      norm_num [gatherEdges, current, coarse, cartesian, Module.End.mul_apply, coarseField,
        Field.ofComponents, Field.x, Field.y, Field.z, parity, Fin.add_def, Fin.sub_def] <;> simp <;> norm_num
  rw [electricField, h]
  exact (congrArg (scatter coarse) (funext fun q ↦ by simp [hallCross])).trans
    (map_zero _)

theorem projected_defect (r b v : ℝ) :
    restrictFaces (-curl fine (electricField fine fineCoefficient (fineField r b v))) -
      (-curl coarse (electricField coarse coarseCoefficient coarseField)) = 0 := by
  rw [fine_rhs, coarse_electric, map_zero, neg_zero, sub_zero]
  funext q
  obtain ⟨i, j, k⟩ := q
  fin_cases k <;> norm_num [restrictFaces, parity, pairs, Fin.add_def] <;> constructor <;> ring

/-- Restriction of edge densities averages the two longitudinal children. -/
def restrictEdges (e : Density FineSite) : Density CoarseSite := fun q ↦
  let k : Fin 4 := ⟨2 * q.2.2.val, by omega⟩
  (((e (0, 0, k)).1 + (e (1, 0, k)).1) / 2,
    ((e (0, 0, k)).2.1 + (e (0, 1, k)).2.1) / 2,
    ((e (0, 0, k)).2.2 + (e (0, 0, k + 1)).2.2) / 2)

/-- The restricted fine EMF retains its harmonic vertical density. -/
theorem restricted_electric (r b v : ℝ) :
    restrictEdges (electricField fine fineCoefficient (fineField r b v)) =
      constant (0, 0, (2 * b + v) / 2) := by
  rw [fine_electric]
  funext q
  obtain ⟨i, j, k⟩ := q
  fin_cases k <;>
    norm_num [restrictEdges, constant, fineCoefficient, parity, blocks, pairs, Fin.add_def,
      Fin.sub_def] <;> (try simp) <;> ring

/-- The report's edge-based projected defect vanishes because the remaining
coarse edge field is harmonic. -/
theorem edge_projected_defect (r b v : ℝ) :
    -curl coarse (restrictEdges (electricField fine fineCoefficient (fineField r b v)) -
      electricField coarse coarseCoefficient (restrictFaces (fineField r b v))) = 0 := by
  rw [restrict_fineField, coarse_electric, sub_zero, restricted_electric, curl_constant, neg_zero]

/-- Twice the native guide wedge of the actual fine electric field. -/
theorem fine_guide_rate (r b v : ℝ) :
    2 * wedge fine (electricField fine fineCoefficient (fineField r b v)) (constant guide) =
      16 * (2 * b + v) := by
  rw [wedge_guide, fine_electric]
  simp [guide, dot, Grid.volume, fine, componentSums, Field.z, Fintype.sum_prod_type,
    Fin.sum_univ_succ, blocks, pairs]
  ring

private def frequency : ℝ := Real.sqrt 5

private theorem frequency_pos : 0 < frequency := Real.sqrt_pos.2 (by norm_num)
private theorem frequency_sq : frequency ^ 2 = 5 := Real.sq_sqrt (by norm_num)

private def rAmplitude (σ t : ℝ) : ℝ := -σ * Real.sin (frequency * t) / frequency
private def bAmplitude (σ t : ℝ) : ℝ := 2 * σ * (Real.cos (frequency * t) - 1) / 5
private def vAmplitude (σ t : ℝ) : ℝ := σ * (4 + Real.cos (frequency * t)) / 5

private theorem amplitude_mix (σ t : ℝ) :
    2 * bAmplitude σ t + vAmplitude σ t = σ * Real.cos (frequency * t) := by
  unfold bAmplitude vAmplitude
  ring

private theorem phase_sin_deriv (t : ℝ) :
    HasDerivAt (fun s ↦ Real.sin (frequency * s))
      (Real.cos (frequency * t) * frequency) t :=
  (Real.hasDerivAt_sin _).comp t (hasDerivAt_const_mul frequency)

private theorem phase_cos_deriv (t : ℝ) :
    HasDerivAt (fun s ↦ Real.cos (frequency * s))
      (-Real.sin (frequency * t) * frequency) t :=
  (Real.hasDerivAt_cos _).comp t (hasDerivAt_const_mul frequency)

private theorem r_derivative (σ t : ℝ) :
    HasDerivAt (rAmplitude σ) (-(2 * bAmplitude σ t + vAmplitude σ t)) t := by
  rw [amplitude_mix]
  refine (((phase_sin_deriv t).const_mul (-σ)).div_const frequency).congr_deriv ?_
  rw [← mul_assoc, mul_div_cancel_right₀ _ frequency_pos.ne', neg_mul]

private theorem b_derivative (σ t : ℝ) :
    HasDerivAt (bAmplitude σ) (2 * rAmplitude σ t) t := by
  refine ((((phase_cos_deriv t).sub_const 1).const_mul (2 * σ)).div_const 5).congr_deriv ?_
  unfold rAmplitude
  field_simp [frequency_pos.ne']
  nlinarith only [congrArg (fun x : ℝ ↦ σ * Real.sin (frequency * t) * x) frequency_sq]

private theorem v_derivative (σ t : ℝ) :
    HasDerivAt (vAmplitude σ) (rAmplitude σ t) t := by
  refine ((((phase_cos_deriv t).const_add 4).const_mul σ).div_const 5).congr_deriv ?_
  unfold rAmplitude
  field_simp [frequency_pos.ne']
  linear_combination (-σ * Real.sin (frequency * t)) * frequency_sq

/-- The two archived trajectories use `σ = 1` and `σ = -1`. -/
def finePath (σ t : ℝ) : Density FineSite :=
  fineField (rAmplitude σ t) (bAmplitude σ t) (vAmplitude σ t)

theorem fine_solves (σ t : ℝ) :
    HasDerivAt (finePath σ) (-curl fine (electricField fine fineCoefficient (finePath σ t))) t := by
  rw [finePath, fine_rhs]
  refine hasDerivAt_pi.mpr (fun q ↦ ?_)
  have hr := (r_derivative σ t).mul_const (pairs q.2.2)
  have hb := (hasDerivAt_const t (blocks q.2.2)).add ((b_derivative σ t).mul_const (pairs q.2.2))
  have hv := (hasDerivAt_const t (-2 * blocks q.2.2)).add ((v_derivative σ t).mul_const (pairs q.2.2))
  simpa only [finePath, fineField, Pi.add_apply, zero_add, mul_assoc] using
    hr.prodMk ((hb.add (hv.const_mul (parity q.1))).prodMk (hasDerivAt_const t (1 : ℝ)))

theorem coarse_solves (t : ℝ) :
    HasDerivAt (fun _ : ℝ ↦ coarseField)
      (-curl coarse (electricField coarse coarseCoefficient coarseField)) t := by
  rw [coarse_electric, map_zero, neg_zero]
  exact hasDerivAt_const t coarseField

/-- The full coarse observation consists of the restricted state and the
projected curl of the edge mismatch. -/
def coarseRecord (B : Density FineSite) : Density CoarseSite × Density CoarseSite :=
  (restrictFaces B, -curl coarse (restrictEdges (electricField fine fineCoefficient B) -
    electricField coarse coarseCoefficient (restrictFaces B)))

theorem paths_have_same_coarse_record (σ t : ℝ) :
    coarseRecord (finePath σ t) = (coarseField, 0) := by
  unfold coarseRecord finePath
  rw [edge_projected_defect, restrict_fineField]

def exchangeRate (σ t : ℝ) : ℝ :=
  2 * wedge fine (electricField fine fineCoefficient (finePath σ t)) (constant guide)

theorem exchange_rate_eq (σ t : ℝ) :
    exchangeRate σ t = 16 * σ * Real.cos (frequency * t) := by
  rw [exchangeRate, finePath, fine_guide_rate, amplitude_mix]
  ring

def exchange (σ T : ℝ) : ℝ := ∫ t in (0 : ℝ)..T, exchangeRate σ t

/-- Definite integral of the native rate. The stationary coarse rate is zero. -/
theorem fine_exchange (σ T : ℝ) :
    exchange σ T = 16 * σ * Real.sin (Real.sqrt 5 * T) / Real.sqrt 5 := by
  let primitive (t : ℝ) := 16 * σ * Real.sin (frequency * t) / frequency
  have hd (t : ℝ) : HasDerivAt primitive (exchangeRate σ t) t := by
    rw [exchange_rate_eq]
    refine (((phase_sin_deriv t).const_mul (16 * σ)).div_const frequency).congr_deriv ?_
    rw [← mul_assoc, mul_div_cancel_right₀ _ frequency_pos.ne']
  have hc : Continuous (exchangeRate σ) := by
    rw [show exchangeRate σ = (fun t ↦ 16 * σ * Real.cos (frequency * t)) from
      funext (exchange_rate_eq σ)]
    fun_prop
  rw [exchange, intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ ↦ hd t) (hc.intervalIntegrable 0 T)]
  simp [primitive, frequency]

private def sineTerm (n : ℕ) : ℝ := 5 ^ n / ↑(2 * n + 1).factorial

private theorem sineTerm_antitone : Antitone sineTerm := by
  apply antitone_nat_of_succ_le
  intro n
  have hi : 2 * (n + 1) + 1 = 2 * n + 1 + 1 + 1 := by omega
  unfold sineTerm
  rw [hi, Nat.factorial_succ, Nat.factorial_succ, Nat.cast_mul, Nat.cast_mul, pow_succ]
  have h₁ : (2 : ℝ) ≤ ↑(2 * n + 1 + 1 : ℕ) := by exact_mod_cast (show 2 ≤ 2*n+1+1 by omega)
  have h₂ : (3 : ℝ) ≤ ↑(2 * n + 1 + 1 + 1 : ℕ) := by
    exact_mod_cast (show 3 ≤ 2*n+1+1+1 by omega)
  have hprod : (5 : ℝ) ≤ ↑(2 * n + 1 + 1 + 1 : ℕ) * ↑(2 * n + 1 + 1 : ℕ) := by
    nlinarith [mul_nonneg (sub_nonneg.mpr h₁) (sub_nonneg.mpr h₂)]
  apply (div_le_div_iff₀ (by positivity) (by positivity)).2
  calc
    (5 : ℝ)^n * 5 * ↑(2 * n + 1).factorial = ((5 : ℝ)^n * ↑(2 * n + 1).factorial) * 5 := by ring
    _ ≤ ((5 : ℝ)^n * ↑(2 * n + 1).factorial) *
        (↑(2 * n + 1 + 1 + 1 : ℕ) * ↑(2 * n + 1 + 1 : ℕ)) :=
      mul_le_mul_of_nonneg_left hprod (by positivity)
    _ = _ := by
      push_cast
      ring

private theorem sineSeries :
    HasSum (fun n ↦ (-1 : ℝ) ^ n * sineTerm n) (Real.sin frequency / frequency) := by
  have hterm : (fun n : ℕ ↦ (-1 : ℝ) ^ n * frequency ^ (2 * n + 1) /
      ↑(2 * n + 1).factorial / frequency) = (fun n ↦ (-1 : ℝ) ^ n * sineTerm n) := by
    funext n
    rw [pow_succ frequency, pow_mul, frequency_sq]
    unfold sineTerm
    field_simp [frequency_pos.ne']
  rw [← hterm]
  exact (Real.hasSum_sin frequency).div_const frequency

/-- Rational bounds from consecutive partial sums of the alternating sine series. -/
theorem rational_exchange_control : (56295185 : ℝ) / 10000000 < exchange 1 1 ∧
    exchange 1 1 < (56295186 : ℝ) / 10000000 := by
  have hlow := sineTerm_antitone.alternating_series_le_tendsto sineSeries.tendsto_sum_nat 4
  have hhigh := sineTerm_antitone.tendsto_le_alternating_series sineSeries.tendsto_sum_nat 4
  norm_num [Finset.sum_range_succ, sineTerm, Nat.factorial] at hlow hhigh
  rw [fine_exchange]
  change (56295185 : ℝ) / 10000000 < 16 * 1 * Real.sin (frequency * 1) / frequency ∧
    16 * 1 * Real.sin (frequency * 1) / frequency < (56295186 : ℝ) / 10000000
  simp only [mul_one, mul_div_assoc]
  constructor <;> linarith

theorem opposite_exchanges (T : ℝ) : exchange (-1) T = -exchange 1 T := by
  rw [fine_exchange, fine_exchange]
  ring

/-- One prediction based on the shared record must miss at least one branch
when the allowed error is smaller than the positive exchange. -/
theorem common_prediction_lower_bound (prediction τ : ℝ) (ht : τ < exchange 1 1) :
    τ < |exchange 1 1 - prediction| ∨ τ < |exchange (-1) 1 - prediction| := by
  rw [opposite_exchanges]
  by_contra! h
  have hpos := (abs_le.mp h.1).2
  have hneg := (abs_le.mp h.2).1
  linarith

private def blockPrimitive : Fin 4 → ℝ := ![0, 1, 2, 1]
private def pairPrimitive : Fin 4 → ℝ := ![0, 1, 0, -1]

/-- Periodic edge potential of the zero-cut fine fluctuation. -/
def finePotential (r b v : ℝ) : Density FineSite := fun q ↦
  let k := q.2.2
  (blockPrimitive k + b * pairPrimitive k, -r * pairPrimitive k,
    parity q.1 * (-2 * blocks k + v * pairs k) / 2)

theorem fine_exact (r b v : ℝ) :
    totalField fine guide (finePotential r b v) = fineField r b v := by
  funext q
  obtain ⟨i, j, k⟩ := q
  fin_cases i <;> fin_cases k <;>
    norm_num [totalField, curl, fine, cartesian, finePotential, fineField, constant, guide,
      Field.ofComponents, Field.x, Field.y, Field.z, pairs, blocks, parity, blockPrimitive,
      pairPrimitive, Fin.add_def] <;> ring

def coarsePotential : Density CoarseSite := fun q ↦
  ((![0, 2] : Fin 2 → ℝ) q.2.2, 0, 0)

theorem coarse_exact : totalField coarse guide coarsePotential = coarseField := by
  funext q
  obtain ⟨i, j, k⟩ := q
  fin_cases k <;> norm_num [totalField, curl, coarse, cartesian, coarsePotential, coarseField,
    constant, guide, Field.ofComponents, Field.x, Field.y, Field.z, parity, Fin.add_def]

private theorem fine_energy (r b v : ℝ) :
    energy fine (fineField r b v) = 8 * (6 + r ^ 2 + b ^ 2 + v ^ 2) := by
  norm_num [energy, metricPair, Grid.volume, fine, HallAdjoint.Periodic.pair, dot,
    fineField, Fintype.sum_prod_type, Fin.sum_univ_succ, pairs, blocks, parity]
  ring

def trueCurrentSq {Site : Type*} [Fintype Site] (grid : Grid Site) (B : Density Site) : ℝ :=
  metricPair grid (current grid B) (current grid B)

private theorem fine_current_sq (r b v : ℝ) :
    trueCurrentSq fine (fineField r b v) =
      32 * (5 + r ^ 2 + b ^ 2 + v ^ 2) + 64 * (4 + v ^ 2) := by
  norm_num [trueCurrentSq, metricPair, Grid.volume, fine, HallAdjoint.Periodic.pair, dot,
    current, cartesian, fineField, Field.ofComponents, Field.x, Field.y, Field.z, Fintype.sum_prod_type,
    Fin.sum_univ_succ, pairs, blocks, parity, Fin.sub_def]
  ring

theorem coarse_current_sq : trueCurrentSq coarse coarseField = 16 := by
  norm_num [trueCurrentSq, metricPair, Grid.volume, coarse, HallAdjoint.Periodic.pair, dot,
    current, cartesian, coarseField, Field.ofComponents, Field.x, Field.y, Field.z,
    Fintype.sum_prod_type, Fin.sum_univ_succ, parity, Fin.sub_def]

/-- Native fluctuation helicity of the exact periodic edge potential. -/
theorem fine_helicity (r b v : ℝ) : helicity fine (finePotential r b v) = -16 * r := by
  have hcurl : curl fine (finePotential r b v) = fineField r b v - constant guide :=
    (eq_sub_iff_add_eq).2 (fine_exact r b v)
  rw [helicity, hcurl]
  norm_num [wedge, metricPair, Grid.volume, fine, HallAdjoint.Periodic.pair, dot,
    gatherEdges, gatherFaces, cartesian, Module.End.mul_apply, finePotential, fineField,
    constant, guide, Field.ofComponents, Field.x, Field.y, Field.z, Fintype.sum_prod_type,
    Fin.sum_univ_succ, pairs, blocks, parity, blockPrimitive, pairPrimitive, Fin.add_def]
  ring

private theorem amplitude_norm_sq (σ t : ℝ) :
    rAmplitude σ t ^ 2 + bAmplitude σ t ^ 2 + vAmplitude σ t ^ 2 = σ ^ 2 := by
  calc
    _ = σ ^ 2 * ((Real.sin (frequency * t) ^ 2 + Real.cos (frequency * t) ^ 2 + 4) / 5) := by
      unfold rAmplitude bAmplitude vAmplitude
      rw [div_pow, frequency_sq]
      ring
    _ = _ := by rw [Real.sin_sq_add_cos_sq]; ring

theorem fine_start (σ : ℝ) : finePath σ 0 = fineField 0 0 σ := by
  norm_num [finePath, rAmplitude, bAmplitude, vAmplitude]

def finePathPotential (σ t : ℝ) : Density FineSite :=
  finePotential (rAmplitude σ t) (bAmplitude σ t) (vAmplitude σ t)

theorem fine_path_exact (σ t : ℝ) :
    totalField fine guide (finePathPotential σ t) = finePath σ t :=
  fine_exact _ _ _

theorem fine_path_helicity (σ T : ℝ) :
    helicity fine (finePathPotential σ T) = exchange σ T := by
  rw [finePathPotential, fine_helicity, fine_exchange]
  unfold rAmplitude frequency
  ring

theorem fine_start_helicity (σ : ℝ) : helicity fine (finePathPotential σ 0) = 0 := by
  rw [fine_path_helicity, fine_exchange]
  simp

theorem coarse_helicity : helicity coarse coarsePotential = 0 := by
  have hcurl : curl coarse coarsePotential = coarseField - constant guide :=
    (eq_sub_iff_add_eq).2 coarse_exact
  rw [helicity, hcurl]
  norm_num [wedge, metricPair, Grid.volume, coarse, HallAdjoint.Periodic.pair, dot,
    gatherEdges, gatherFaces, cartesian, Module.End.mul_apply, coarsePotential, coarseField,
    constant, guide, Field.ofComponents, Field.x, Field.y, Field.z, Fintype.sum_prod_type,
    Fin.sum_univ_succ, parity, Fin.add_def]

/-- The admitted energy and true (ungathered) edge-current bounds hold at
every time for each sign. The current bound is stronger than 24 squared. -/
theorem fine_path_caps (σ t : ℝ) (hσ : σ ^ 2 = 1) :
    energy fine (finePath σ t) = 56 ∧ trueCurrentSq fine (finePath σ t) ≤ 512 := by
  have hn := (amplitude_norm_sq σ t).trans hσ
  unfold finePath
  rw [fine_energy, fine_current_sq]
  constructor
  · linarith
  · nlinarith [sq_nonneg (rAmplitude σ t), sq_nonneg (bAmplitude σ t)]

/-- Both exact paths meet the same coarse observation and admitted caps, yet
one shared terminal prediction must miss when its radius is too small. -/
theorem signed_terminal_indistinguishability (prediction τ : ℝ) (hτ : τ < exchange 1 1) :
    (∀ t : ℝ, coarseRecord (finePath 1 t) = coarseRecord (finePath (-1) t) ∧
      (energy fine (finePath 1 t) = 56 ∧ trueCurrentSq fine (finePath 1 t) ≤ 512) ∧
      (energy fine (finePath (-1) t) = 56 ∧ trueCurrentSq fine (finePath (-1) t) ≤ 512)) ∧
    trueCurrentSq coarse coarseField = 16 ∧
    helicity fine (finePathPotential 1 0) = 0 ∧ helicity fine (finePathPotential (-1) 0) = 0 ∧
    exchange (-1) 1 = -exchange 1 1 ∧
    (τ < |exchange 1 1 - prediction| ∨ τ < |exchange (-1) 1 - prediction|) := by
  refine ⟨fun t ↦ ?_, coarse_current_sq, fine_start_helicity 1, fine_start_helicity (-1),
    opposite_exchanges 1, common_prediction_lower_bound prediction τ hτ⟩
  exact ⟨(paths_have_same_coarse_record 1 t).trans
      (paths_have_same_coarse_record (-1) t).symm,
    fine_path_caps 1 t (by norm_num), fine_path_caps (-1) t (by norm_num)⟩

/-- info: 'Mhd.HallTerminalFixedGrid.signed_terminal_indistinguishability' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms signed_terminal_indistinguishability

/-- info: 'Mhd.HallTerminalFixedGrid.fine_cell_sample' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms fine_cell_sample

/-- info: 'Mhd.HallTerminalFixedGrid.fine_rhs' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms fine_rhs

/-- info: 'Mhd.HallTerminalFixedGrid.edge_projected_defect' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms edge_projected_defect

/-- info: 'Mhd.HallTerminalFixedGrid.fine_solves' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms fine_solves

/-- info: 'Mhd.HallTerminalFixedGrid.paths_have_same_coarse_record' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms paths_have_same_coarse_record

/-- info: 'Mhd.HallTerminalFixedGrid.fine_exchange' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms fine_exchange

/-- info: 'Mhd.HallTerminalFixedGrid.rational_exchange_control' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms rational_exchange_control

/-- info: 'Mhd.HallTerminalFixedGrid.common_prediction_lower_bound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms common_prediction_lower_bound

/-- info: 'Mhd.HallTerminalFixedGrid.fine_path_exact' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms fine_path_exact

/-- info: 'Mhd.HallTerminalFixedGrid.fine_path_helicity' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms fine_path_helicity

/-- info: 'Mhd.HallTerminalFixedGrid.fine_path_caps' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms fine_path_caps

/-- info: 'Mhd.HallTerminalFixedGrid.coarse_current_sq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms coarse_current_sq

end
end Mhd.HallTerminalFixedGrid

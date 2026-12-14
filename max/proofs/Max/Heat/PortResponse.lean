import Max.Heat.SteadyHeat
import Mathlib.Algebra.Order.Ring.Abs
import Mathlib.Tactic.Ring

/-!
# Reusable response bounds for exact ideal-port loads

Each column carries a trial potential and an exactly equilibrated residual current.
The heat of their signed current combination is the directional Gram bound, so
dependent columns and cancellation require no rank assumption. The operator excludes
the affine voltage offset. A cached base heat uses the original offset and zero ports.
-/

namespace Max.CurrentCertificate

set_option autoImplicit false
open scoped BigOperators

private theorem finiteSum_eq_finset_sum {n : Nat} (f : Fin n → Rat) :
    finiteSum f = ∑ i, f i := List.sum_ofFn

namespace Circuit

variable {cells electrodes faces : Nat} (c : Circuit cells electrodes faces)

/-- The reusable identity retains oriented faces, electrode anchors and conductances. -/
def responseOperator : Circuit cells electrodes faces :=
  { c with electrodePotential := 0, motionalVoltage := 0, portInflow := 0 }

/-- The homogeneous voltage problem with the specified ideal-port load. -/
def portOnly (q : Fin cells → Rat) : Circuit cells electrodes faces :=
  { c.responseOperator with portInflow := q }

/-- The same affine circuit at zero ideal-port load. -/
def zeroPortBase : Circuit cells electrodes faces := { c with portInflow := 0 }

/-- The face current from a free-potential increment, with no affine term. -/
def gradientCurrent (p : Fin cells → Rat) (e : Fin faces) : Rat :=
  c.conductance e * c.gradient p e

/-- Free-cell Laplacian acting on all original cell rows. -/
def portLaplacian (p : Fin cells → Rat) : Fin cells → Rat :=
  c.outflow (c.gradientCurrent p)

/-- With the affine voltage data removed, the replay is a gradient current. -/
theorem portOnly_replay (q p : Fin cells → Rat) :
    (c.portOnly q).replay p = c.gradientCurrent p := by
  have offsetZero (e : Fin faces) : (c.portOnly q).offset e = 0 := by
    unfold offset
    simp only [portOnly, responseOperator]
    cases ht : c.tail e <;> cases hh : c.head e <;>
      change (0 : Rat) + (0 - 0) = 0 <;> decide +kernel
  funext e
  rw [replay, offsetZero, add_zero]
  rfl

private theorem gradientCurrent_zero : c.gradientCurrent 0 = 0 := by
  funext e
  have h := c.replay_sub 0 0 e
  change c.conductance e * c.gradient (fun _ => 0) e = 0
  simpa only [sub_self, Pi.zero_apply, gradientCurrent] using h.symm

private theorem outflow_add_current (f g : Fin faces → Rat) :
    c.outflow (f + g) = c.outflow f + c.outflow g := by
  funext v
  simp [outflow, finiteSum_eq_finset_sum, mul_add, Finset.sum_add_distrib]

/-- The free-cell outflow of a current difference is the difference of outflows. -/
theorem outflow_sub_current (f g : Fin faces → Rat) :
    c.outflow (f - g) = c.outflow f - c.outflow g := by
  funext v
  simp [outflow, finiteSum_eq_finset_sum, mul_sub, Finset.sum_sub_distrib]

/-- Resistance pairing with a gradient current equals its potential paired with cell outflow. -/
theorem gradientCurrent_pair (p : Fin cells → Rat) (f : Fin faces → Rat) :
    c.weightedInner (c.gradientCurrent p) f = finiteSum (fun v => p v * c.outflow f v) := by
  rw [← c.green p f]
  apply congrArg finiteSum
  funext e
  change (c.conductance e * c.gradient p e) * f e / c.conductance e = _
  rw [mul_comm (c.conductance e), mul_assoc, mul_comm (c.conductance e), ← mul_assoc,
    mul_div_cancel_right₀ _ (ne_of_gt (c.conductance_pos e))]

private theorem weightedInner_self_eq_heat (f : Fin faces → Rat) :
    c.weightedInner f f = c.heat f := by
  apply congrArg finiteSum
  funext e
  change f e * f e / c.conductance e = f e ^ 2 / c.conductance e
  rw [pow_two]

/-- Resistance-weighted pairing distributes over a sum in the second argument. -/
theorem weightedInner_add_right (f g k : Fin faces → Rat) :
    c.weightedInner f (g + k) = c.weightedInner f g + c.weightedInner f k := by
  simp [weightedInner, finiteSum_eq_finset_sum, mul_add, add_div, Finset.sum_add_distrib]

/-- Resistance-weighted pairing is symmetric. -/
theorem weightedInner_comm (f g : Fin faces → Rat) :
    c.weightedInner f g = c.weightedInner g f := by
  apply congrArg finiteSum
  funext e
  rw [mul_comm (f e) (g e)]

/-- Resistance-weighted Cauchy–Schwarz, including zero currents and empty face lists. -/
theorem weightedInner_sq_le_heat_mul (f g : Fin faces → Rat) :
    c.weightedInner f g ^ 2 ≤ c.heat f * c.heat g := by
  simp only [weightedInner, heat, finiteSum_eq_finset_sum]
  refine Finset.sum_sq_le_sum_mul_sum_of_sq_le_mul _
    (fun e _ => c.faceHeat_nonneg f e) (fun e _ => c.faceHeat_nonneg g e) (fun e _ => le_of_eq ?_)
  simp only [faceHeat, div_eq_mul_inv]
  ring

/-- The heat of a sum of currents includes their signed resistance cross term. -/
theorem heat_add_current (f g : Fin faces → Rat) :
    c.heat (f + g) = c.heat f + c.heat g + 2 * c.weightedInner f g := by
  simp only [heat, faceHeat, weightedInner, Pi.add_apply, finiteSum_eq_finset_sum,
    Finset.mul_sum, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro e _
  rw [div_eq_mul_inv, div_eq_mul_inv, div_eq_mul_inv, div_eq_mul_inv]
  ring

/-- Reversing the currents preserves total heat. -/
theorem heat_neg_current (f : Fin faces → Rat) : c.heat (fun e => -f e) = c.heat f := by
  apply congrArg finiteSum
  funext e
  change (-f e) ^ 2 / c.conductance e = f e ^ 2 / c.conductance e
  rw [neg_sq]

/-- The variational lower response for one trial potential and one exact load. -/
def portResponseLower (q p : Fin cells → Rat) : Rat :=
  2 * finiteSum (fun v => p v * q v) - c.heat (c.gradientCurrent p)

private theorem portFlow_heat_eq (q p : Fin cells → Rat) (f : Fin faces → Rat)
    (hf : c.outflow f = q) :
    c.heat f = c.portResponseLower q p + c.heat (f - c.gradientCurrent p) := by
  have hEnergy : c.heat (c.gradientCurrent p) =
      finiteSum (fun v => p v * c.portLaplacian p v) :=
    (c.weightedInner_self_eq_heat _).symm.trans (c.gradientCurrent_pair _ _)
  have hPair : c.weightedInner (c.gradientCurrent p) (f - c.gradientCurrent p) =
      finiteSum (fun v => p v * q v) - c.heat (c.gradientCurrent p) := by
    rw [c.gradientCurrent_pair, c.outflow_sub_current, hf, hEnergy]
    simp [portLaplacian, finiteSum_eq_finset_sum, mul_sub, Finset.sum_sub_distrib]
  have h := c.heat_add_current (c.gradientCurrent p) (f - c.gradientCurrent p)
  rw [add_sub_cancel, hPair] at h
  unfold portResponseLower
  convert h using 1
  ring

/-- For a steady base and a steady homogeneous port solve, the heats add.
The base circuit keeps the physical affine offset. -/
theorem steadyHeat_split {pBase pPort : Fin cells → Rat}
    (hBase : c.zeroPortBase.Steady pBase) (hPort : (c.portOnly c.portInflow).Steady pPort) :
    c.IsSteadyHeat (c.zeroPortBase.heat (c.zeroPortBase.replay pBase) +
      c.heat (c.gradientCurrent pPort)) := by
  have hBaseOut : c.outflow (c.replay pBase) = 0 := funext hBase
  have hPortOut : c.outflow (c.gradientCurrent pPort) = c.portInflow := by
    rw [← c.portOnly_replay c.portInflow pPort]
    exact funext hPort
  have hReplay : c.replay (pBase + pPort) = c.gradientCurrent pPort + c.replay pBase := by
    have hp : (fun v => (pBase + pPort) v - pBase v) = pPort := by
      funext v
      simp
    funext e
    have h := c.replay_sub (pBase + pPort) pBase e
    rw [hp] at h
    exact sub_eq_iff_eq_add.mp h
  refine ⟨pBase + pPort, ?_, ?_⟩
  · have h := congrFun (c.outflow_add_current (c.gradientCurrent pPort) (c.replay pBase))
    intro v
    simpa only [hReplay, hPortOut, hBaseOut, Pi.add_apply, Pi.zero_apply, add_zero] using h v
  · rw [hReplay, c.heat_add_current, c.gradientCurrent_pair, hBaseOut]
    simp only [Pi.zero_apply, mul_zero, finiteSum_eq_finset_sum, Finset.sum_const_zero, add_zero]
    exact add_comm _ _

end Circuit

/-- Proposed exact data for a family of port loads, indexed by its supplied columns. -/
structure PortResponseData (cells faces columns : Nat) where
  pattern : Fin columns → Fin cells → Rat
  trial : Fin columns → Fin cells → Rat
  residualFlow : Fin columns → Fin faces → Rat

namespace PortResponseData

variable {cells electrodes faces columns : Nat}
variable (d : PortResponseData cells faces columns) (c : Circuit cells electrodes faces)

private def combine {n : Nat} (values : Fin columns → Fin n → Rat)
    (θ : Fin columns → Rat) (v : Fin n) : Rat :=
  finiteSum (fun j => θ j * values j v)

/-- The exact represented load for the supplied signed amplitudes. -/
def load (θ : Fin columns → Rat) : Fin cells → Rat := combine d.pattern θ

/-- The trial potential for one direction in the supplied load coordinates. -/
def trialPotential (θ : Fin columns → Rat) : Fin cells → Rat := combine d.trial θ

/-- Combine dual residual currents before forming their heat to retain cross terms. -/
def combinedResidual (θ : Fin columns → Rat) : Fin faces → Rat := combine d.residualFlow θ

/-- Each residual column balances against the operator on every original cell row. -/
def Valid : Prop := ∀ j v,
  c.responseOperator.outflow (d.residualFlow j) v =
    d.pattern j v - c.responseOperator.portLaplacian (d.trial j) v

/-- Exact finite validation of the reusable evidence. -/
def check : Bool :=
  (List.ofFn (fun j : Fin columns => j)).all fun j =>
    (List.ofFn (fun v : Fin cells => v)).all fun v =>
      decide (c.responseOperator.outflow (d.residualFlow j) v =
        d.pattern j v - c.responseOperator.portLaplacian (d.trial j) v)

theorem check_iff : d.check c = true ↔ d.Valid c := by
  simp [check, Valid, List.mem_ofFn]

/-- An unchanged exact operator retains validity across affine-offset and load changes. -/
theorem valid_iff_of_sameOperator {other : Circuit cells electrodes faces}
    (h : c.responseOperator = other.responseOperator) : d.Valid c ↔ d.Valid other := by
  simp only [Valid, h]

/-- The directional variational lower bound `θᵀS₀θ`. -/
def lower (θ : Fin columns → Rat) : Rat :=
  c.responseOperator.portResponseLower (d.load θ) (d.trialPotential θ)

/-- The directional quadratic form `θᵀKᵀRKθ`, computed with signed cross terms. -/
def gap (θ : Fin columns → Rat) : Rat := c.responseOperator.heat (d.combinedResidual θ)

private theorem outflow_combine (values : Fin columns → Fin faces → Rat)
    (θ : Fin columns → Rat) (v : Fin cells) :
    c.outflow (combine values θ) v = combine (fun j => c.outflow (values j)) θ v := by
  simp only [Circuit.outflow, combine, finiteSum_eq_finset_sum, Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro j _
  apply Finset.sum_congr rfl
  intro e _
  ring

private theorem gradientCurrent_combine (values : Fin columns → Fin cells → Rat)
    (θ : Fin columns → Rat) :
    c.gradientCurrent (combine values θ) = combine (fun j => c.gradientCurrent (values j)) θ := by
  funext e
  simp only [Circuit.gradientCurrent, c.gradient_eq_incidence_sum, combine,
    finiteSum_eq_finset_sum, Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro j _
  apply Finset.sum_congr rfl
  intro v _
  ring

private theorem combinedResidual_outflow (h : d.Valid c) (θ : Fin columns → Rat) :
    c.outflow (d.combinedResidual θ) = d.load θ - c.portLaplacian (d.trialPotential θ) := by
  funext v
  change c.outflow (combine d.residualFlow θ) v =
    combine d.pattern θ v - c.outflow (c.gradientCurrent (combine d.trial θ)) v
  rw [gradientCurrent_combine c, outflow_combine c, outflow_combine c]
  have hCol (j : Fin columns) : c.outflow (d.residualFlow j) v =
      d.pattern j v - c.outflow (c.gradientCurrent (d.trial j)) v := h j v
  simp only [combine, hCol, finiteSum_eq_finset_sum, mul_sub, Finset.sum_sub_distrib]

private theorem portFlow_feasible (h : d.Valid c) (θ : Fin columns → Rat) :
    (c.portOnly (d.load θ)).Feasible
      (c.gradientCurrent (d.trialPotential θ) + d.combinedResidual θ) := by
  have hOut := c.outflow_add_current (c.gradientCurrent (d.trialPotential θ)) (d.combinedResidual θ)
  rw [d.combinedResidual_outflow c h θ] at hOut
  intro v
  change c.outflow _ v = d.load θ v
  simpa only [Circuit.portLaplacian, add_sub_cancel] using congrFun hOut v

/-- The directional response sandwich holds for every signed amplitude vector.
The upper gap is the full witness Gram in that direction. -/
theorem responseBounds (h : d.Valid c) (θ : Fin columns → Rat) :
    ∃ p, (c.portOnly (d.load θ)).Steady p ∧
      max 0 (d.lower c θ) ≤ c.heat (c.gradientCurrent p) ∧
      c.heat (c.gradientCurrent p) ≤ d.lower c θ + d.gap c θ := by
  let q := d.load θ
  let y := d.trialPotential θ
  let f := c.gradientCurrent y + d.combinedResidual θ
  have hf : (c.portOnly q).Feasible f := d.portFlow_feasible c h θ
  obtain ⟨p, hp⟩ := (c.portOnly q).steady_exists_of_feasible hf
  have hOut : c.outflow (c.gradientCurrent p) = q := by
    rw [← c.portOnly_replay q p]
    exact funext hp
  have hLower := c.portFlow_heat_eq q y (c.gradientCurrent p) hOut
  have hUse := (c.portOnly q).currentError_le_gap (p := 0) hp hf
  simp only [Circuit.currentErrorSq, Circuit.gap, c.portOnly_replay, c.gradientCurrent_zero,
    Pi.zero_apply] at hUse
  change c.heat (fun e => 0 - c.gradientCurrent p e) ≤ c.heat (fun e => 0 - f e) at hUse
  simp only [zero_sub, c.heat_neg_current] at hUse
  have hUpper := c.portFlow_heat_eq q y f (funext hf)
  have hDiff : f - c.gradientCurrent y = d.combinedResidual θ := by
    simp only [f, add_sub_cancel_left]
  rw [hDiff] at hUpper
  have hNonneg := c.heat_nonneg (c.gradientCurrent p - c.gradientCurrent y)
  change c.heat (c.gradientCurrent p) = d.lower c θ + _ at hLower
  change c.heat f = d.lower c θ + d.gap c θ at hUpper
  refine ⟨p, hp, max_le (c.heat_nonneg _) ?_,
    (show c.heat (c.gradientCurrent p) ≤ c.heat f from hUse).trans_eq hUpper⟩
  rw [hLower]
  exact le_add_of_nonneg_right hNonneg

/-- Add an enclosure of the unchanged affine base to the reusable response bound.
The load must match on every original row, and any two exact steady heats agree. -/
theorem steadyHeatEnclosure (h : d.Valid c) (θ : Fin columns → Rat)
    (hLoad : d.load θ = c.portInflow) {base baseLower baseUpper : Rat}
    (hBase : c.zeroPortBase.IsSteadyHeat base) (hLower : baseLower ≤ base) (hUpper : base ≤ baseUpper) :
    ∃! H : Rat, c.IsSteadyHeat H ∧ baseLower + max 0 (d.lower c θ) ≤ H ∧
      H ≤ baseUpper + (d.lower c θ + d.gap c θ) := by
  obtain ⟨pBase, hpBase, hBaseHeat⟩ := hBase
  obtain ⟨pPort, hpPort, hPortLower, hPortUpper⟩ := d.responseBounds c h θ
  rw [hLoad] at hpPort
  have hHeat := c.steadyHeat_split hpBase hpPort
  rw [hBaseHeat] at hHeat
  exact ⟨_, ⟨hHeat, add_le_add hLower hPortLower, add_le_add hUpper hPortUpper⟩,
    fun _ hOther => c.isSteadyHeat_unique hOther.1 hHeat⟩

/-- Exact replay heat corrected by the trial port potential paired with the primal residual. -/
def correctedCenter (θ : Fin columns → Rat) (p : Fin cells → Rat) : Rat :=
  c.heat (c.replay p) + 2 * finiteSum (fun v =>
    d.trialPotential θ v * (c.portInflow v - c.outflow (c.replay p) v))

/-- The same joint witness bounds the missing signed correction. The rational radius
may be rounded outward before being supplied to this theorem. -/
theorem correctedHeatEnclosure (h : d.Valid c) (θ : Fin columns → Rat)
    (hLoad : d.load θ = c.portInflow) {p : Fin cells → Rat} {f : Fin faces → Rat} {U radius : Rat}
    (hf : c.Feasible f) (hU : c.gap p f ≤ U) (hNonneg : 0 ≤ radius)
    (hRadius : U * d.gap c θ ≤ radius ^ 2) :
    ∃! H : Rat, c.IsSteadyHeat H ∧ max 0 (d.correctedCenter c θ p - U - 2 * radius) ≤ H ∧
      H ≤ d.correctedCenter c θ p + 2 * radius := by
  obtain ⟨pStar, hStar⟩ := c.steady_exists_of_feasible hf
  let j := c.gradientCurrent (pStar - p)
  let z := d.trialPotential θ
  let k := d.combinedResidual θ
  have hStarOut : c.outflow (c.replay pStar) = c.portInflow := funext hStar
  have hDiff : c.replay pStar - c.replay p = j := funext (c.replay_sub pStar p)
  have hOut : c.outflow j = c.portInflow - c.outflow (c.replay p) := by
    rw [← hDiff, c.outflow_sub_current, hStarOut]
  have hPort : c.outflow (c.gradientCurrent z + k) = c.portInflow :=
    (funext (d.portFlow_feasible c h θ)).trans hLoad
  have hPair : c.portWork (pStar - p) = c.weightedInner j k +
      finiteSum (fun v => z v * (c.portInflow v - c.outflow (c.replay p) v)) := by
    calc
      _ = c.weightedInner j (c.gradientCurrent z + k) := by
        change _ = c.weightedInner (c.gradientCurrent (pStar - p)) _
        rw [c.gradientCurrent_pair, hPort]
        rfl
      _ = _ := by
        rw [c.weightedInner_add_right, c.weightedInner_comm j (c.gradientCurrent z),
          c.gradientCurrent_pair, hOut, add_comm]
        rfl
  have hSign : c.portWork (fun v => p v - pStar v) = - c.portWork (pStar - p) := by
    simp only [Circuit.portWork, finiteSum_eq_finset_sum, ← Finset.sum_neg_distrib]
    apply Finset.sum_congr rfl
    intro v _
    simp only [Pi.sub_apply]
    ring
  have hError : c.currentErrorSq p pStar = c.heat j := by
    have hReverse : (fun e => c.replay p e - c.replay pStar e) = fun e => -j e := by
      funext e
      rw [← congrFun hDiff e]
      exact (neg_sub _ _).symm
    simp only [Circuit.currentErrorSq, hReverse, c.heat_neg_current]
  have hEnergy := (c.currentError_le_gap (p := p) hStar hf).trans hU
  rw [hError] at hEnergy
  have hGapNonneg : 0 ≤ d.gap c θ := c.heat_nonneg k
  have hSquare := (c.weightedInner_sq_le_heat_mul j k).trans
    ((mul_le_mul_of_nonneg_right hEnergy hGapNonneg).trans hRadius)
  have ⟨hLow, hHigh⟩ := abs_le_of_sq_le_sq' hSquare hNonneg
  have hBias := c.heatBias (p := p) hStar
  rw [hSign, hPair, hError] at hBias
  have hEq : c.heat (c.replay pStar) = d.correctedCenter c θ p - c.heat j + 2 * c.weightedInner j k := by
    unfold correctedCenter
    dsimp only [z] at hBias
    grind
  have hHeat : c.IsSteadyHeat (c.heat (c.replay pStar)) := ⟨pStar, hStar, rfl⟩
  have hErrNonneg := c.heat_nonneg j
  refine ⟨_, ⟨hHeat, max_le (c.heat_nonneg _) ?_, ?_⟩, fun _ hOther => c.isSteadyHeat_unique hOther.1 hHeat⟩
  · rw [hEq]
    grind
  · rw [hEq]
    grind

end PortResponseData

namespace Examples

private theorem exactHeat_of_check {cells electrodes faces : Nat}
    {c : Circuit cells electrodes faces} {p : Fin cells → Rat} {H : Rat}
    (hCheck : c.checkFeasible (c.replay p) = true) (hHeat : c.heat (c.replay p) = H) :
    c.IsSteadyHeat H :=
  ⟨p, (c.checkFeasible_iff _).mp hCheck, hHeat⟩

private theorem exactHeat_of_response {cells electrodes faces columns : Nat}
    {c : Circuit cells electrodes faces} {d : PortResponseData cells faces columns}
    {θ : Fin columns → Rat} {base : Rat} (hValid : d.Valid c) (hLoad : d.load θ = c.portInflow)
    (hBase : c.zeroPortBase.IsSteadyHeat base) (hLower : 0 ≤ d.lower c θ) (hGap : d.gap c θ = 0) :
    c.IsSteadyHeat (base + d.lower c θ) := by
  obtain ⟨H, ⟨hH, hLow, hHigh⟩, _⟩ :=
    d.steadyHeatEnclosure c hValid θ hLoad hBase le_rfl le_rfl
  rw [max_eq_right hLower] at hLow
  rw [hGap, add_zero] at hHigh
  rwa [le_antisymm hHigh hLow] at hH

private def balancedPair (a : Rat) (v : Fin 2) : Rat := if v = 0 then a else -a

private def pinnedPair (a : Rat) (v : Fin 2) : Rat := if v = 0 then a else 0

private def resistor (g : Rat) (hg : 0 < g) (a : Rat) : Circuit 2 0 1 where
  tail := fun _ => .cell 0
  head := fun _ => .cell 1
  conductance := fun _ => g
  conductance_pos := fun _ => hg
  electrodePotential := 0
  motionalVoltage := 0
  portInflow := balancedPair a

private def unitResistor : Circuit 2 0 1 := resistor 1 (by decide +kernel) 1
private def changedResistor : Circuit 2 0 1 := resistor 2 (by decide +kernel) 1

private def exactResistorData : PortResponseData 2 1 1 where
  pattern := fun _ => balancedPair 1
  trial := fun _ => pinnedPair 1
  residualFlow := 0

/-- The old 1 W response is exact on the 1 S edge. On the 2 S edge its old zero-residual
column fails validation and the true heat is 1/2 W. -/
theorem staleConductance_rejectsResponse :
    exactResistorData.check unitResistor = true ∧ exactResistorData.check changedResistor = false ∧
      unitResistor.IsSteadyHeat 1 ∧ changedResistor.IsSteadyHeat (1 / 2) ∧
      ¬ changedResistor.IsSteadyHeat 1 := by
  have hCheck : exactResistorData.check unitResistor = true := by decide +kernel
  have hLoad : exactResistorData.load 1 = unitResistor.portInflow :=
    funext (show ∀ v, exactResistorData.load 1 v = unitResistor.portInflow v by decide +kernel)
  have hBase : unitResistor.zeroPortBase.IsSteadyHeat 0 :=
    exactHeat_of_check (p := 0) (by decide +kernel) (by decide +kernel)
  have hOld := exactHeat_of_response ((exactResistorData.check_iff _).mp hCheck) hLoad hBase
    (by decide +kernel) (by decide +kernel)
  have hOldValue : 0 + exactResistorData.lower unitResistor 1 = 1 := by decide +kernel
  rw [hOldValue] at hOld
  have hNew : changedResistor.IsSteadyHeat (1 / 2) :=
    exactHeat_of_check (p := pinnedPair (1 / 2)) (by decide +kernel) (by decide +kernel)
  refine ⟨hCheck, by decide +kernel, hOld, hNew, fun stale => ?_⟩
  exact (show (1 : Rat) ≠ 1 / 2 by decide +kernel) (changedResistor.isSteadyHeat_unique stale hNew)

/-- A candidate at 1/2 V has 1/4 W of replay heat. The unit-resistor adjoint
corrects the center to 5/4 W and yields the sound interval [1, 5/4] W. -/
theorem exactAdjoint_correctsHalfVoltageReplay :
    ∃! H : Rat, unitResistor.IsSteadyHeat H ∧ 1 ≤ H ∧ H ≤ 5 / 4 := by
  have hValid : exactResistorData.Valid unitResistor :=
    (exactResistorData.check_iff _).mp (by decide +kernel)
  have hLoad : exactResistorData.load 1 = unitResistor.portInflow :=
    funext (show ∀ v, exactResistorData.load 1 v = unitResistor.portInflow v by decide +kernel)
  have hf : unitResistor.Feasible 1 := (unitResistor.checkFeasible_iff _).mp (by decide +kernel)
  have hEnclosure := exactResistorData.correctedHeatEnclosure _ hValid 1 hLoad (p := pinnedPair (1 / 2))
    (U := 1 / 4) (radius := 0) hf (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have hLower : max 0 (exactResistorData.correctedCenter unitResistor 1 (pinnedPair (1 / 2))
      - 1 / 4 - 2 * 0) = 1 := by decide +kernel
  have hUpper : exactResistorData.correctedCenter unitResistor 1 (pinnedPair (1 / 2)) + 2 * 0 = 5 / 4 := by
    decide +kernel
  rwa [hLower, hUpper] at hEnclosure

private def zeroTrialResistorData : PortResponseData 2 1 1 :=
  { exactResistorData with trial := 0, residualFlow := 1 }

/-- The zero trial leaves 1 W of dual residual energy. A radius of 1/2 W yields
the interval [0, 5/4] W and the half-voltage replay has signed bias −3/4 W. -/
theorem zeroTrialAdjoint_enclosesSignedBias :
    zeroTrialResistorData.gap unitResistor 1 = 1 ∧
      ∃! H : Rat, unitResistor.IsSteadyHeat H ∧ 0 ≤ H ∧ H ≤ 5 / 4 ∧
        unitResistor.heat (unitResistor.replay (pinnedPair (1 / 2))) - H = -3 / 4 := by
  have hValid := (zeroTrialResistorData.check_iff unitResistor).mp (by decide +kernel)
  have hLoad : zeroTrialResistorData.load 1 = unitResistor.portInflow :=
    funext (show ∀ v, zeroTrialResistorData.load 1 v = unitResistor.portInflow v by decide +kernel)
  have hf : unitResistor.Feasible 1 := (unitResistor.checkFeasible_iff _).mp (by decide +kernel)
  have hRadius : 0 < (1 / 2 : Rat) := by decide +kernel
  obtain ⟨H, ⟨hHeat, hl, hu⟩, _⟩ := zeroTrialResistorData.correctedHeatEnclosure _ hValid 1 hLoad
    (p := pinnedPair (1 / 2)) (U := 1 / 4) (radius := 1 / 2) hf (by decide +kernel) hRadius.le
    (by decide +kernel)
  have hLower : max 0 (zeroTrialResistorData.correctedCenter unitResistor 1 (pinnedPair (1 / 2))
      - 1 / 4 - 2 * (1 / 2)) = 0 := by decide +kernel
  have hUpper : zeroTrialResistorData.correctedCenter unitResistor 1 (pinnedPair (1 / 2))
      + 2 * (1 / 2) = 5 / 4 := by decide +kernel
  rw [hLower] at hl
  rw [hUpper] at hu
  have hExact : unitResistor.IsSteadyHeat 1 :=
    exactHeat_of_check (p := pinnedPair 1) (by decide +kernel) (by decide +kernel)
  have hBias : unitResistor.heat (unitResistor.replay (pinnedPair (1 / 2))) - H = -3 / 4 := by
    rw [unitResistor.isSteadyHeat_unique hHeat hExact]
    decide +kernel
  exact ⟨by decide +kernel, H, ⟨hHeat, hl, hu, hBias⟩,
    fun _ hOther => unitResistor.isSteadyHeat_unique hOther.1 hHeat⟩

/-- A checked record can describe a load different from the observed circuit load. -/
theorem checkedColumn_wrongAmplitudeFailsLoadMatch :
    zeroTrialResistorData.check unitResistor = true ∧
      zeroTrialResistorData.load 2 ≠ unitResistor.portInflow := by
  have hRow : zeroTrialResistorData.load 2 0 ≠ unitResistor.portInflow 0 := by decide +kernel
  exact ⟨by decide +kernel, fun hLoad => hRow (congrFun hLoad 0)⟩

private def affineBranches (a : Rat) : Circuit 1 2 2 where
  tail := fun _ => .cell 0
  head := .electrode
  conductance := fun _ => 1
  conductance_pos := fun _ => by decide +kernel
  electrodePotential := 0
  motionalVoltage := balancedPair a
  portInflow := 2

private def exactBranchData : PortResponseData 1 2 1 where
  pattern := 2
  trial := 1
  residualFlow := 0

/-- The homogeneous response stays at 2 W when the affine forcing changes.
The new base incurs 2 W, giving 4 W of true steady heat. -/
theorem changedAffine_preservesResponse_requiresNewBase :
    exactBranchData.Valid (affineBranches 0) ∧ exactBranchData.Valid (affineBranches 1) ∧
      exactBranchData.lower (affineBranches 1) 1 = 2 ∧
      (affineBranches 0).IsSteadyHeat 2 ∧ (affineBranches 1).IsSteadyHeat 4 ∧
      ¬ (affineBranches 1).zeroPortBase.IsSteadyHeat 0 ∧ ¬ (affineBranches 1).IsSteadyHeat 2 := by
  have hOldValid : exactBranchData.Valid (affineBranches 0) :=
    (exactBranchData.check_iff _).mp (by decide +kernel)
  have hOperator : (affineBranches 0).responseOperator = (affineBranches 1).responseOperator := rfl
  have hNewValid := (exactBranchData.valid_iff_of_sameOperator _ hOperator).mp hOldValid
  have hOldBase : (affineBranches 0).zeroPortBase.IsSteadyHeat 0 :=
    exactHeat_of_check (p := 0) (by decide +kernel) (by decide +kernel)
  have hNewBase : (affineBranches 1).zeroPortBase.IsSteadyHeat 2 :=
    exactHeat_of_check (p := 0) (by decide +kernel) (by decide +kernel)
  have hLoad : exactBranchData.load 1 = fun _ => 2 :=
    funext (show ∀ v, exactBranchData.load 1 v = 2 by decide +kernel)
  have hOld := exactHeat_of_response hOldValid hLoad hOldBase (by decide +kernel) (by decide +kernel)
  have hNew := exactHeat_of_response hNewValid hLoad hNewBase (by decide +kernel) (by decide +kernel)
  have hOldValue : 0 + exactBranchData.lower (affineBranches 0) 1 = 2 := by decide +kernel
  have hNewValue : 2 + exactBranchData.lower (affineBranches 1) 1 = 4 := by decide +kernel
  rw [hOldValue] at hOld
  rw [hNewValue] at hNew
  refine ⟨hOldValid, hNewValid, by decide +kernel, hOld, hNew, ?_, ?_⟩
  · intro stale
    exact (show (0 : Rat) ≠ 2 by decide +kernel)
      ((affineBranches 1).zeroPortBase.isSteadyHeat_unique stale hNewBase)
  · intro stale
    exact (show (2 : Rat) ≠ 4 by decide +kernel) ((affineBranches 1).isSteadyHeat_unique stale hNew)

private def oppositeData : PortResponseData 2 1 2 where
  pattern := fun j => balancedPair (if j = 0 then 1 else -1)
  trial := 0
  residualFlow := fun j _ => if j = 0 then 1 else -1

private def cancelling : Fin 2 → Rat := fun j => if j = 0 then 1 else 3 / 4
private def reinforcing : Fin 2 → Rat := fun j => if j = 0 then 1 else -1

/-- Opposite columns yield 1/16 W in a cancelling direction and 4 W in a reinforcing
direction. The uninflated Gram diagonal would certify at most 2 W in the second case. -/
theorem dependentPatterns_preserveSignedEnergy :
    let cSmall := resistor 1 (by decide +kernel) (1 / 4)
    let cLarge := resistor 1 (by decide +kernel) 2
    oppositeData.gap cSmall cancelling = 1 / 16 ∧ oppositeData.gap cLarge reinforcing = 4 ∧
      finiteSum (fun j => reinforcing j ^ 2 * cLarge.heat (oppositeData.residualFlow j)) = 2 ∧
      (∃! H : Rat, cSmall.IsSteadyHeat H ∧ 0 ≤ H ∧ H ≤ 1 / 16) ∧
      ¬ (∃ H : Rat, cLarge.IsSteadyHeat H ∧ H ≤ 2) := by
  dsimp only
  let cSmall := resistor 1 (by decide +kernel) (1 / 4)
  let cLarge := resistor 1 (by decide +kernel) 2
  have hCheck : oppositeData.check cSmall = true := by decide +kernel
  have hLoad : oppositeData.load cancelling = cSmall.portInflow :=
    funext (show ∀ v, oppositeData.load cancelling v = cSmall.portInflow v by decide +kernel)
  have hBase : cSmall.zeroPortBase.IsSteadyHeat 0 :=
    exactHeat_of_check (p := 0) (by decide +kernel) (by decide +kernel)
  have hEnclosure := oppositeData.steadyHeatEnclosure _ ((oppositeData.check_iff _).mp hCheck)
    cancelling hLoad hBase le_rfl le_rfl
  have hGapSmall : oppositeData.gap cSmall cancelling = 1 / 16 := by decide +kernel
  have hLowerSmall : oppositeData.lower cSmall cancelling = 0 := by decide +kernel
  rw [hGapSmall, hLowerSmall, max_self, add_zero, zero_add, zero_add] at hEnclosure
  have hExact : cLarge.IsSteadyHeat 4 :=
    exactHeat_of_check (p := pinnedPair 2) (by decide +kernel) (by decide +kernel)
  refine ⟨hGapSmall, by decide +kernel, by decide +kernel, hEnclosure, ?_⟩
  rintro ⟨H, hH, hWrong⟩
  rw [cLarge.isSteadyHeat_unique hH hExact] at hWrong
  exact (show ¬ (4 : Rat) ≤ 2 by decide +kernel) hWrong

/-- A column with the correct non-root load but a wrong floating-root load fails validation. -/
theorem residualColumn_checksFloatingRoot :
    ({ exactResistorData with pattern := fun _ => pinnedPair 1 }).check unitResistor = false := by
  decide +kernel

end Examples

end Max.CurrentCertificate

/-- info: 'Max.CurrentCertificate.Circuit.steadyHeat_split' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Max.CurrentCertificate.Circuit.steadyHeat_split

/-- info: 'Max.CurrentCertificate.PortResponseData.check_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Max.CurrentCertificate.PortResponseData.check_iff

/-- info: 'Max.CurrentCertificate.PortResponseData.responseBounds' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Max.CurrentCertificate.PortResponseData.responseBounds

/-- info: 'Max.CurrentCertificate.PortResponseData.steadyHeatEnclosure' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Max.CurrentCertificate.PortResponseData.steadyHeatEnclosure

/--
info: 'Max.CurrentCertificate.PortResponseData.correctedHeatEnclosure' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms Max.CurrentCertificate.PortResponseData.correctedHeatEnclosure

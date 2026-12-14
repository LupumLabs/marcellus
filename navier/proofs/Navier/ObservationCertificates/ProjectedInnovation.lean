import Mathlib.Data.Fintype.Fin
import Mathlib.Data.Fintype.Prod
import Navier.ObservationCertificates.Poisson

/-!
# Exact innovation comparison under stationary projection

The weighted next-label frequencies determine the stationary conditional
prediction of a label potential. The within-label square error accounts for
the difference between the model and source innovations. Exact prediction of
one potential suffices for convergence of the source readout variance.
-/

open Filter Topology
open scoped BigOperators

namespace Navier.ObservationCertificates.StationaryKernel

variable {Source Label : Type*} [Fintype Source] [Fintype Label]
variable (K : StationaryKernel Source) (P : StationaryKernel Label)
variable (label : Source → Label)

/-- Probability of the next state having label `b`, given the current source
state `x`. -/
noncomputable def projectedRow [DecidableEq Label] (x : Source) (b : Label) : ℝ :=
  ∑ y ∈ Finset.univ with label y = b, K.transition x y

/-- The model weights are the stationary label masses, and the model transition
rows give the stationary conditional next-label frequencies. The joint masses
are used directly, so labels of zero stationary mass require no division.
The fields concern a single stationary step given the current label. -/
structure IsStationaryProjection [DecidableEq Label] : Prop where
  pushforward : ∀ a, (∑ x ∈ Finset.univ with label x = a, K.weight x) = P.weight a
  conditionalFrequency : ∀ a b,
    (∑ x ∈ Finset.univ with label x = a, K.weight x * K.projectedRow label x b) =
      P.weight a * P.transition a b

/-- Difference between predicting the next potential from the source state and
predicting it from the current label with the model kernel. -/
noncomputable def potentialDiscrepancy (u : Label → ℝ) (x : Source) : ℝ :=
  K.rowMean x (u ∘ label) - P.rowMean (label x) u

private theorem sum_mul_comp [DecidableEq Label] (w : Source → ℝ) (v : Label → ℝ) :
    (∑ x, w x * v (label x)) =
      ∑ a, (∑ x ∈ Finset.univ with label x = a, w x) * v a := by
  rw [← Finset.sum_fiberwise Finset.univ label (fun x => w x * v (label x))]
  apply Finset.sum_congr rfl
  intro a _
  rw [Finset.sum_mul]
  exact Finset.sum_congr rfl fun x hx => by rw [(Finset.mem_filter.mp hx).2]

theorem rowMean_comp [DecidableEq Label] (x : Source) (u : Label → ℝ) :
    K.rowMean x (u ∘ label) = ∑ b, K.projectedRow label x b * u b :=
  sum_mul_comp label (K.transition x) u

/-- The actual source residual consists of the readout mismatch and the
potential-prediction discrepancy. -/
theorem liftedPotentialResidual_eq {g u : Label → ℝ} (witness : P.IsPoissonWitness g u)
    (f : Source → ℝ) (x : Source) :
    f x - u (label x) + K.rowMean x (u ∘ label) =
      (f x - g (label x)) + K.potentialDiscrepancy P label u x := by
  rw [witness (label x), potentialDiscrepancy]
  ring

omit [Fintype Label] in
/-- Stationarity preserves the mean of the source readout in its residual. -/
theorem average_liftedPotentialResidual (f : Source → ℝ) (u : Label → ℝ) :
    K.average (fun x => f x - u (label x) + K.rowMean x (u ∘ label)) = K.average f := by
  have h : K.average (fun x => f x - u (label x) + K.rowMean x (u ∘ label)) =
      K.average f - K.average (u ∘ label) +
        K.average (fun x => K.rowMean x (u ∘ label)) := by
    simp only [average, Function.comp_apply, mul_add, mul_sub, Finset.sum_add_distrib,
      Finset.sum_sub_distrib]
  rw [h, K.average_rowMean, sub_add_cancel]

/-- Closure on the supplied potential gives a source Poisson witness for the
lifted readout. -/
theorem isPoissonWitness_comp {g u : Label → ℝ} (witness : P.IsPoissonWitness g u)
    (closure : ∀ x, K.potentialDiscrepancy P label u x = 0) :
    K.IsPoissonWitness (g ∘ label) (u ∘ label) := by
  intro x
  have hx : K.rowMean x (u ∘ label) = P.rowMean (label x) u := sub_eq_zero.mp (closure x)
  change g (label x) = u (label x) - K.rowMean x (u ∘ label)
  rw [hx]
  exact witness (label x)

namespace IsStationaryProjection

variable {K P label} [DecidableEq Label] (proj : K.IsStationaryProjection P label)

include proj

theorem average_comp (v : Label → ℝ) : K.average (v ∘ label) = P.average v := by
  change (∑ x, K.weight x * v (label x)) = _
  rw [sum_mul_comp label, average]
  simp_rw [proj.pushforward]

theorem fiber_rowMean (a : Label) (u : Label → ℝ) :
    (∑ x ∈ Finset.univ with label x = a, K.weight x * K.rowMean x (u ∘ label)) =
      P.weight a * P.rowMean a u := by
  simp_rw [K.rowMean_comp label]
  simp only [rowMean, Finset.mul_sum, ← mul_assoc]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro b _
  rw [← Finset.sum_mul, proj.conditionalFrequency]

private theorem average_rowMean_mul_comp (u v : Label → ℝ) :
    K.average (fun x => K.rowMean x (u ∘ label) * v (label x)) =
      P.average (fun a => P.rowMean a u * v a) := by
  simp only [average, ← mul_assoc]
  rw [sum_mul_comp label (fun x => K.weight x * K.rowMean x (u ∘ label)) v]
  simp_rw [proj.fiber_rowMean]

/-- The prediction discrepancy is orthogonal to every lifted label function. -/
theorem potentialDiscrepancy_orthogonal (u v : Label → ℝ) :
    K.average (fun x => K.potentialDiscrepancy P label u x * v (label x)) = 0 := by
  have h : K.average (fun x => K.potentialDiscrepancy P label u x * v (label x)) =
      K.average (fun x => K.rowMean x (u ∘ label) * v (label x)) -
        K.average ((fun a => P.rowMean a u * v a) ∘ label) := by
    simp only [average, potentialDiscrepancy, Function.comp_apply, sub_mul, mul_sub,
      Finset.sum_sub_distrib]
  rw [h, proj.average_rowMean_mul_comp, proj.average_comp, sub_self]

/-- The model innovation exceeds the source innovation by the stationary
mean square of the within-label prediction discrepancy. -/
theorem varianceRate_sub (u : Label → ℝ) :
    P.varianceRate u - K.varianceRate (u ∘ label) =
      K.average (fun x => (K.potentialDiscrepancy P label u x)^2) := by
  have hsq (x : Source) :
      (K.rowMean x (u ∘ label))^2 =
        (P.rowMean (label x) u)^2 +
        2 * (K.potentialDiscrepancy P label u x * P.rowMean (label x) u) +
        (K.potentialDiscrepancy P label u x)^2 := by
    unfold potentialDiscrepancy
    ring
  have hpredict : K.average (fun x => (K.rowMean x (u ∘ label))^2) =
      P.average (fun a => (P.rowMean a u)^2) +
        K.average (fun x => (K.potentialDiscrepancy P label u x)^2) := by
    calc
      _ = K.average ((fun a => (P.rowMean a u)^2) ∘ label) +
          2 * K.average (fun x => K.potentialDiscrepancy P label u x * P.rowMean (label x) u) +
          K.average (fun x => (K.potentialDiscrepancy P label u x)^2) := by
        simp only [hsq, average, Function.comp_apply, mul_add, Finset.sum_add_distrib,
          mul_left_comm _ (2 : ℝ), Finset.mul_sum]
      _ = _ := by
        rw [proj.average_comp, proj.potentialDiscrepancy_orthogonal u (fun a => P.rowMean a u),
          mul_zero, add_zero]
  rw [P.varianceRate_eq, K.varianceRate_eq, hpredict]
  change _ - (K.average ((fun a => (u a)^2) ∘ label) - _) = _
  rw [proj.average_comp]
  ring

theorem varianceRate_eq_of_closure {u : Label → ℝ}
    (closure : ∀ x, K.potentialDiscrepancy P label u x = 0) :
    K.varianceRate (u ∘ label) = P.varianceRate u := by
  have h := proj.varianceRate_sub u
  rw [show K.average (fun x => (K.potentialDiscrepancy P label u x)^2) = 0 by
    simp [average, closure]] at h
  exact (sub_eq_zero.mp h).symm

/-- The finite-horizon source error is bounded using the model innovation and
the stationary second moment of the label potential. -/
theorem readoutVariance_bound {g u : Label → ℝ} (witness : P.IsPoissonWitness g u)
    (closure : ∀ x, K.potentialDiscrepancy P label u x = 0) (n : ℕ) {δ : ℝ} (hδ : 0 < δ) :
    |K.readoutVariance (g ∘ label) n - (n : ℝ) * P.varianceRate u| ≤
      δ * ((n : ℝ) * P.varianceRate u) + (1+δ⁻¹) * (4 * P.average (fun a => (u a)^2)) := by
  rw [← proj.varianceRate_eq_of_closure closure, ← proj.average_comp (fun a => (u a)^2)]
  exact K.readoutVariance_bound (K.isPoissonWitness_comp P label witness closure) n hδ

/-- Closing one potential gives the certified rate for the actual source
readout under the source stationary path law. -/
theorem tendsto_readoutVariance_div {g u : Label → ℝ} (witness : P.IsPoissonWitness g u)
    (closure : ∀ x, K.potentialDiscrepancy P label u x = 0) :
    Tendsto (fun n : ℕ => K.readoutVariance (g ∘ label) n / (n : ℝ))
      atTop (𝓝 (P.varianceRate u)) := by
  rw [← proj.varianceRate_eq_of_closure closure]
  exact K.tendsto_readoutVariance_div (K.isPoissonWitness_comp P label witness closure)

end IsStationaryProjection

end Navier.ObservationCertificates.StationaryKernel

namespace Navier.ObservationCertificates.HiddenSignProjection

abbrev State := Bool × Fin 3

private def labelWeight (hidden : Bool) (a : Fin 3) : ℚ :=
  if hidden then (if a = 1 then 1/6 else 5/12) else (if a = 1 then 1/2 else 1/4)

private def labelPotential (a : Fin 3) : ℚ := (a.val : ℚ) - 1

/-- The hidden sign is retained and the next label is drawn from its symmetric
law. The initial sign is uniform and the initial label uses that same law. -/
def sourceData : RationalPoissonData State where
  transition x y := if x.1 = y.1 then labelWeight x.1 y.2 else 0
  weight x := labelWeight x.1 x.2 / 2
  readout x := labelPotential x.2
  potential x := labelPotential x.2

/-- The exact stationary conditional-frequency model of the observed labels. -/
def modelData : RationalPoissonData (Fin 3) where
  transition a b :=
    if a = 1 then (if b = 1 then 5/12 else 7/24) else (if b = 1 then 7/24 else 17/48)
  weight _ := 1/3
  readout := labelPotential
  potential := labelPotential

private theorem source_passes : sourceData.check = true := by decide +kernel
private theorem model_passes : modelData.check = true := by decide +kernel

noncomputable def source : StationaryKernel State :=
  sourceData.toKernel (sourceData.valid_of_check source_passes)

noncomputable def model : StationaryKernel (Fin 3) :=
  modelData.toKernel (modelData.valid_of_check model_passes)

noncomputable def potential (a : Fin 3) : ℝ := (labelPotential a : ℝ)

private def rationalProjectedRow (x : State) (b : Fin 3) : ℚ :=
  ∑ y ∈ Finset.univ with y.2 = b, sourceData.transition x y

private theorem cast_rationalProjectedRow (x : State) (b : Fin 3) :
    (rationalProjectedRow x b : ℝ) = source.projectedRow Prod.snd x b := by
  unfold rationalProjectedRow StationaryKernel.projectedRow
  push_cast
  rfl

theorem stationaryProjection : source.IsStationaryProjection model Prod.snd := by
  constructor
  · intro a
    have h : ∀ a, (∑ x ∈ Finset.univ with x.2 = a, sourceData.weight x) =
        modelData.weight a := by decide +kernel
    change (∑ x ∈ Finset.univ with x.2 = a, (sourceData.weight x : ℝ)) = (modelData.weight a : ℝ)
    exact_mod_cast h a
  · intro a b
    have h : ∀ a b,
        (∑ x ∈ Finset.univ with x.2 = a, sourceData.weight x * rationalProjectedRow x b) =
          modelData.weight a * modelData.transition a b := by decide +kernel
    simp_rw [← cast_rationalProjectedRow]
    change (∑ x ∈ Finset.univ with x.2 = a, (sourceData.weight x : ℝ) * (rationalProjectedRow x b : ℝ)) =
      (modelData.weight a : ℝ) * (modelData.transition a b : ℝ)
    exact_mod_cast h a b

private theorem source_rowMean_zero (x : State) :
    source.rowMean x (potential ∘ Prod.snd) = 0 := by
  have h : ∀ x, (∑ y, sourceData.transition x y * sourceData.potential y) = 0 := by decide +kernel
  change (∑ y, (sourceData.transition x y : ℝ) * (sourceData.potential y : ℝ)) = 0
  exact_mod_cast h x

private theorem model_rowMean_zero (a : Fin 3) : model.rowMean a potential = 0 := by
  have h : ∀ a, (∑ b, modelData.transition a b * modelData.potential b) = 0 := by decide +kernel
  change (∑ b, (modelData.transition a b : ℝ) * (modelData.potential b : ℝ)) = 0
  exact_mod_cast h a

theorem potentialDiscrepancy_eq_zero (x : State) :
    source.potentialDiscrepancy model Prod.snd potential x = 0 := by
  rw [StationaryKernel.potentialDiscrepancy, source_rowMean_zero, model_rowMean_zero, sub_zero]

theorem source_weight_pos (x : State) : 0 < source.weight x := by
  have h : ∀ x, 0 < sourceData.weight x := by decide +kernel
  change 0 < (sourceData.weight x : ℝ)
  exact_mod_cast h x

/-- The current source states share label zero, but give different predictions
for observing that label next. Both states have positive stationary weight. -/
theorem projectedRows_lt :
    source.projectedRow Prod.snd (false, 0) 0 < source.projectedRow Prod.snd (true, 0) 0 := by
  rw [← cast_rationalProjectedRow, ← cast_rationalProjectedRow]
  exact_mod_cast
    (by decide +kernel : rationalProjectedRow (false, 0) 0 < rationalProjectedRow (true, 0) 0)

theorem not_lumpable :
    ¬ ∀ x y : State, x.2 = y.2 → ∀ b, source.projectedRow Prod.snd x b =
      source.projectedRow Prod.snd y b := by
  intro h
  exact projectedRows_lt.ne (h (false, 0) (true, 0) rfl 0)

/-- Conditioning on two successive zero labels changes the stationary
probability of the next zero label. The cylinder masses are computed from the
source path law. Label zero denotes the potential value `-1`. -/
theorem observedHistory_predictions :
    let pairMass := ∑ x ∈ Finset.univ with x.2 = 0,
      source.weight x * source.projectedRow Prod.snd x 0
    let tripleMass := ∑ x ∈ Finset.univ with x.2 = 0, source.weight x *
      (∑ y ∈ Finset.univ with y.2 = 0, source.transition x y * source.projectedRow Prod.snd y 0)
    0 < pairMass ∧ 0 < model.weight 0 ∧
      tripleMass / pairMass = 19/51 ∧ pairMass / model.weight 0 = 17/48 := by
  intro pairMass tripleMass
  have hpairModel : model.weight 0 * model.transition 0 0 = (17 : ℝ) / 144 := by
    change (modelData.weight 0 : ℝ) * (modelData.transition 0 0 : ℝ) = _
    have h : modelData.weight 0 * modelData.transition 0 0 = 17/144 := by decide +kernel
    simpa only [Rat.cast_mul, Rat.cast_div, Rat.cast_ofNat] using
      congrArg (fun q : ℚ => (q : ℝ)) h
  have hpair : pairMass = (17 : ℝ) / 144 :=
    (stationaryProjection.conditionalFrequency 0 0).trans hpairModel
  have htriple : tripleMass = (19 : ℝ) / 432 := by
    have h : (∑ x ∈ Finset.univ with x.2 = 0, sourceData.weight x *
          (∑ y ∈ Finset.univ with y.2 = 0, sourceData.transition x y * rationalProjectedRow y 0)) =
        19/432 := by decide +kernel
    dsimp only [tripleMass]
    simp_rw [← cast_rationalProjectedRow]
    change (∑ x ∈ Finset.univ with x.2 = 0, (sourceData.weight x : ℝ) *
        (∑ y ∈ Finset.univ with y.2 = 0, (sourceData.transition x y : ℝ) * (rationalProjectedRow y 0 : ℝ))) =
      _
    simpa only [Rat.cast_sum, Rat.cast_mul, Rat.cast_div, Rat.cast_ofNat] using
      congrArg (fun q : ℚ => (q : ℝ)) h
  have hweight : model.weight 0 = (1 : ℝ) / 3 := by
    change (((1 : ℚ) / 3 : ℚ) : ℝ) = _
    norm_num
  norm_num [hpair, htriple, hweight]

theorem model_varianceRate : model.varianceRate potential = 2/3 := by
  rw [model.varianceRate_eq]
  simp only [model_rowMean_zero, zero_pow (by decide : (2 : ℕ) ≠ 0), StationaryKernel.average,
    mul_zero, Finset.sum_const_zero, sub_zero]
  have h : (∑ a, modelData.weight a * (modelData.potential a)^2) = (2 : ℚ) / 3 := by decide +kernel
  change (∑ a, (modelData.weight a : ℝ) * (modelData.potential a : ℝ)^2) = 2/3
  simpa only [Rat.cast_sum, Rat.cast_mul, Rat.cast_pow, Rat.cast_div, Rat.cast_ofNat] using
    congrArg (fun q : ℚ => (q : ℝ)) h

/-- The source's stationary variance per step converges to `2/3` for the
signed label potential. -/
theorem tendsto_source_readoutVariance_div :
    Tendsto (fun n : ℕ => source.readoutVariance (potential ∘ Prod.snd) n / (n : ℝ))
      atTop (𝓝 ((2 : ℝ) / 3)) := by
  have witness : model.IsPoissonWitness potential potential := by
    intro a
    rw [model_rowMean_zero, sub_zero]
  rw [← model_varianceRate]
  exact stationaryProjection.tendsto_readoutVariance_div witness potentialDiscrepancy_eq_zero

end Navier.ObservationCertificates.HiddenSignProjection

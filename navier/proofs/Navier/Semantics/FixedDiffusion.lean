import Minerva.Petri.Relaxation
import Mathlib.Data.Finset.Max
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Conservative fixed-volume diffusion with finite Robin surface exchange. -/

namespace Navier.Semantics.FixedDiffusion

open Finset MinervaOrder.PetriNet
open scoped NNReal

noncomputable section

structure Model (cells faces : ℕ) where
  volume : Fin cells → {v : ℝ // 0 < v}
  tail : Fin faces → Fin cells
  head : Fin faces → Fin cells
  conductance : Fin faces → ℝ≥0
  surface : Fin cells → ℝ≥0
  surface_positive : 0 < ∑ i, (surface i : ℝ)

namespace Model

variable {cells faces : ℕ} (m : Model cells faces)

def net : Net (Fin cells) (Fin faces) where
  pre i f := if i = m.tail f then 1 else 0
  post i f := if i = m.head f then 1 else 0
  initial _ := 0

theorem balanced (f : Fin faces) : ∑ i, m.net.pre i f = ∑ i, m.net.post i f := by
  simp [net]

def diffusion (c : Fin cells → ℝ) (i : Fin cells) : ℝ :=
  ∑ f, (m.conductance f : ℝ) *
    ((if i = m.head f then c (m.tail f) - c i else 0) +
      (if i = m.tail f then c (m.head f) - c i else 0))

theorem diffusion_eq_effect (c : Fin cells → ℝ) (i : Fin cells) :
    m.diffusion c i = ∑ f, ((m.conductance f : ℝ) * (c (m.tail f) - c (m.head f))) *
      (effect m.net i f : ℝ) := by
  apply sum_congr rfl
  intro f _
  by_cases hi : i = m.head f <;> by_cases ti : i = m.tail f <;>
    simp [net, effect, hi, ti] <;> grind

theorem diffusion_total (c : Fin cells → ℝ) : ∑ i, m.diffusion c i = 0 := by
  simp_rw [m.diffusion_eq_effect]
  rw [sum_comm]
  apply sum_eq_zero
  intro f _
  rw [← mul_sum]
  have balance := Minerva.Petri.total_semiflow m.net m.balanced (R := ℝ) f
  simp only [one_mul] at balance
  rw [balance, mul_zero]

theorem diffusion_constant (value : ℝ) : m.diffusion (fun _ => value) = fun _ => 0 := by
  funext i
  simp [diffusion]

/-- The same signed face transfers have Minerva's continuous inventory invariant. -/
theorem continuous_inventory {rate : Fin faces → ℝ → ℝ} {amount : ℝ → Fin cells → ℝ}
    {t₀ t₁ : ℝ} (solution : Minerva.Petri.RelaxedSolution m.net rate amount t₀ t₁) :
    ∀ t ∈ Set.Icc t₀ t₁, ∑ i, amount t i = ∑ i, amount t₀ i :=
  solution.total_const m.balanced

def robin (saturation : ℝ) (c : Fin cells → ℝ) (i : Fin cells) : ℝ :=
  m.diffusion c i + m.surface i * (saturation - c i)

def release (saturation : ℝ) (c : Fin cells → ℝ) : ℝ :=
  ∑ i, (m.surface i : ℝ) * (saturation - c i)

theorem robin_total (saturation : ℝ) (c : Fin cells → ℝ) :
    ∑ i, m.robin saturation c i = m.release saturation c := by
  simp [robin, release, sum_add_distrib, m.diffusion_total]

def reactionMean (c : Fin cells → ℝ) : ℝ :=
  (∑ i, (m.surface i : ℝ) * c i) / ∑ i, (m.surface i : ℝ)

def port (c : Fin cells → ℝ) (rate : ℝ) (i : Fin cells) : ℝ :=
  m.diffusion c i + m.surface i *
    (rate / (∑ j, (m.surface j : ℝ)) + m.reactionMean c - c i)

theorem release_eq (saturation : ℝ) (c : Fin cells → ℝ) :
    m.release saturation c = (∑ i, (m.surface i : ℝ)) * saturation -
      ∑ i, (m.surface i : ℝ) * c i := by
  simp [release, mul_sub, sum_sub_distrib, sum_mul]

theorem port_robin (saturation : ℝ) (c : Fin cells → ℝ) :
    m.port c (m.release saturation c) = m.robin saturation c := by
  funext i
  rw [port, robin, m.release_eq]
  unfold reactionMean
  have nonzero := ne_of_gt m.surface_positive
  field_simp
  ring

theorem port_total (c : Fin cells → ℝ) (rate : ℝ) : ∑ i, m.port c rate i = rate := by
  change ∑ i, m.robin (rate / (∑ j, (m.surface j : ℝ)) + m.reactionMean c) c i = rate
  rw [m.robin_total, m.release_eq]
  unfold reactionMean
  have nonzero := ne_of_gt m.surface_positive
  field_simp
  ring

theorem reactionMean_constant (value : ℝ) : m.reactionMean (fun _ => value) = value := by
  unfold reactionMean
  rw [← sum_mul, mul_div_cancel_left₀ _ (ne_of_gt m.surface_positive)]

def ImplicitStep (dt saturation : ℝ) (old next : Fin cells → ℝ) : Prop :=
  ∀ i, (m.volume i : ℝ) * (next i - old i) = dt * m.robin saturation next i

theorem implicit_ledger {dt saturation : ℝ} {old next : Fin cells → ℝ}
    (step : m.ImplicitStep dt saturation old next) :
    ∑ i, (m.volume i : ℝ) * (next i - old i) = dt * m.release saturation next := by
  unfold ImplicitStep at step
  simp_rw [step]
  rw [← mul_sum, m.robin_total]

theorem diffusion_at_minimum (c : Fin cells → ℝ) (i : Fin cells)
    (minimum : ∀ j, c i ≤ c j) : 0 ≤ m.diffusion c i := by
  apply sum_nonneg
  intro f _
  apply mul_nonneg (m.conductance f).property
  apply add_nonneg <;> split_ifs <;> first | exact sub_nonneg.mpr (minimum _) | rfl

theorem diffusion_at_maximum (c : Fin cells → ℝ) (i : Fin cells)
    (maximum : ∀ j, c j ≤ c i) : m.diffusion c i ≤ 0 := by
  apply sum_nonpos
  intro f _
  apply mul_nonpos_of_nonneg_of_nonpos (m.conductance f).property
  apply add_nonpos <;> split_ifs <;> first | exact sub_nonpos.mpr (maximum _) | rfl

theorem implicit_range [NeZero cells] {dt saturation : ℝ} {old next : Fin cells → ℝ}
    (time : 0 ≤ dt) (sat : 0 ≤ saturation) (initial : ∀ i, 0 ≤ old i ∧ old i ≤ saturation)
    (step : m.ImplicitStep dt saturation old next) :
    ∀ i, 0 ≤ next i ∧ next i ≤ saturation := by
  obtain ⟨lo, _, lower⟩ := exists_min_image (univ : Finset (Fin cells)) next univ_nonempty
  obtain ⟨hi, _, upper⟩ := exists_max_image (univ : Finset (Fin cells)) next univ_nonempty
  have minimum : ∀ j, next lo ≤ next j := fun j => lower j (mem_univ j)
  have maximum : ∀ j, next j ≤ next hi := fun j => upper j (mem_univ j)
  have nonnegative : 0 ≤ next lo := by
    by_contra h
    have negative : next lo < 0 := lt_of_not_ge h
    have right : 0 ≤ dt * m.robin saturation next lo := mul_nonneg time
      (add_nonneg (m.diffusion_at_minimum next lo minimum)
        (mul_nonneg (m.surface lo).property (by linarith)))
    have left := mul_neg_of_pos_of_neg (m.volume lo).property
      (show next lo - old lo < 0 by linarith [(initial lo).1])
    linarith [step lo]
  have bounded : next hi ≤ saturation := by
    by_contra h
    have excess : saturation < next hi := lt_of_not_ge h
    have right : dt * m.robin saturation next hi ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos time
        (add_nonpos (m.diffusion_at_maximum next hi maximum)
          (mul_nonpos_of_nonneg_of_nonpos (m.surface hi).property (by linarith)))
    have left := mul_pos (m.volume hi).property
      (show 0 < next hi - old hi by linarith [(initial hi).2])
    linarith [step hi]
  exact fun i => ⟨nonnegative.trans (minimum i), (maximum i).trans bounded⟩

end Model
end
end Navier.Semantics.FixedDiffusion

/-- info: 'Navier.Semantics.FixedDiffusion.Model.balanced' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.Semantics.FixedDiffusion.Model.balanced

/-- info: 'Navier.Semantics.FixedDiffusion.Model.diffusion_eq_effect' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.Semantics.FixedDiffusion.Model.diffusion_eq_effect

/-- info: 'Navier.Semantics.FixedDiffusion.Model.diffusion_total' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.Semantics.FixedDiffusion.Model.diffusion_total

/-- info: 'Navier.Semantics.FixedDiffusion.Model.diffusion_constant' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.Semantics.FixedDiffusion.Model.diffusion_constant

/-- info: 'Navier.Semantics.FixedDiffusion.Model.continuous_inventory' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.Semantics.FixedDiffusion.Model.continuous_inventory

/-- info: 'Navier.Semantics.FixedDiffusion.Model.robin_total' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.Semantics.FixedDiffusion.Model.robin_total

/-- info: 'Navier.Semantics.FixedDiffusion.Model.release_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.Semantics.FixedDiffusion.Model.release_eq

/-- info: 'Navier.Semantics.FixedDiffusion.Model.port_robin' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.Semantics.FixedDiffusion.Model.port_robin

/-- info: 'Navier.Semantics.FixedDiffusion.Model.port_total' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.Semantics.FixedDiffusion.Model.port_total

/-- info: 'Navier.Semantics.FixedDiffusion.Model.reactionMean_constant' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.Semantics.FixedDiffusion.Model.reactionMean_constant

/-- info: 'Navier.Semantics.FixedDiffusion.Model.implicit_ledger' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.Semantics.FixedDiffusion.Model.implicit_ledger

/-- info: 'Navier.Semantics.FixedDiffusion.Model.diffusion_at_minimum' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.Semantics.FixedDiffusion.Model.diffusion_at_minimum

/-- info: 'Navier.Semantics.FixedDiffusion.Model.diffusion_at_maximum' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.Semantics.FixedDiffusion.Model.diffusion_at_maximum

/-- info: 'Navier.Semantics.FixedDiffusion.Model.implicit_range' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.Semantics.FixedDiffusion.Model.implicit_range

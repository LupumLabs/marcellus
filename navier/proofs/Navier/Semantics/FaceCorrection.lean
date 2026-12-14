import Navier.Semantics.FixedDiffusion

/-! Capacity-limited redistribution after a positive fixed-volume diffusion step. -/

namespace Navier.Semantics.FaceCorrection

open Finset MinervaOrder.PetriNet

noncomputable section

def ratio (available requested : ℝ) : ℝ :=
  if requested = 0 then 1 else min 1 (available / requested)

theorem ratio_range {a q : ℝ} (ha : 0 ≤ a) (hq : 0 ≤ q) :
    ratio a q ∈ Set.Icc (0 : ℝ) 1 := by
  unfold ratio
  split_ifs <;> simp_all [div_nonneg]

theorem ratio_budget {a q : ℝ} (ha : 0 ≤ a) (hq : 0 ≤ q) : ratio a q * q ≤ a := by
  by_cases zero : q = 0
  · simp [zero, ha]
  · have positive : 0 < q := lt_of_le_of_ne hq (Ne.symm zero)
    have bound : ratio a q ≤ a / q := by simp [ratio, zero]
    exact (le_div_iff₀ positive).mp bound

structure Plan {cells faces : ℕ} (m : FixedDiffusion.Model cells faces) where
  proposed : Fin faces → ℝ

namespace Plan

variable {cells faces : ℕ} {m : FixedDiffusion.Model cells faces} (p : Plan m)

def donor (f : Fin faces) : Fin cells := if 0 ≤ p.proposed f then m.tail f else m.head f

def receiver (f : Fin faces) : Fin cells := if 0 ≤ p.proposed f then m.head f else m.tail f

def net : Net (Fin cells) (Fin faces) where
  pre i f := if i = p.donor f then 1 else 0
  post i f := if i = p.receiver f then 1 else 0
  initial _ := 0

theorem balanced (f : Fin faces) : ∑ i, p.net.pre i f = ∑ i, p.net.post i f := by
  simp [net]

def incoming (i : Fin cells) : ℝ := ∑ f, if i = p.receiver f then |p.proposed f| else 0

def outgoing (i : Fin cells) : ℝ := ∑ f, if i = p.donor f then |p.proposed f| else 0

theorem incoming_nonneg (i : Fin cells) : 0 ≤ p.incoming i := by
  apply sum_nonneg
  intro f _
  split_ifs <;> positivity

theorem outgoing_nonneg (i : Fin cells) : 0 ≤ p.outgoing i := by
  apply sum_nonneg
  intro f _
  split_ifs <;> positivity

def factor (amount : Fin cells → ℝ) (f : Fin faces) : ℝ :=
  min (ratio (amount (p.donor f)) (p.outgoing (p.donor f)))
    (ratio ((m.volume (p.receiver f) : ℝ) - amount (p.receiver f)) (p.incoming (p.receiver f)))

def accepted (amount : Fin cells → ℝ) (f : Fin faces) : ℝ :=
  p.factor amount f * |p.proposed f|

def advance (amount : Fin cells → ℝ) (i : Fin cells) : ℝ :=
  amount i + ∑ f, p.accepted amount f * (effect p.net i f : ℝ)

theorem factor_range {amount : Fin cells → ℝ}
    (admitted : ∀ i, amount i ∈ Set.Icc (0 : ℝ) (m.volume i)) (f : Fin faces) :
    p.factor amount f ∈ Set.Icc (0 : ℝ) 1 := by
  have out := ratio_range (admitted (p.donor f)).1 (p.outgoing_nonneg (p.donor f))
  have inc := ratio_range (sub_nonneg.mpr (admitted (p.receiver f)).2)
    (p.incoming_nonneg (p.receiver f))
  exact ⟨le_min out.1 inc.1, (min_le_left _ _).trans out.2⟩

theorem accepted_nonneg {amount : Fin cells → ℝ}
    (admitted : ∀ i, amount i ∈ Set.Icc (0 : ℝ) (m.volume i)) (f : Fin faces) :
    0 ≤ p.accepted amount f :=
  mul_nonneg (p.factor_range admitted f).1 (abs_nonneg _)

theorem accepted_incoming {amount : Fin cells → ℝ}
    (admitted : ∀ i, amount i ∈ Set.Icc (0 : ℝ) (m.volume i)) (i : Fin cells) :
    (∑ f, if i = p.receiver f then p.accepted amount f else 0) ≤
      (m.volume i : ℝ) - amount i := by
  calc
    _ ≤ ∑ f, ratio ((m.volume i : ℝ) - amount i) (p.incoming i) *
        (if i = p.receiver f then |p.proposed f| else 0) := by
      apply sum_le_sum
      intro f _
      by_cases h : i = p.receiver f
      · simp only [h, if_true]
        exact mul_le_mul_of_nonneg_right (min_le_right _ _) (abs_nonneg _)
      · simp [h]
    _ = ratio ((m.volume i : ℝ) - amount i) (p.incoming i) * p.incoming i := by
      rw [← mul_sum]
      rfl
    _ ≤ _ := ratio_budget (sub_nonneg.mpr (admitted i).2) (p.incoming_nonneg i)

theorem accepted_outgoing {amount : Fin cells → ℝ}
    (admitted : ∀ i, amount i ∈ Set.Icc (0 : ℝ) (m.volume i)) (i : Fin cells) :
    (∑ f, if i = p.donor f then p.accepted amount f else 0) ≤ amount i := by
  calc
    _ ≤ ∑ f, ratio (amount i) (p.outgoing i) *
        (if i = p.donor f then |p.proposed f| else 0) := by
      apply sum_le_sum
      intro f _
      by_cases h : i = p.donor f
      · simp only [h, if_true]
        exact mul_le_mul_of_nonneg_right (min_le_left _ _) (abs_nonneg _)
      · simp [h]
    _ = ratio (amount i) (p.outgoing i) * p.outgoing i := by
      rw [← mul_sum]
      rfl
    _ ≤ _ := ratio_budget (admitted i).1 (p.outgoing_nonneg i)

theorem advance_eq (amount : Fin cells → ℝ) (i : Fin cells) :
    p.advance amount i = amount i +
      (∑ f, if i = p.receiver f then p.accepted amount f else 0) -
      (∑ f, if i = p.donor f then p.accepted amount f else 0) := by
  have split : ∀ f, p.accepted amount f * (effect p.net i f : ℝ) =
      (if i = p.receiver f then p.accepted amount f else 0) -
      (if i = p.donor f then p.accepted amount f else 0) := by
    intro f
    simp only [effect, net]
    split_ifs <;> norm_num
  simp only [advance, split, sum_sub_distrib]
  ring

theorem advance_range {amount : Fin cells → ℝ}
    (admitted : ∀ i, amount i ∈ Set.Icc (0 : ℝ) (m.volume i)) :
    ∀ i, p.advance amount i ∈ Set.Icc (0 : ℝ) (m.volume i) := by
  intro i
  have inc0 : 0 ≤ ∑ f, if i = p.receiver f then p.accepted amount f else 0 := by
    apply sum_nonneg
    intro f _
    split_ifs <;> first | exact p.accepted_nonneg admitted f | rfl
  have out0 : 0 ≤ ∑ f, if i = p.donor f then p.accepted amount f else 0 := by
    apply sum_nonneg
    intro f _
    split_ifs <;> first | exact p.accepted_nonneg admitted f | rfl
  rw [p.advance_eq]
  constructor <;> linarith [p.accepted_incoming admitted i, p.accepted_outgoing admitted i]

theorem advance_total (amount : Fin cells → ℝ) :
    ∑ i, p.advance amount i = ∑ i, amount i := by
  have transfers : ∑ i, ∑ f, p.accepted amount f * (effect p.net i f : ℝ) = 0 := by
    rw [sum_comm]
    apply sum_eq_zero
    intro f _
    rw [← mul_sum]
    have balance := Minerva.Petri.total_semiflow p.net p.balanced (R := ℝ) f
    simp only [one_mul] at balance
    rw [balance, mul_zero]
  simp only [advance, sum_add_distrib, transfers, add_zero]

theorem corrected_ledger {dt saturation : ℝ} {old predictor : Fin cells → ℝ}
    (step : m.ImplicitStep dt saturation old predictor) :
    (∑ i, p.advance (fun j => (m.volume j : ℝ) * predictor j) i) -
      (∑ i, (m.volume i : ℝ) * old i) = dt * m.release saturation predictor := by
  rw [p.advance_total, ← sum_sub_distrib]
  simpa only [← mul_sub] using m.implicit_ledger step

theorem corrected_range [NeZero cells] {dt : ℝ} {old predictor : Fin cells → ℝ}
    (time : 0 ≤ dt) (initial : ∀ i, old i ∈ Set.Icc (0 : ℝ) 1)
    (step : m.ImplicitStep dt 1 old predictor) :
    ∀ i, p.advance (fun j => (m.volume j : ℝ) * predictor j) i / (m.volume i : ℝ) ∈
      Set.Icc (0 : ℝ) 1 := by
  have predicted := m.implicit_range time zero_le_one initial step
  have admitted : ∀ i, (m.volume i : ℝ) * predictor i ∈ Set.Icc (0 : ℝ) (m.volume i) := by
    intro i
    exact ⟨mul_nonneg (m.volume i).property.le (predicted i).1,
      by simpa using mul_le_mul_of_nonneg_left (predicted i).2 (m.volume i).property.le⟩
  intro i
  have corrected := p.advance_range admitted i
  exact ⟨div_nonneg corrected.1 (m.volume i).property.le,
    (div_le_one (m.volume i).property).2 corrected.2⟩

end Plan
end
end Navier.Semantics.FaceCorrection

/-- info: 'Navier.Semantics.FaceCorrection.ratio_range' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.Semantics.FaceCorrection.ratio_range

/-- info: 'Navier.Semantics.FaceCorrection.ratio_budget' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.Semantics.FaceCorrection.ratio_budget

/-- info: 'Navier.Semantics.FaceCorrection.Plan.balanced' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.Semantics.FaceCorrection.Plan.balanced

/-- info: 'Navier.Semantics.FaceCorrection.Plan.factor_range' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.Semantics.FaceCorrection.Plan.factor_range

/-- info: 'Navier.Semantics.FaceCorrection.Plan.accepted_incoming' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.Semantics.FaceCorrection.Plan.accepted_incoming

/-- info: 'Navier.Semantics.FaceCorrection.Plan.accepted_outgoing' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.Semantics.FaceCorrection.Plan.accepted_outgoing

/-- info: 'Navier.Semantics.FaceCorrection.Plan.advance_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.Semantics.FaceCorrection.Plan.advance_eq

/-- info: 'Navier.Semantics.FaceCorrection.Plan.advance_range' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.Semantics.FaceCorrection.Plan.advance_range

/-- info: 'Navier.Semantics.FaceCorrection.Plan.advance_total' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.Semantics.FaceCorrection.Plan.advance_total

/-- info: 'Navier.Semantics.FaceCorrection.Plan.corrected_ledger' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.Semantics.FaceCorrection.Plan.corrected_ledger

/-- info: 'Navier.Semantics.FaceCorrection.Plan.corrected_range' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.Semantics.FaceCorrection.Plan.corrected_range

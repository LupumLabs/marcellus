import Navier.Semantics.FixedDiffusion

/-! Symmetric diffusion pairing and uniqueness of the positive implicit graph solve. -/

namespace Navier.Semantics.FixedDiffusion.Model

open Finset

noncomputable section

variable {cells faces : ℕ} (m : Model cells faces)

def gradientEnergy (c : Fin cells → ℝ) : ℝ :=
  ∑ f, (m.conductance f : ℝ) * (c (m.tail f) - c (m.head f)) ^ 2

theorem diffusion_pairing (c v : Fin cells → ℝ) :
    ∑ i, v i * m.diffusion c i =
      -(∑ f, (m.conductance f : ℝ) *
        (v (m.tail f) - v (m.head f)) * (c (m.tail f) - c (m.head f))) := by
  simp only [diffusion, mul_sum]
  rw [sum_comm, ← sum_neg_distrib]
  apply sum_congr rfl
  intro f _
  simp only [mul_add, mul_ite, mul_zero, sum_add_distrib]
  simp only [sum_ite_eq', mem_univ, ite_true]
  ring

theorem gradientEnergy_nonneg (c : Fin cells → ℝ) : 0 ≤ m.gradientEnergy c :=
  sum_nonneg fun f _ => mul_nonneg (m.conductance f).property (sq_nonneg _)

theorem diffusion_dissipation (c : Fin cells → ℝ) :
    ∑ i, c i * m.diffusion c i = -m.gradientEnergy c := by
  rw [m.diffusion_pairing]
  simp only [gradientEnergy, pow_two, mul_assoc]

theorem diffusion_symmetric (c v : Fin cells → ℝ) :
    ∑ i, v i * m.diffusion c i = ∑ i, c i * m.diffusion v i := by
  rw [m.diffusion_pairing, m.diffusion_pairing]
  congr 1
  apply sum_congr rfl
  intro f _
  ring

theorem diffusion_sub (c v : Fin cells → ℝ) (i : Fin cells) :
    m.diffusion (fun j => c j - v j) i = m.diffusion c i - m.diffusion v i := by
  simp_rw [m.diffusion_eq_effect]
  rw [← sum_sub_distrib]
  apply sum_congr rfl
  intro f _
  ring

theorem robin_sub (saturation : ℝ) (c v : Fin cells → ℝ) (i : Fin cells) :
    m.robin saturation c i - m.robin saturation v i =
      m.robin 0 (fun j => c j - v j) i := by
  rw [robin, robin, robin, m.diffusion_sub]
  ring

theorem robin_dissipation (c : Fin cells → ℝ) :
    ∑ i, c i * m.robin 0 c i =
      -m.gradientEnergy c - ∑ i, (m.surface i : ℝ) * c i ^ 2 := by
  simp only [robin, mul_add, sum_add_distrib, m.diffusion_dissipation]
  rw [sub_eq_add_neg, ← sum_neg_distrib]
  congr 1
  apply sum_congr rfl
  intro i _
  ring

def amountNormSquared (c : Fin cells → ℝ) : ℝ :=
  ∑ i, (m.volume i : ℝ) * c i ^ 2

theorem amountNormSquared_nonneg (c : Fin cells → ℝ) : 0 ≤ m.amountNormSquared c :=
  sum_nonneg fun i _ => mul_nonneg (le_of_lt (m.volume i).property) (sq_nonneg _)

theorem implicit_energy_balance {dt : ℝ} {old next : Fin cells → ℝ}
    (step : m.ImplicitStep dt 0 old next) :
    m.amountNormSquared next + m.amountNormSquared (fun i => next i - old i) +
      2 * dt * (m.gradientEnergy next + ∑ i, (m.surface i : ℝ) * next i ^ 2) =
      m.amountNormSquared old := by
  have pairing : ∑ i, next i * ((m.volume i : ℝ) * (next i - old i)) =
      dt * ∑ i, next i * m.robin 0 next i := by
    unfold ImplicitStep at step
    simp_rw [step]
    rw [mul_sum]
    apply sum_congr rfl
    intro i _
    ring
  rw [m.robin_dissipation] at pairing
  have expansion : m.amountNormSquared next + m.amountNormSquared (fun i => next i - old i) -
      m.amountNormSquared old = 2 * ∑ i, next i * ((m.volume i : ℝ) * (next i - old i)) := by
    simp only [amountNormSquared, ← sum_add_distrib, ← sum_sub_distrib, mul_sum]
    apply sum_congr rfl
    intro i _
    ring
  linarith

theorem implicit_energy_nonincreasing {dt : ℝ} {old next : Fin cells → ℝ}
    (time : 0 ≤ dt) (step : m.ImplicitStep dt 0 old next) :
    m.amountNormSquared next ≤ m.amountNormSquared old := by
  have surface : 0 ≤ ∑ i, (m.surface i : ℝ) * next i ^ 2 :=
    sum_nonneg fun i _ => mul_nonneg (m.surface i).property (sq_nonneg _)
  have dissipated := mul_nonneg (mul_nonneg (by norm_num : (0 : ℝ) ≤ 2) time)
    (add_nonneg (m.gradientEnergy_nonneg next) surface)
  linarith [m.implicit_energy_balance step, m.amountNormSquared_nonneg (fun i => next i - old i)]

theorem implicit_difference {dt saturation : ℝ}
    {old₁ old₂ next₁ next₂ : Fin cells → ℝ}
    (one : m.ImplicitStep dt saturation old₁ next₁)
    (two : m.ImplicitStep dt saturation old₂ next₂) :
    m.ImplicitStep dt 0 (fun i => old₁ i - old₂ i) (fun i => next₁ i - next₂ i) := by
  intro i
  have rhs := m.robin_sub saturation next₁ next₂ i
  have h₁ := one i
  have h₂ := two i
  dsimp at rhs ⊢
  rw [← rhs]
  calc
    _ = (m.volume i : ℝ) * (next₁ i - old₁ i) -
        (m.volume i : ℝ) * (next₂ i - old₂ i) := by ring
    _ = _ := by rw [h₁, h₂, mul_sub]

theorem implicit_contraction {dt saturation : ℝ}
    {old₁ old₂ next₁ next₂ : Fin cells → ℝ} (time : 0 ≤ dt)
    (one : m.ImplicitStep dt saturation old₁ next₁)
    (two : m.ImplicitStep dt saturation old₂ next₂) :
    m.amountNormSquared (fun i => next₁ i - next₂ i) ≤
      m.amountNormSquared (fun i => old₁ i - old₂ i) :=
  m.implicit_energy_nonincreasing time (m.implicit_difference one two)

theorem implicit_unique [NeZero cells] {dt saturation : ℝ}
    {old first second : Fin cells → ℝ} (time : 0 ≤ dt)
    (one : m.ImplicitStep dt saturation old first)
    (two : m.ImplicitStep dt saturation old second) : first = second := by
  have difference : m.ImplicitStep dt 0 (fun _ => 0) (fun i => first i - second i) := by
    simpa using m.implicit_difference one two
  have range := m.implicit_range time (le_refl (0 : ℝ)) (fun _ => ⟨le_rfl, le_rfl⟩) difference
  funext i
  have := range i
  linarith

end
end Navier.Semantics.FixedDiffusion.Model

/-- info: 'Navier.Semantics.FixedDiffusion.Model.diffusion_pairing' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.Semantics.FixedDiffusion.Model.diffusion_pairing

/-- info: 'Navier.Semantics.FixedDiffusion.Model.gradientEnergy_nonneg' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.Semantics.FixedDiffusion.Model.gradientEnergy_nonneg

/-- info: 'Navier.Semantics.FixedDiffusion.Model.diffusion_dissipation' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.Semantics.FixedDiffusion.Model.diffusion_dissipation

/-- info: 'Navier.Semantics.FixedDiffusion.Model.diffusion_symmetric' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.Semantics.FixedDiffusion.Model.diffusion_symmetric

/-- info: 'Navier.Semantics.FixedDiffusion.Model.diffusion_sub' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.Semantics.FixedDiffusion.Model.diffusion_sub

/-- info: 'Navier.Semantics.FixedDiffusion.Model.robin_sub' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.Semantics.FixedDiffusion.Model.robin_sub

/-- info: 'Navier.Semantics.FixedDiffusion.Model.robin_dissipation' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.Semantics.FixedDiffusion.Model.robin_dissipation

/-- info: 'Navier.Semantics.FixedDiffusion.Model.amountNormSquared_nonneg' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Navier.Semantics.FixedDiffusion.Model.amountNormSquared_nonneg

/-- info: 'Navier.Semantics.FixedDiffusion.Model.implicit_energy_balance' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Navier.Semantics.FixedDiffusion.Model.implicit_energy_balance

/-- info: 'Navier.Semantics.FixedDiffusion.Model.implicit_energy_nonincreasing' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Navier.Semantics.FixedDiffusion.Model.implicit_energy_nonincreasing

/-- info: 'Navier.Semantics.FixedDiffusion.Model.implicit_unique' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.Semantics.FixedDiffusion.Model.implicit_unique

/-- info: 'Navier.Semantics.FixedDiffusion.Model.implicit_difference' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.Semantics.FixedDiffusion.Model.implicit_difference

/-- info: 'Navier.Semantics.FixedDiffusion.Model.implicit_contraction' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.Semantics.FixedDiffusion.Model.implicit_contraction

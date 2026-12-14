import Navier.Semantics.CyclicSelfResponseLimit

/-! Signed aliases, degenerate meshes, and a concrete deposited physical family. -/

namespace Navier.Semantics.CyclicKernelLimitExamples

open Finset HybridModel CoupledAmount CyclicSpectrum CyclicTransport GaussianSeries
open scoped NNReal Fin.IntCast

noncomputable section

theorem one_cell_centered : centered (0 : Fin 1) = 0 := by rfl

theorem two_cell_nyquist : centered (1 : Fin 2) = 1 := by rfl

theorem even_nyquist_alias : centered ((-3 : ℤ) : Fin 6) = 3 := by rfl

theorem odd_signed_pair : centered (2 : Fin 5) = 2 ∧ centered (3 : Fin 5) = -2 := by
  constructor <;> rfl

theorem represented_window (cells K : ℕ) [NeZero cells] (resolved : 2 * K < cells) :
    Icc (-(K : ℤ)) K ⊆ centeredModes cells := by
  intro k hk
  have window := mem_Icc.mp hk
  have cast : centered (k : Fin cells) = k := centered_intCast (by omega) (by omega)
  rw [← cast]
  exact mem_centeredModes _

theorem zero_decay_not_summable : ¬ Summable (envelope 0) := by
  have identity : envelope 0 = (fun _ : ℤ => (1 : ℝ)) := by
    funext k
    simp [envelope]
  rw [identity]
  simp [summable_const_iff]

theorem zero_lag_spectrum {cells : ℕ} [NeZero cells] (c : Coefficients) :
    (∑ k : Fin cells, Complex.exp ((0 : ℂ) * CyclicSpectrum.symbol c (frequency k))) = cells := by
  simp

private def deposited (cells : ℕ) [NeZero cells] (D : ℝ≥0) (v : ℝ)
    {L : ℝ} [Fact (0 < L)] (position : AddCircle L) : Model cells Unit where
  transport := coefficients D v (meshSpacing cells ⟨L, Fact.out⟩)
  weight j _ := deposit (0 : HybridModel.Field cells) ⟨position, 1⟩ j
  weight_nonneg _ _ := deposit_nonnegative _ _ (fun _ => le_rfl) (by norm_num) _
  weight_sum _ := by simpa using deposit_mass (0 : HybridModel.Field cells) ⟨position, 1⟩
  inverseVolume := ⟨cells / L, div_pos (Nat.cast_pos.mpr (NeZero.pos cells)) Fact.out⟩
  saturation := 1
  conductance _ _ := 1

theorem physical_deposit_converges (D : ℝ≥0) (diffusion : 0 < (D : ℝ)) (v : ℝ)
    {L : ℝ} [Fact (0 < L)] (position : AddCircle L)
    {δ : ℝ} (lag : 0 < δ) (T : ℝ≥0) {ε : ℝ} (tolerance : 0 < ε) :
    ∀ᶠ n : ℕ in Filter.atTop, ∀ t ∈ Set.Icc δ T,
      ‖((deposited (n + 1) D v position).responseKernel () () t : ℂ) -
        continuumSelfResponse D v ⟨L, Fact.out⟩ t‖ < ε :=
  Model.selfResponse_deposit_uniform (fun n => deposited (n + 1) D v position)
    D diffusion v (fun _ => rfl) (fun _ => rfl) () position (fun _ => rfl) lag T tolerance

end
end Navier.Semantics.CyclicKernelLimitExamples


/-- info: 'Navier.Semantics.CyclicKernelLimitExamples.one_cell_centered' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Navier.Semantics.CyclicKernelLimitExamples.one_cell_centered

/-- info: 'Navier.Semantics.CyclicKernelLimitExamples.two_cell_nyquist' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Navier.Semantics.CyclicKernelLimitExamples.two_cell_nyquist

/-- info: 'Navier.Semantics.CyclicKernelLimitExamples.even_nyquist_alias' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Navier.Semantics.CyclicKernelLimitExamples.even_nyquist_alias

/-- info: 'Navier.Semantics.CyclicKernelLimitExamples.odd_signed_pair' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Navier.Semantics.CyclicKernelLimitExamples.odd_signed_pair

/-- info: 'Navier.Semantics.CyclicKernelLimitExamples.represented_window' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Navier.Semantics.CyclicKernelLimitExamples.represented_window

/-- info: 'Navier.Semantics.CyclicKernelLimitExamples.zero_decay_not_summable' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Navier.Semantics.CyclicKernelLimitExamples.zero_decay_not_summable

/-- info: 'Navier.Semantics.CyclicKernelLimitExamples.zero_lag_spectrum' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Navier.Semantics.CyclicKernelLimitExamples.zero_lag_spectrum

/-- info: 'Navier.Semantics.CyclicKernelLimitExamples.physical_deposit_converges' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Navier.Semantics.CyclicKernelLimitExamples.physical_deposit_converges

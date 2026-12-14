import Navier.Stokes3Analytic.Observation.HeatMixedTerminal
import Navier.Stokes3Analytic.Observation.HeatMixedProjectedBounds

/-! The paired output-frequency bound supplies the original-row terminal observation. -/

namespace Navier.Stokes3Analytic.Observation.HeatMixedProjectedTerminal

open Set Bilinear Mild Trace Pressure HeatRowReference
open HeatMixedTerminal HeatMixedProjected HeatMixedBounds
open Reference Reference.Supplier

set_option autoImplicit false

/-- The finite paired table and complete first-moment exterior supply the
selected contribution at every longer lag. -/
theorem selected_control_of_input_table {Λ : AddSubgroup Mode} {L : Lengths} {a : Coeff}
    {ρ nu lag₀ cutoff A : ℝ} {J : Finset Mode} {amp ext₁ : Mode → ℝ} (inputs : Finset Mode)
    (radius : 0 ≤ ρ) (viscosity : 0 ≤ nu) (selected_modes : ∀ m ∈ J, m ∈ Λ)
    (amplitude : ∀ m ∈ J, 0 ≤ amp m)
    (covers : ∀ j ∈ Λ, j ≠ 0 → ‖kappa L j‖ < cutoff → j ∈ inputs)
    (finite : ∀ j ∈ inputs, projectedCoeff Λ L a ρ nu lag₀ amp J j ≤ A)
    (exterior : ∀ m ∈ J, 0 ≤ ext₁ m ∧ RestrictedMultiplierBound Λ L a ρ nu lag₀ (shiftedCut L cutoff m) 1 (ext₁ m)) :
    let C := max A (projectedExterior L ρ amp ext₁ J)
    0 ≤ C ∧ SelectedControl Λ L a ρ nu lag₀ C J amp := by
  obtain ⟨nonneg, bound⟩ := projected_bound_of_input_table inputs radius
    selected_modes amplitude (fun m hm => (exterior m hm).1) covers finite (fun m hm => (exterior m hm).2)
  refine ⟨nonneg, ?_⟩
  intro lag longer v e sv se supported meanZero summable mode_bound support
  exact selected_projected_rowMass sv se supported meanZero summable mode_bound support
    (fun j hj hz => (projectedCoeff_anti amplitude viscosity longer).trans (bound j hj hz))

/-- The actual original-row scalar continuation with the paired nonlinear
table, all signed original-cell defect terms and one diagonal pressure charge. -/
theorem exists_through_original_rows {K : IntMatrix} {N M m : ℕ} (order : 1 ≤ N)
    (determinant : K.det ≠ 0) (phi : Fin 3 → ℚ) (A : Fin 3 → Fin 3 → ℚ)
    (lengths : Fin 3 → ℚ) (positive : ∀ i, 0 < lengths i) {T : ℚ}
    (horizon : 0 < T) (cells : 0 < M) (r : Rows N M)
    (nodal : NodalSolenoidal K lengths r) (initial : InitialNodes A r)
    (nu ρ δ B G K0 Jd : ℝ) (viscous : 0 < nu) (radius : 0 < ρ) (length : 0 < δ)
    (chain : Continuation.ChainC nu m)
    (start : chain.time 0 = 0) (finish : chain.time m = (T : ℝ)) (cell : ℕ → Fin M)
    (lower : ∀ i < m, (cell i : ℕ) * cellWidth T M ≤ chain.time i)
    (upper : ∀ i < m, chain.time i + (chain.step i).h ≤ ((cell i).val + 1 : ℕ) * cellWidth T M)
    (P : Patch) (J inputs : Finset Mode) {cutoff : ℝ} {f : Scalar}
    {K₀ K₁ finiteHi NL DF : ℕ → ℝ} {lo : Mode → ℝ}
    {amp : Fin M → Mode → ℝ} {ext₁ : ℕ → Mode → ℝ}
    {W amplitude decay : Fin M → Mode → ℝ} :
    let L := rationalLengths lengths positive
    let U := initialField K phi A
    let v := reference K phi T r
    let Λ := Lattice.latticeOf K
    let a := row nu L P (v (T : ℝ)) P.axis
    (∀ i < m, ∀ p q, p ∈ Λ → q ∈ Λ → p ≠ 0 → q ≠ 0 → Kernel.kernelReal ρ L p q ≤ chain.C i) →
    (∑ l ∈ carrier K N, weight ρ L l * ‖U l‖) ≤ K0 →
    (∑ l ∈ carrier K N, weight ρ L l * ‖Residual.diagonal nu L U l‖) ≤ G →
    (∀ i < m, Residual.majorant (carrier K N) ρ L 0
      (cellCoefficients K phi (cellWidth T M) r (cell i)) ≤ (chain.step i).V) →
    (∀ i < m, Residual.majorant (carrier K N) ρ L 1
      (cellCoefficients K phi (cellWidth T M) r (cell i)) ≤ (chain.step i).D) →
    (∀ i < m, Residual.majorant (carrier K N ∪ Residual.sumCarrier (carrier K N) (carrier K N)) ρ L 0
      (Residual.residualCoefficients nu L (cellWidth T M) U
        (cellCoefficients K phi (cellWidth T M) r (cell i))) ≤ (chain.step i).ε) →
    (∀ i < m, (chain.step i).V + (chain.step i).b ≤ K0) →
    Mild.J nu δ ≤ Jd → K0 + δ * G + Jd * B ^ 2 ≤ B → 2 * B * Jd < 1 →
    InS 0 L f →
    J ⊆ carrier K N →
    (∀ c : Fin M, ∀ j ∈ J, cellAmplitude K phi T r c j ≤ amp c j) →
    (∀ j ∈ Λ, j ≠ 0 → ‖kappa L j‖ < cutoff → j ∈ inputs) →
    (∀ i < m, 0 ≤ K₀ i ∧ HeatRow.MultiplierBound Λ L a ρ nu ((T : ℝ) - chain.time (i + 1)) 0 (K₀ i)) →
    (∀ i < m, 0 ≤ K₁ i ∧ HeatRow.MultiplierBound Λ L a ρ nu ((T : ℝ) - chain.time (i + 1)) 1 (K₁ i)) →
    (∀ i < m, ∀ j ∈ inputs, projectedCoeff Λ L a ρ nu ((T : ℝ) - chain.time (i + 1))
      (amp (cell i)) J j ≤ finiteHi i) →
    (∀ i < m, ∀ j ∈ J, 0 ≤ ext₁ i j ∧ RestrictedMultiplierBound Λ L a ρ nu
      ((T : ℝ) - chain.time (i + 1)) (shiftedCut L cutoff j) 1 (ext₁ i j)) →
    (∀ i < m, let coeff := cellCoefficients K phi (cellWidth T M) r (cell i)
      HeatMixedTerminal.substepCost (chain.time i) (chain.time (i + 1)) (min (chain.step i).b (chain.step (i + 1)).r)
        (Residual.majorant (carrier K N \ J) ρ L 0 coeff)
        (Residual.majorant (carrier K N \ J) ρ L 1 coeff) (K₀ i) (K₁ i)
        (max (finiteHi i) (projectedExterior L ρ (amp (cell i)) (ext₁ i) J)) ≤ NL i) →
    HeatRowReal.TerminalEstimate (K := K) phi A L nu ρ B T r chain P f NL DF lo W amplitude decay := by
  intro L U v Λ a kernel_bound initial_bound source velocity damping residual ceiling kernel selfMap contraction
    forcing_pressure selected_modes amplitudes covers mult₀ mult₁ finite exterior cost
  refine HeatRowReal.exists_through_original_rows_of_nonlinear_control order determinant phi A lengths positive
    horizon cells r nodal initial nu ρ δ B G K0 Jd viscous radius length chain start finish cell lower upper P
    kernel_bound initial_bound source velocity damping residual ceiling kernel selfMap contraction forcing_pressure ?_
  intro i hi
  have amp₀ (j : Mode) (hj : j ∈ J) : 0 ≤ amp (cell i) j :=
    (Finset.sum_nonneg fun _ _ => norm_nonneg _).trans (amplitudes (cell i) j hj)
  obtain ⟨nonneg, control⟩ := selected_control_of_input_table inputs radius.le viscous.le
    (fun _ hj => carrier_lattice K N (selected_modes hj)) amp₀ covers (finite i hi) (exterior i hi)
  exact cell_nonlinear_control_of_selected phi horizon cells r (cell i) radius.le viscous.le J (amp (cell i))
    (Icc_subset_Icc (lower i hi) ((chain.consecutive i hi).trans_le (upper i hi)))
    (amplitudes (cell i)) (mult₀ i hi).1 (mult₁ i hi).1 (mult₀ i hi).2 (mult₁ i hi).2
    nonneg control (cost i hi)

end Navier.Stokes3Analytic.Observation.HeatMixedProjectedTerminal

/-- info: 'Navier.Stokes3Analytic.Observation.HeatMixedProjectedTerminal.selected_control_of_input_table' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Stokes3Analytic.Observation.HeatMixedProjectedTerminal.selected_control_of_input_table

/-- info: 'Navier.Stokes3Analytic.Observation.HeatMixedProjectedTerminal.exists_through_original_rows' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Stokes3Analytic.Observation.HeatMixedProjectedTerminal.exists_through_original_rows

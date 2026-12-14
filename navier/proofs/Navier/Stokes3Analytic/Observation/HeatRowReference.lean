import Navier.Stokes3Analytic.Observation.HeatRow

/-! The terminal normal traction error for the original Hermite reference. -/

namespace Navier.Stokes3Analytic.Observation.HeatRowReference

open Set MeasureTheory Bilinear Mild Trace Pressure HeatIntegral HeatTerminal
open Reference Reference.Supplier

/-- The two frozen multiplier bounds give the nonlinear cost of a continuation substep. -/
def substepCost (s t V D R M₀ M₁ : ℝ) : ℝ :=
  (t - s) * ((V + R) * R * M₁ + D * R * M₀)

/-- Data about the actual solution available on a closed observation substep. -/
structure NonlinearSubstep (Λ : AddSubgroup Mode) (L : Lengths)
    (ρ nu s t T R : ℝ) (u v : ℝ → Coeff) : Prop where
  ordered : s ≤ t
  integrable : HeatTerminal.IntegrableOn nu L T (HeatReference.nonlinear L u v) s t
  solenoidal_u : ∀ τ ∈ Icc s t, Solenoidal L (u τ)
  solenoidal_v : ∀ τ ∈ Icc s t, Solenoidal L (v τ)
  finite_u : ∀ τ ∈ Icc s t, InX ρ L (u τ)
  finite_v : ∀ τ ∈ Icc s t, InX ρ L (v τ)
  moment_v : ∀ τ ∈ Icc s t, InH ρ L (v τ)
  supported_error : ∀ τ ∈ Icc s t, Lattice.Supported Λ (u τ - v τ)
  meanZero_error : ∀ τ ∈ Icc s t, MeanZero (u τ - v τ)
  error_bound : ∀ τ ∈ Icc s t, normRho ρ L (u τ - v τ) ≤ R

/-- An observation cost that applies to any solution with the given substep data. -/
def NonlinearControl (Λ : AddSubgroup Mode) (L : Lengths) (a : Coeff)
    (ρ nu s t T R G : ℝ) (v : ℝ → Coeff) : Prop :=
  ∀ u, NonlinearSubstep Λ L ρ nu s t T R u v →
    let z := heatIntegral nu L T s t (HeatReference.nonlinear L u v)
    Summable (fun l => HeatRow.rowWeight Λ L a l * ‖z l‖) ∧ HeatRow.rowMass Λ L a z ≤ G

/-- The defect contribution of a closed Hermite cell, over the full signed catalogue. -/
noncomputable def cellCost (K : IntMatrix) (N : ℕ) (nu h : ℝ) (lo W B E : Mode → ℝ) : ℝ :=
  ∑ l ∈ carrier K (2 * N), W l * (B l * E l * HeatDefect.cellFactor (nu * lo l ^ 2) h)

private theorem cell_defect_control {K : IntMatrix} {N M : ℕ} (order : 1 ≤ N) (determinant : K.det ≠ 0)
    (phi : Fin 3 → ℚ) (A : Fin 3 → Fin 3 → ℚ) (nu : ℝ) (L : Lengths) {T : ℚ}
    (horizon : 0 < T) (cells : 0 < M) (r : Rows N M) (P : Patch) (c : Fin M)
    (viscosity : 0 ≤ nu) {lo W B E : Mode → ℝ} {cost : ℝ} :
    let v := reference K phi T r
    let a := row nu L P (v (T : ℝ)) P.axis
    let p := HeatReference.cellPartition horizon cells
    let J := carrier K (2 * N)
    (∀ l ∈ J, 0 ≤ lo l ∧ lo l ≤ ‖kappa L l‖) →
    (∀ l ∈ J, ‖leray L l (a l)‖ ≤ W l) →
    (∀ l ∈ J, HeatReference.defectCoefficientMass K phi A nu L T r c l ≤ B l) →
    (∀ l ∈ J, Real.exp (-(nu * lo l ^ 2 * ((T : ℝ) - p.node (c.val + 1)))) ≤ E l) →
    cellCost K N nu (cellWidth T M) lo W B E ≤ cost →
    let z := heatIntegral nu L (T : ℝ) (p.node c.val) (p.node (c.val + 1)) (HeatReference.defect K phi A nu L T r)
    Summable (fun l => HeatRow.rowWeight (Lattice.latticeOf K) L a l * ‖z l‖) ∧
      HeatRow.rowMass (Lattice.latticeOf K) L a z ≤ cost := by
  intro v a p J lower row_bound amplitude decay cost_le z
  have final := (p.monotone (Nat.succ_le_of_lt c.isLt) (mem_Iic.mpr le_rfl)
    (Nat.succ_le_of_lt c.isLt)).trans_eq p.finish
  have width : p.node (c.val + 1) - p.node c.val = cellWidth T M := by
    change ((c.val + 1 : ℕ) : ℝ) * cellWidth T M - (c : ℕ) * cellWidth T M = cellWidth T M
    push_cast
    ring
  have projected (l : Mode) (hl : l ∈ J) : HeatRow.rowWeight (Lattice.latticeOf K) L a l ≤ W l := by
    rw [HeatRow.rowWeight, Set.indicator_of_mem (carrier_lattice K (2 * N) hl)]
    exact row_bound l hl
  obtain ⟨finite, bound⟩ := HeatRow.defect_integral_rowMass J (Λ := Lattice.latticeOf K) (a := a)
    (d := HeatReference.defect K phi A nu L T r) viscosity (p.ordered c.isLt) final
    (reference_residual_continuousOn_cell K phi A nu L horizon cells r c)
    (fun τ _ l hl => reference_residual_catalogue order determinant phi A nu L T r τ l hl)
    lower projected (fun τ time l hl =>
      (HeatReference.defect_coefficient_le K phi A nu L horizon cells r c time l).trans (amplitude l hl)) decay
  exact ⟨finite, bound.trans (by simpa only [width, cellCost] using cost_le)⟩

/-- A nonlinear observation cost and the original Hermite defect supply the
frozen terminal normal bound, with one diagonal pressure term. -/
theorem terminal_normal_le_of_nonlinear_control {K : IntMatrix} {N M n : ℕ}
    (order : 1 ≤ N) (determinant : K.det ≠ 0)
    (phi : Fin 3 → ℚ) (A : Fin 3 → Fin 3 → ℚ) (lengths : Fin 3 → ℚ) (positive : ∀ i, 0 < lengths i)
    {T : ℚ} (horizon : 0 < T) (cells : 0 < M) (r : Rows N M) (nodal : NodalSolenoidal K lengths r)
    (initial : InitialNodes A r) {nu ρ bound rt : ℝ} (viscosity : 0 ≤ nu) (radius : 0 < ρ) (P : Patch)
    {u : ℝ → Coeff} {f : Scalar} (p : Partition (T : ℝ) n) (cell : ℕ → Fin M)
    (placement : ∀ i < n, Icc (p.node i) (p.node (i + 1)) ⊆
      Icc (((cell i).val : ℕ) * cellWidth T M) (((cell i).val + 1 : ℕ) * cellWidth T M))
    {R G C : ℕ → ℝ} {lo : Mode → ℝ} {W amplitude decay : Fin M → Mode → ℝ} :
    let L := rationalLengths lengths positive
    let v := reference K phi T r
    let Λ := Lattice.latticeOf K
    let a := row nu L P (v (T : ℝ)) P.axis
    let J := carrier K (2 * N)
    Gluing.Solves nu ρ L bound (initialField K phi A) (Residual.forcing nu L (initialField K phi A)) (T : ℝ) u →
    (∀ τ ∈ Icc 0 (T : ℝ), Lattice.Supported Λ (u τ)) → InS 0 L f →
    normRho ρ L (u (T : ℝ) - v (T : ℝ)) ≤ rt →
    (∀ i < n, ∀ τ ∈ Icc (p.node i) (p.node (i + 1)), normRho ρ L (u τ - v τ) ≤ R i) →
    (∀ i < n, NonlinearControl Λ L a ρ nu (p.node i) (p.node (i + 1)) (T : ℝ) (R i) (G i) v) →
    (∀ l ∈ J, 0 ≤ lo l ∧ lo l ≤ ‖kappa L l‖) →
    (∀ c : Fin M, ∀ l ∈ J, ‖leray L l (a l)‖ ≤ W c l) →
    (∀ c : Fin M, ∀ l ∈ J, HeatReference.defectCoefficientMass K phi A nu L T r c l ≤ amplitude c l) →
    (∀ c : Fin M, ∀ l ∈ J, Real.exp (-(nu * lo l ^ 2 * ((T : ℝ) - (c.val + 1 : ℕ) * cellWidth T M))) ≤ decay c l) →
    (∀ c : Fin M, cellCost K N nu (cellWidth T M) lo (W c) (amplitude c) (decay c) ≤ C c.val) →
    ‖(traction nu L P (u (T : ℝ)) (pressure L (u (T : ℝ)) (u (T : ℝ)) + f) -
      traction nu L P (v (T : ℝ)) (pressure L (v (T : ℝ)) (v (T : ℝ)) + f)) P.axis‖ ≤
      ((∑ i ∈ Finset.range n, G i) + ∑ j ∈ Finset.range M, C j) + P.area * (1 / 2 * rt ^ 2) := by
  intro L v Λ a J sol supported forcing_pressure terminal_error error nonlinear_control
    lower row_bound amplitude_le decay_le defect_cost
  let forcing := Residual.forcing nu L (initialField K phi A)
  let d := HeatReference.defect K phi A nu L T r
  let g := HeatReference.nonlinear L u v
  let c := HeatReference.cellPartition horizon cells
  have sub (i : ℕ) (hi : i < n) : Icc (p.node i) (p.node (i + 1)) ⊆ Icc 0 (T : ℝ) :=
    (placement i hi).trans (cell_subset_horizon horizon cells (cell i))
  have pu : PathIn ρ L (T : ℝ) u := sol.1
  have pv : PathIn ρ L (T : ℝ) v := reference_pathIn K phi T r ρ L
  have su : ∀ τ ∈ Icc 0 (T : ℝ), Solenoidal L (u τ) := fun τ hτ => (sol.2 τ hτ).2.2.1
  have sv : ∀ τ ∈ Icc 0 (T : ℝ), Solenoidal L (v τ) := fun _ hτ =>
    reference_solenoidal phi lengths positive horizon cells r nodal hτ
  have eu : ∀ τ ∈ Icc 0 (T : ℝ), u τ = Local.mild nu L (initialField K phi A) forcing u τ :=
    fun τ hτ => (sol.2 τ hτ).2.2.2.2
  obtain ⟨_, au⟩ := Error.exists_admissible radius.le pu su
  obtain ⟨_, av⟩ := Error.exists_admissible radius.le pv sv
  have cg (l : Mode) : ContinuousOn (fun τ => g τ l) (Icc 0 (T : ℝ)) := by
    apply ((av.continuousOn_B l).sub (au.continuousOn_B l)).congr
    intro τ hτ
    exact (congrFun (Error.B_error radius.le (su τ hτ) (sv τ hτ) (pu.inX hτ) (pv.inX hτ)) l).symm
  have cd (j : Fin M) (l : Mode) : ContinuousOn (fun τ => d τ l) (Icc (c.node j.val) (c.node (j.val + 1))) :=
    reference_residual_continuousOn_cell K phi A nu L horizon cells r j l
  have at_terminal : (T : ℝ) ∈ Icc 0 (T : ℝ) := ⟨p.nonneg, le_rfl⟩
  have initial_eq : u 0 = v 0 := by
    rw [eu 0 ⟨le_rfl, p.nonneg⟩, Gluing.mild_zero]
    exact (reference_initial order K phi A horizon cells r initial).symm
  have duhamel (i : ℕ) (hi : i < n) :
      Error.Duhamel nu L (p.node i) (p.node (i + 1)) (u - v) (g - d) := by
    have inside := sub i hi
    have a₀ := (inside ⟨le_rfl, p.ordered hi⟩).1
    have bT := (inside ⟨p.ordered hi, le_rfl⟩).2
    exact Error.coeff_error (g := forcing) radius.le (fun _ hτ => pu.inX (inside hτ))
      (fun _ hτ => pv.inX (inside hτ)) (fun τ hτ => su τ (inside hτ)) (fun τ hτ => sv τ (inside hτ))
      (fun _ => continuousOn_const) (fun l => (au.continuousOn_B l).mono inside)
      (fun l => (av.continuousOn_B l).mono inside) (fun l => (cd (cell i) l).mono (placement i hi))
      (Error.duhamel_of_mild (fun _ => continuousOn_const) au.continuousOn_B eu a₀ bT)
      (fun l s _ t _ _ => reference_duhamel K phi A nu L T r s t l)
  have ig (i : ℕ) (hi : i < n) : HeatTerminal.IntegrableOn nu L (T : ℝ) g (p.node i) (p.node (i + 1)) :=
    integrableOn_of_continuous (p.ordered hi) (fun l => (cg l).mono (sub i hi))
  refine HeatRow.terminal_normal_le (Λ := Λ) P p c viscosity radius initial_eq duhamel ig
    (fun i hi => integrableOn_of_continuous (c.ordered hi) (cd ⟨i, hi⟩))
    (pu.inX at_terminal) (pv.inX at_terminal) forcing_pressure (su _ at_terminal) (sv _ at_terminal)
    (sol.2 _ at_terminal).2.1 (reference_meanZero determinant phi T r _)
    (supported _ at_terminal) (reference_lattice K phi T r _) terminal_error ?_ ?_
  · intro i hi
    have inside := sub i hi
    exact nonlinear_control i hi u ⟨p.ordered hi, ig i hi, fun τ hτ => su τ (inside hτ),
      fun τ hτ => sv τ (inside hτ), fun _ hτ => pu.inX (inside hτ), fun _ hτ => pv.inX (inside hτ),
      fun _ _ => FinitePath.inH (packet_onCarrier K N _) ρ L,
      fun τ hτ => (supported τ (inside hτ)).sub (reference_lattice K phi T r τ),
      fun τ hτ => Local.MeanZero.sub (sol.2 τ (inside hτ)).2.1 (reference_meanZero determinant phi T r τ),
      error i hi⟩
  · intro j hj
    exact cell_defect_control order determinant phi A nu L horizon cells r P ⟨j, hj⟩ viscosity
      lower (row_bound _) (amplitude_le _) (decay_le _) (defect_cost _)

/-- Apply the frozen terminal normal row to the actual nonlinear error and finite
Hermite defect. The diagonal pressure term uses the terminal analytic radius once. -/
theorem terminal_normal_le {K : IntMatrix} {N M n : ℕ} (order : 1 ≤ N) (determinant : K.det ≠ 0)
    (phi : Fin 3 → ℚ) (A : Fin 3 → Fin 3 → ℚ) (lengths : Fin 3 → ℚ) (positive : ∀ i, 0 < lengths i)
    {T : ℚ} (horizon : 0 < T) (cells : 0 < M) (r : Rows N M) (nodal : NodalSolenoidal K lengths r)
    (initial : InitialNodes A r) {nu ρ bound rt : ℝ} (viscosity : 0 ≤ nu) (radius : 0 < ρ) (P : Patch)
    {u : ℝ → Coeff} {f : Scalar} (p : Partition (T : ℝ) n) (cell : ℕ → Fin M)
    (placement : ∀ i < n, Icc (p.node i) (p.node (i + 1)) ⊆
      Icc (((cell i).val : ℕ) * cellWidth T M) (((cell i).val + 1 : ℕ) * cellWidth T M))
    {V D R M₀ M₁ G C : ℕ → ℝ} {lo : Mode → ℝ} {W amplitude decay : Fin M → Mode → ℝ} :
    let L := rationalLengths lengths positive
    let v := reference K phi T r
    let Λ := Lattice.latticeOf K
    let a := row nu L P (v (T : ℝ)) P.axis
    let J := carrier K (2 * N)
    Gluing.Solves nu ρ L bound (initialField K phi A) (Residual.forcing nu L (initialField K phi A)) (T : ℝ) u →
    (∀ τ ∈ Icc 0 (T : ℝ), Lattice.Supported Λ (u τ)) → InS 0 L f →
    normRho ρ L (u (T : ℝ) - v (T : ℝ)) ≤ rt →
    (∀ i < n, Residual.majorant (carrier K N) ρ L 0 (cellCoefficients K phi (cellWidth T M) r (cell i)) ≤ V i) →
    (∀ i < n, Residual.majorant (carrier K N) ρ L 1 (cellCoefficients K phi (cellWidth T M) r (cell i)) ≤ D i) →
    (∀ i < n, ∀ τ ∈ Icc (p.node i) (p.node (i + 1)), normRho ρ L (u τ - v τ) ≤ R i) →
    (∀ i < n, 0 ≤ M₀ i ∧ HeatRow.MultiplierBound Λ L a ρ nu ((T : ℝ) - p.node (i + 1)) 0 (M₀ i)) →
    (∀ i < n, 0 ≤ M₁ i ∧ HeatRow.MultiplierBound Λ L a ρ nu ((T : ℝ) - p.node (i + 1)) 1 (M₁ i)) →
    (∀ i < n, substepCost (p.node i) (p.node (i + 1)) (V i) (D i) (R i) (M₀ i) (M₁ i) ≤ G i) →
    (∀ l ∈ J, 0 ≤ lo l ∧ lo l ≤ ‖kappa L l‖) →
    (∀ c : Fin M, ∀ l ∈ J, ‖leray L l (a l)‖ ≤ W c l) →
    (∀ c : Fin M, ∀ l ∈ J, HeatReference.defectCoefficientMass K phi A nu L T r c l ≤ amplitude c l) →
    (∀ c : Fin M, ∀ l ∈ J, Real.exp (-(nu * lo l ^ 2 * ((T : ℝ) - (c.val + 1 : ℕ) * cellWidth T M))) ≤ decay c l) →
    (∀ c : Fin M, cellCost K N nu (cellWidth T M) lo (W c) (amplitude c) (decay c) ≤ C c.val) →
    ‖(traction nu L P (u (T : ℝ)) (pressure L (u (T : ℝ)) (u (T : ℝ)) + f) -
      traction nu L P (v (T : ℝ)) (pressure L (v (T : ℝ)) (v (T : ℝ)) + f)) P.axis‖ ≤
      ((∑ i ∈ Finset.range n, G i) + ∑ j ∈ Finset.range M, C j) + P.area * (1 / 2 * rt ^ 2) := by
  intro L v Λ a J sol supported forcing_pressure terminal_error velocity derivative error
    multiplier₀ multiplier₁ nonlinear_cost lo_bound row_bound amplitude_le decay_le defect_cost
  refine terminal_normal_le_of_nonlinear_control order determinant phi A lengths positive horizon cells r nodal initial
    viscosity radius P p cell placement sol supported forcing_pressure terminal_error error ?_
    lo_bound row_bound amplitude_le decay_le defect_cost
  intro i hi z ctx
  have cell_bounds (τ : ℝ) (hτ : τ ∈ Icc (p.node i) (p.node (i + 1))) :=
    reference_cell_bounds K phi ρ L horizon cells r (cell i) (placement i hi hτ)
  obtain ⟨finite, bound⟩ := HeatRow.nonlinear_integral_rowMass (a := a) radius.le viscosity ctx.ordered
    ctx.integrable ctx.solenoidal_v ctx.solenoidal_u ctx.finite_v ctx.finite_u ctx.moment_v
    (fun τ hτ => (cell_bounds τ hτ).1.trans (velocity i hi))
    (fun τ hτ => (cell_bounds τ hτ).2.1.trans (derivative i hi)) ctx.error_bound
    (multiplier₀ i hi).1 (multiplier₁ i hi).1 (multiplier₀ i hi).2 (multiplier₁ i hi).2
  exact ⟨finite, bound.trans (nonlinear_cost i hi)⟩

end Navier.Stokes3Analytic.Observation.HeatRowReference

/-- info: 'Navier.Stokes3Analytic.Observation.HeatRowReference.terminal_normal_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Stokes3Analytic.Observation.HeatRowReference.terminal_normal_le

/-- info: 'Navier.Stokes3Analytic.Observation.HeatRowReference.terminal_normal_le_of_nonlinear_control' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Stokes3Analytic.Observation.HeatRowReference.terminal_normal_le_of_nonlinear_control

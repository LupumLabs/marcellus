import Navier.Stokes3Analytic.Observation.HeatTerminal
import Navier.Stokes3Analytic.Reference.Supplier

/-! The terminal tangential estimate for the reconstructed Hermite reference. -/

namespace Navier.Stokes3Analytic.Observation.HeatReference

open Set MeasureTheory Bilinear Mild Trace HeatBilinear HeatIntegral HeatTerminal
open Reference Reference.Supplier

/-- The original Hermite cells are independent of the continuation substeps. -/
noncomputable def cellPartition {T : ℚ} {M : ℕ} (horizon : 0 < T) (cells : 0 < M) :
    Partition (T : ℝ) M where
  node i := (i : ℝ) * cellWidth T M
  monotone := fun _ _ _ _ order => mul_le_mul_of_nonneg_right (by exact_mod_cast order)
    (cellWidth_pos horizon cells).le
  start := by simp
  finish := cellWidth_horizon T cells

/-- The signed nonlinear source in `Error.coeff_error`. -/
noncomputable def nonlinear (L : Lengths) (u v : ℝ → Coeff) : ℝ → Coeff := fun t =>
  let e := u t - v t
  Neg.neg (B L e e + B L e (v t) + B L (v t) e)

/-- Freeze the heat peaks at the outgoing substep lag. -/
noncomputable def nonlinearMajorant (ρ nu lag V D R : ℝ) : ℝ :=
  (V + R) * R * peakWeight 2 ρ (nu * lag) + D * R * peakWeight 1 ρ (nu * lag)

private theorem peakWeight_anti {p : ℕ} (order : 0 < p) {ρ a b : ℝ} (radius : 0 < ρ)
    (nonneg : 0 ≤ a) (heat : a ≤ b) : peakWeight p ρ b ≤ peakWeight p ρ a := by
  let q := HeatWeight.peak p ρ b
  have q_nonneg : 0 ≤ q := (HeatWeight.peak_pos order radius).le
  have exponent : -ρ * q - b * q ^ 2 ≤ -ρ * q - a * q ^ 2 :=
    sub_le_sub_left (mul_le_mul_of_nonneg_right heat (sq_nonneg q)) _
  calc
    _ ≤ q ^ p * Real.exp (-ρ * q - a * q ^ 2) :=
      mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr exponent) (pow_nonneg q_nonneg _)
    _ ≤ _ := HeatWeight.le_peak order radius nonneg q_nonneg

private theorem nonlinear_solenoidal (L : Lengths) (u v : ℝ → Coeff) (τ : ℝ) :
    Solenoidal L (nonlinear L u v τ) := by
  let e := u τ - v τ
  have solenoidal := Local.Solenoidal.add (Local.Solenoidal.add (B_solenoidal L e e)
    (B_solenoidal L e (v τ))) (B_solenoidal L (v τ) e)
  intro l
  simpa only [nonlinear, Pi.neg_apply, PiLp.neg_apply, mul_neg, Finset.sum_neg_distrib, neg_eq_zero]
    using solenoidal l

/-- A substep's analytic error budget controls the integral of its actual nonlinear source. -/
theorem nonlinear_control {ρ nu s t T V D R G : ℝ} (radius : 0 < ρ) (viscosity : 0 ≤ nu)
    (order : s ≤ t) (terminal : t ≤ T) {L : Lengths} {u v : ℝ → Coeff}
    (fu : ∀ τ ∈ Icc s t, InX ρ L (u τ)) (fv : ∀ τ ∈ Icc s t, InX ρ L (v τ))
    (su : ∀ τ ∈ Icc s t, Solenoidal L (u τ)) (sv : ∀ τ ∈ Icc s t, Solenoidal L (v τ))
    (cont : ∀ l, ContinuousOn (fun τ => nonlinear L u v τ l) (Icc s t))
    (mv : ∀ τ ∈ Icc s t, InH ρ L (v τ))
    (velocity : ∀ τ ∈ Icc s t, normRho ρ L (v τ) ≤ V)
    (derivative : ∀ τ ∈ Icc s t, H ρ L (v τ) ≤ D)
    (error : ∀ τ ∈ Icc s t, normRho ρ L (u τ - v τ) ≤ R)
    (cost : (t - s) * nonlinearMajorant ρ nu (T - t) V D R ≤ G) :
    let z := heatIntegral nu L T s t (nonlinear L u v)
    InH 0 L z ∧ Solenoidal L z ∧ H 0 L z ≤ G := by
  let M := nonlinearMajorant ρ nu (T - t) V D R
  refine HeatTerminal.nonlinear_control (M := fun _ => M) order cont
    (fun τ _ => nonlinear_solenoidal L u v τ) intervalIntegrable_const ?_ ?_
  · intro τ hτ
    have lag : T - t ≤ T - τ := sub_le_sub_left hτ.2 T
    have lag_nonneg : 0 ≤ T - t := sub_nonneg.mpr terminal
    have at_time := nonlinear_moment radius viscosity (lag_nonneg.trans lag) (sv τ hτ)
      (Mild.Solenoidal.sub (su τ hτ) (sv τ hτ)) (fv τ hτ) ((fu τ hτ).sub (fv τ hτ))
      (mv τ hτ) (velocity τ hτ) (error τ hτ) (derivative τ hτ)
    have V₀ := (normRho_nonneg ρ L (v τ)).trans (velocity τ hτ)
    have R₀ := (normRho_nonneg ρ L (u τ - v τ)).trans (error τ hτ)
    have H₀ : 0 ≤ H ρ L (v τ) := tsum_nonneg fun l => by positivity [weight_pos ρ L l]
    have D₀ := H₀.trans (derivative τ hτ)
    have decrease (p : ℕ) (hp : 0 < p) := peakWeight_anti hp radius (mul_nonneg viscosity lag_nonneg)
      (mul_le_mul_of_nonneg_left lag viscosity)
    have bound := at_time.2.trans (add_le_add
      (mul_le_mul_of_nonneg_left (decrease 2 (by decide)) (mul_nonneg (add_nonneg V₀ R₀) R₀))
      (mul_le_mul_of_nonneg_left (decrease 1 (by decide)) (mul_nonneg D₀ R₀)))
    simpa only [nonlinear, InH, H, S, Pi.neg_apply, smul_neg, norm_neg, M, nonlinearMajorant]
      using And.intro at_time.1 bound
  · simpa only [intervalIntegral.integral_const, smul_eq_mul, M] using cost

/-- The actual momentum defect against the original initial field and reference. -/
noncomputable def defect {N M : ℕ} (K : IntMatrix) (phi : Fin 3 → ℚ) (A : Fin 3 → Fin 3 → ℚ)
    (nu : ℝ) (L : Lengths) (T : ℚ) (r : Rows N M) : ℝ → Coeff :=
  Residual.actual nu L (initialField K phi A) (reference K phi T r) (referenceRate K phi T r)

/-- A mode's uniform coefficient majorant on its original Hermite cell. -/
noncomputable def defectCoefficientMass {N M : ℕ} (K : IntMatrix) (phi : Fin 3 → ℚ)
    (A : Fin 3 → Fin 3 → ℚ) (nu : ℝ) (L : Lengths) (T : ℚ) (r : Rows N M) (c : Fin M) (l : Mode) : ℝ :=
  ∑ j, ‖Residual.residualCoefficients nu L (cellWidth T M) (initialField K phi A)
    (cellCoefficients K phi (cellWidth T M) r c) j l‖

theorem defect_coefficient_le {N M : ℕ} (K : IntMatrix) (phi : Fin 3 → ℚ) (A : Fin 3 → Fin 3 → ℚ)
    (nu : ℝ) (L : Lengths) {T : ℚ} (horizon : 0 < T) (cells : 0 < M) (r : Rows N M)
    (c : Fin M) {τ : ℝ} (time : τ ∈ Icc ((c : ℕ) * cellWidth T M) ((c.val + 1 : ℕ) * cellWidth T M))
    (l : Mode) : ‖defect K phi A nu L T r τ l‖ ≤ defectCoefficientMass K phi A nu L T r c l := by
  have endpoint : ((c.val + 1 : ℕ) : ℝ) * cellWidth T M = (c : ℕ) * cellWidth T M + cellWidth T M := by
    push_cast
    ring
  rw [defect, reference_residual_on_cell K phi A nu L horizon cells r c time]
  exact Residual.polynomial_norm_le _
    (Residual.cellCoordinate_inside (cellWidth_pos horizon cells) ⟨time.1, by simpa only [endpoint] using time.2⟩) l

private theorem actual_solenoidal {nu : ℝ} {L : Lengths} {U : Coeff} {v vt : ℝ → Coeff} {τ : ℝ}
    (sU : Solenoidal L U) (sv : Solenoidal L (v τ)) (srate : Solenoidal L (vt τ)) :
    Solenoidal L (Residual.actual nu L U v vt τ) := by
  have diff := Mild.Solenoidal.sub sv sU
  have diagonal : Solenoidal L (Residual.diagonal nu L (v τ - U)) := fun l => by
    simp only [Residual.diagonal, PiLp.smul_apply, smul_eq_mul]
    simp_rw [mul_left_comm (((kappa L l _) : ℝ) : ℂ)]
    rw [← Finset.mul_sum, diff l, mul_zero]
  exact Local.Solenoidal.add (Local.Solenoidal.add srate diagonal) (B_solenoidal L _ _)

/-- The original closed cell satisfies the modewise defect estimate with the complete signed catalogue. -/
theorem cell_defect_control {K : IntMatrix} {N M : ℕ} (order : 1 ≤ N) (determinant : K.det ≠ 0)
    (phi : Fin 3 → ℚ) (A : Fin 3 → Fin 3 → ℚ) (lengths : Fin 3 → ℚ) (positive : ∀ i, 0 < lengths i)
    {T : ℚ} (horizon : 0 < T) (cells : 0 < M) (r : Rows N M) (nodal : NodalSolenoidal K lengths r)
    (initial : InitialNodes A r) {nu cost : ℝ} (viscosity : 0 ≤ nu) (P : Patch) (c : Fin M)
    {lo hi W B E : Mode → ℝ} :
    let L := rationalLengths lengths positive
    let s := (c : ℕ) * cellWidth T M
    let t := (c.val + 1 : ℕ) * cellWidth T M
    let J := carrier K (2 * N)
    (∀ l ∈ J, 0 ≤ lo l ∧ lo l ≤ ‖kappa L l‖) → (∀ l ∈ J, ‖kappa L l‖ ≤ hi l) →
    (∀ l ∈ J, ‖patchIntegral L P l‖ ≤ W l) → (∀ l ∈ J, defectCoefficientMass K phi A nu L T r c l ≤ B l) →
    (∀ l ∈ J, Real.exp (-(nu * lo l ^ 2 * ((T : ℝ) - t))) ≤ E l) →
    (nu * ∑ l ∈ J, W l * hi l * B l * E l * HeatDefect.cellFactor (nu * lo l ^ 2) (cellWidth T M)) ≤ cost →
    let z := heatIntegral nu L (T : ℝ) s t (defect K phi A nu L T r)
    InH 0 L z ∧ Solenoidal L z ∧ ‖observe nu L P z‖ ≤ cost := by
  dsimp only
  intro lower upper patch amplitude decay cost_le
  let p := cellPartition horizon cells
  have le := p.ordered c.isLt
  have final := (p.monotone (Nat.succ_le_of_lt c.isLt) (mem_Iic.mpr le_rfl)
    (Nat.succ_le_of_lt c.isLt)).trans_eq p.finish
  have width : ((c.val + 1 : ℕ) : ℝ) * cellWidth T M - (c : ℕ) * cellWidth T M = cellWidth T M := by
    push_cast
    ring
  have sU := (initialField_properties order determinant phi A lengths positive horizon cells r nodal initial).2.2
  refine HeatTerminal.defect_control P (carrier K (2 * N)) (B := B) viscosity le final
    (reference_residual_continuousOn_cell K phi A nu _ horizon cells r c) ?_ ?_ lower upper patch ?_ decay ?_
  · intro τ time
    obtain ⟨sv, st⟩ := reference_solenoidal_on_cell phi lengths positive horizon cells r nodal c.isLt time
    exact actual_solenoidal sU sv st
  · exact fun τ _ l hl => reference_residual_catalogue order determinant phi A nu _ T r τ l hl
  · exact fun τ time l hl => (defect_coefficient_le K phi A nu _ horizon cells r c time l).trans (amplitude l hl)
  · simpa only [width] using cost_le

/-- The terminal tangential error of the actual Hermite reference against the mild solution.
Continuation budgets use the substep partition. Defect costs use the original cell partition. -/
theorem terminal_le {K : IntMatrix} {N M n : ℕ} (order : 1 ≤ N) (determinant : K.det ≠ 0)
    (phi : Fin 3 → ℚ) (A : Fin 3 → Fin 3 → ℚ) (lengths : Fin 3 → ℚ) (positive : ∀ i, 0 < lengths i)
    {T : ℚ} (horizon : 0 < T) (cells : 0 < M) (r : Rows N M) (nodal : NodalSolenoidal K lengths r)
    (initial : InitialNodes A r) {nu ρ bound : ℝ} (viscosity : 0 ≤ nu) (radius : 0 < ρ) (P : Patch)
    {u : ℝ → Coeff} (p : Partition (T : ℝ) n) (cell : ℕ → Fin M)
    (placement : ∀ i < n, Icc (p.node i) (p.node (i + 1)) ⊆
      Icc (((cell i).val : ℕ) * cellWidth T M) (((cell i).val + 1 : ℕ) * cellWidth T M))
    {V D R G C : ℕ → ℝ} {lo hi W : Mode → ℝ} {amplitude decay : Fin M → Mode → ℝ} :
    let L := rationalLengths lengths positive
    let v := reference K phi T r
    let J := carrier K (2 * N)
    Gluing.Solves nu ρ L bound (initialField K phi A) (Residual.forcing nu L (initialField K phi A)) (T : ℝ) u →
    (∀ i < n, Residual.majorant (carrier K N) ρ L 0 (cellCoefficients K phi (cellWidth T M) r (cell i)) ≤ V i) →
    (∀ i < n, Residual.majorant (carrier K N) ρ L 1 (cellCoefficients K phi (cellWidth T M) r (cell i)) ≤ D i) →
    (∀ i < n, ∀ τ ∈ Icc (p.node i) (p.node (i + 1)), normRho ρ L (u τ - v τ) ≤ R i) →
    (∀ i < n, (p.node (i + 1) - p.node i) * nonlinearMajorant ρ nu ((T : ℝ) - p.node (i + 1))
      (V i) (D i) (R i) ≤ G i) →
    (∀ l ∈ J, 0 ≤ lo l ∧ lo l ≤ ‖kappa L l‖) → (∀ l ∈ J, ‖kappa L l‖ ≤ hi l) →
    (∀ l ∈ J, ‖patchIntegral L P l‖ ≤ W l) →
    (∀ c : Fin M, ∀ l ∈ J, defectCoefficientMass K phi A nu L T r c l ≤ amplitude c l) →
    (∀ c : Fin M, ∀ l ∈ J, Real.exp (-(nu * lo l ^ 2 * ((T : ℝ) - (c.val + 1 : ℕ) * cellWidth T M))) ≤ decay c l) →
    (∀ c : Fin M, (nu * ∑ l ∈ J, W l * hi l * amplitude c l * decay c l *
      HeatDefect.cellFactor (nu * lo l ^ 2) (cellWidth T M)) ≤ C c.val) →
    ‖observe nu L P (u (T : ℝ) - v (T : ℝ))‖ ≤ P.area * nu * (∑ i ∈ Finset.range n, G i) + ∑ j ∈ Finset.range M, C j := by
  intro L v J sol velocity derivative error nonlinear_cost lower upper patch amplitude_le decay_le defect_cost
  let forcing := Residual.forcing nu L (initialField K phi A)
  let d := defect K phi A nu L T r
  let g := nonlinear L u v
  let c := cellPartition horizon cells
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
  refine HeatTerminal.terminal_le (e := u - v) (g := g) (d := d) P p c viscosity ?_ ?_ ?_ ?_ ?_ ?_
  · change u 0 - v 0 = 0
    have zero : 0 ∈ Icc (0 : ℝ) (T : ℝ) := ⟨le_rfl, p.nonneg⟩
    rw [sub_eq_zero, eu 0 zero, Gluing.mild_zero]
    exact (reference_initial order K phi A horizon cells r initial).symm
  · intro i hi
    have inside := sub i hi
    have a₀ := (inside ⟨le_rfl, p.ordered hi⟩).1
    have bT := (inside ⟨p.ordered hi, le_rfl⟩).2
    exact Error.coeff_error (g := forcing) radius.le (fun _ hτ => pu.inX (inside hτ))
      (fun _ hτ => pv.inX (inside hτ)) (fun τ hτ => su τ (inside hτ)) (fun τ hτ => sv τ (inside hτ))
      (fun _ => continuousOn_const) (fun l => (au.continuousOn_B l).mono inside)
      (fun l => (av.continuousOn_B l).mono inside) (fun l => (cd (cell i) l).mono (placement i hi))
      (Error.duhamel_of_mild (fun _ => continuousOn_const) au.continuousOn_B eu a₀ bT)
      (fun l s _ t _ _ => reference_duhamel K phi A nu L T r s t l)
  · exact fun i hi => integrableOn_of_continuous (p.ordered hi) (fun l => (cg l).mono (sub i hi))
  · exact fun i hi => integrableOn_of_continuous (c.ordered hi) (cd ⟨i, hi⟩)
  · intro i hi
    have inside := sub i hi
    have bT := (inside ⟨p.ordered hi, le_rfl⟩).2
    have cell_bounds (τ : ℝ) (hτ : τ ∈ Icc (p.node i) (p.node (i + 1))) :=
      reference_cell_bounds K phi ρ L horizon cells r (cell i) (placement i hi hτ)
    exact nonlinear_control (u := u) (v := v) radius viscosity (p.ordered hi) bT
      (fun _ hτ => pu.inX (inside hτ)) (fun _ hτ => pv.inX (inside hτ))
      (fun τ hτ => su τ (inside hτ)) (fun τ hτ => sv τ (inside hτ)) (fun l => (cg l).mono inside)
      (fun _ _ => FinitePath.inH (packet_onCarrier K N _) ρ L)
      (fun τ hτ => (cell_bounds τ hτ).1.trans (velocity i hi))
      (fun τ hτ => (cell_bounds τ hτ).2.1.trans (derivative i hi)) (error i hi) (nonlinear_cost i hi)
  · intro j hj
    exact cell_defect_control order determinant phi A lengths positive horizon cells r nodal initial viscosity P ⟨j, hj⟩
      lower upper patch (amplitude_le _) (decay_le _) (defect_cost _)

end Navier.Stokes3Analytic.Observation.HeatReference

/-- info: 'Navier.Stokes3Analytic.Observation.HeatReference.nonlinear_control' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Stokes3Analytic.Observation.HeatReference.nonlinear_control

/-- info: 'Navier.Stokes3Analytic.Observation.HeatReference.defect_coefficient_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Stokes3Analytic.Observation.HeatReference.defect_coefficient_le

/-- info: 'Navier.Stokes3Analytic.Observation.HeatReference.cell_defect_control' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Stokes3Analytic.Observation.HeatReference.cell_defect_control

/-- info: 'Navier.Stokes3Analytic.Observation.HeatReference.terminal_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Stokes3Analytic.Observation.HeatReference.terminal_le

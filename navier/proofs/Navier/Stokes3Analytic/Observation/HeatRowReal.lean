import Navier.Stokes3Analytic.Observation.Excursion
import Navier.Stokes3Analytic.Observation.HeatRowReference
import Navier.Stokes3Analytic.Reference.RealContinuation

/-! The original-row real continuation and its terminal normal observation. -/

namespace Navier.Stokes3Analytic.Observation.HeatRowReal

open Set Bilinear Pressure Trace HeatTerminal HeatReference HeatRowReference
open Reference Reference.Supplier

/-- The original-cell defect data and terminal conclusion after supplying
the real continuation and the nonlinear substep costs. -/
abbrev TerminalEstimate {K : IntMatrix} {N M m : ℕ} (phi : Fin 3 → ℚ) (A : Fin 3 → Fin 3 → ℚ)
    (L : Lengths) (nu ρ B : ℝ) (T : ℚ) (r : Rows N M) (chain : Continuation.ChainC nu m)
    (P : Patch) (f : Scalar) (NL DF : ℕ → ℝ) (lo : Mode → ℝ)
    (W amplitude decay : Fin M → Mode → ℝ) : Prop :=
  let U := initialField K phi A
  let g := Residual.forcing nu L U
  let v := reference K phi T r
  let Λ := Lattice.latticeOf K
  let a := row nu L P (v (T : ℝ)) P.axis
  let J := carrier K (2 * N)
  (∀ l ∈ J, 0 ≤ lo l ∧ lo l ≤ ‖kappa L l‖) →
  (∀ c : Fin M, ∀ l ∈ J, ‖leray L l (a l)‖ ≤ W c l) →
  (∀ c : Fin M, ∀ l ∈ J, defectCoefficientMass K phi A nu L T r c l ≤ amplitude c l) →
  (∀ c : Fin M, ∀ l ∈ J,
    Real.exp (-(nu * lo l ^ 2 * ((T : ℝ) - (c.val + 1 : ℕ) * cellWidth T M))) ≤ decay c l) →
  (∀ c : Fin M, cellCost K N nu (cellWidth T M) lo (W c) (amplitude c) (decay c) ≤ DF c.val) →
  ∃ u, Gluing.Solves nu ρ L B U g (T : ℝ) u ∧
    (∀ t ∈ Icc 0 (T : ℝ), Lattice.Supported Λ (u t)) ∧
    normRho ρ L (u (T : ℝ) - v (T : ℝ)) ≤ (chain.step m).r ∧
    ‖(traction nu L P (u (T : ℝ)) (pressure L (u (T : ℝ)) (u (T : ℝ)) + f) -
      traction nu L P (v (T : ℝ)) (pressure L (v (T : ℝ)) (v (T : ℝ)) + f)) P.axis‖ ≤
      ((∑ i ∈ Finset.range m, NL i) + ∑ j ∈ Finset.range M, DF j) +
        P.area * (1 / 2 * (chain.step m).r ^ 2) ∧
    ∀ w, Mild.PathIn ρ L (T : ℝ) w →
      (∀ t ∈ Icc 0 (T : ℝ), Solenoidal L (w t)) →
      (∀ t ∈ Icc 0 (T : ℝ), w t = Local.mild nu L U g w t) →
      ∀ t ∈ Icc 0 (T : ℝ), w t = u t

/-- One lattice-supported solution realizes the chain's terminal radius and
its frozen normal-row estimate from a supplied nonlinear observation cost. -/
theorem exists_through_original_rows_of_nonlinear_control {K : IntMatrix} {N M m : ℕ} (order : 1 ≤ N)
    (determinant : K.det ≠ 0) (phi : Fin 3 → ℚ) (A : Fin 3 → Fin 3 → ℚ)
    (lengths : Fin 3 → ℚ) (positive : ∀ i, 0 < lengths i) {T : ℚ}
    (horizon : 0 < T) (cells : 0 < M) (r : Rows N M)
    (nodal : NodalSolenoidal K lengths r) (initial : InitialNodes A r)
    (nu ρ δ B G K0 Jd : ℝ) (viscous : 0 < nu) (radius : 0 < ρ) (length : 0 < δ)
    (chain : Continuation.ChainC nu m)
    (start : chain.time 0 = 0) (finish : chain.time m = (T : ℝ)) (cell : ℕ → Fin M)
    (lower : ∀ i < m, (cell i : ℕ) * cellWidth T M ≤ chain.time i)
    (upper : ∀ i < m, chain.time i + (chain.step i).h ≤ ((cell i).val + 1 : ℕ) * cellWidth T M)
    (P : Patch) {f : Scalar} {NL DF : ℕ → ℝ} {lo : Mode → ℝ}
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
    (∀ i < m, NonlinearControl Λ L a ρ nu (chain.time i) (chain.time (i + 1)) (T : ℝ)
      (min (chain.step i).b (chain.step (i + 1)).r) (NL i) v) →
    TerminalEstimate (K := K) phi A L nu ρ B T r chain P f NL DF lo W amplitude decay := by
  intro L U v Λ a kernel_bound initial_bound source velocity damping residual ceiling kernel selfMap contraction
    forcing_pressure nonlinear_control
  unfold TerminalEstimate
  dsimp only
  intro qlower row_bound amplitude_le decay_le defect_cost
  obtain ⟨u, sol, supported, terminal, nodes, _, unique⟩ := RealContinuation.exists_through_original_rows
    order determinant phi A lengths positive horizon cells r nodal initial nu ρ δ B G K0 Jd viscous radius.le length
    chain start finish cell lower upper kernel_bound initial_bound source velocity damping residual ceiling
    kernel selfMap contraction
  obtain ⟨continuous, dini⟩ := RealContinuation.reference_dini_of_chain
    order determinant phi A lengths positive horizon cells r nodal initial nu ρ G viscous radius.le chain
    start cell lower upper kernel_bound source velocity damping residual le_rfl sol
  let p : Partition (T : ℝ) m :=
    ⟨chain.time, fun _ _ _ bounded ordered => chain.time_mono ordered bounded, start, finish⟩
  have end_eq (i : ℕ) (hi : i < m) : chain.time (i + 1) = chain.time i + (chain.step i).h :=
    chain.consecutive i hi
  have outgoing := error_le_outgoing_on_chain chain (R := fun t => normRho ρ L (u t - v t)) viscous
    (by simpa only [start, finish] using continuous) (fun i hi x hx q hq => by
      have endpoint := (chain.time_mono hi le_rfl).trans_eq finish
      exact dini i hi x hx (hx.2.trans_le (by simpa only [← end_eq i hi] using endpoint)) q hq)
    (nodes 0 (Nat.zero_le m))
  have placement (i : ℕ) (hi : i < m) : Icc (p.node i) (p.node (i + 1)) ⊆
      Icc ((cell i : ℕ) * cellWidth T M) (((cell i).val + 1 : ℕ) * cellWidth T M) :=
    Icc_subset_Icc (lower i hi) ((end_eq i hi).trans_le (upper i hi))
  refine ⟨u, sol, supported, terminal, ?_, unique⟩
  exact HeatRowReference.terminal_normal_le_of_nonlinear_control order determinant phi A lengths positive horizon cells
    r nodal initial viscous.le radius P p cell placement sol supported forcing_pressure terminal outgoing
    nonlinear_control qlower row_bound amplitude_le decay_le defect_cost

/-- One lattice-supported solution realizes the chain's terminal analytic
radius and the frozen normal-row estimate with its diagonal pressure term. -/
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
    (P : Patch) {f : Scalar} {M₀ M₁ NL DF : ℕ → ℝ} {lo : Mode → ℝ}
    {W amplitude decay : Fin M → Mode → ℝ} :
    let L := rationalLengths lengths positive
    let U := initialField K phi A
    let g := Residual.forcing nu L U
    let v := reference K phi T r
    let Λ := Lattice.latticeOf K
    let a := row nu L P (v (T : ℝ)) P.axis
    let J := carrier K (2 * N)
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
    (∀ i < m, 0 ≤ M₀ i ∧ HeatRow.MultiplierBound Λ L a ρ nu ((T : ℝ) - chain.time (i + 1)) 0 (M₀ i)) →
    (∀ i < m, 0 ≤ M₁ i ∧ HeatRow.MultiplierBound Λ L a ρ nu ((T : ℝ) - chain.time (i + 1)) 1 (M₁ i)) →
    (∀ i < m, substepCost (chain.time i) (chain.time (i + 1)) (chain.step i).V (chain.step i).D
      (min (chain.step i).b (chain.step (i + 1)).r) (M₀ i) (M₁ i) ≤ NL i) →
    (∀ l ∈ J, 0 ≤ lo l ∧ lo l ≤ ‖kappa L l‖) →
    (∀ c : Fin M, ∀ l ∈ J, ‖leray L l (a l)‖ ≤ W c l) →
    (∀ c : Fin M, ∀ l ∈ J, defectCoefficientMass K phi A nu L T r c l ≤ amplitude c l) →
    (∀ c : Fin M, ∀ l ∈ J,
      Real.exp (-(nu * lo l ^ 2 * ((T : ℝ) - (c.val + 1 : ℕ) * cellWidth T M))) ≤ decay c l) →
    (∀ c : Fin M, cellCost K N nu (cellWidth T M) lo (W c) (amplitude c) (decay c) ≤ DF c.val) →
    ∃ u, Gluing.Solves nu ρ L B U g (T : ℝ) u ∧
      (∀ t ∈ Icc 0 (T : ℝ), Lattice.Supported Λ (u t)) ∧
      normRho ρ L (u (T : ℝ) - v (T : ℝ)) ≤ (chain.step m).r ∧
      ‖(traction nu L P (u (T : ℝ)) (pressure L (u (T : ℝ)) (u (T : ℝ)) + f) -
        traction nu L P (v (T : ℝ)) (pressure L (v (T : ℝ)) (v (T : ℝ)) + f)) P.axis‖ ≤
        ((∑ i ∈ Finset.range m, NL i) + ∑ j ∈ Finset.range M, DF j) +
          P.area * (1 / 2 * (chain.step m).r ^ 2) ∧
      ∀ w, Mild.PathIn ρ L (T : ℝ) w →
        (∀ t ∈ Icc 0 (T : ℝ), Solenoidal L (w t)) →
        (∀ t ∈ Icc 0 (T : ℝ), w t = Local.mild nu L U g w t) →
        ∀ t ∈ Icc 0 (T : ℝ), w t = u t := by
  intro L U g v Λ a J kernel_bound initial_bound source velocity damping residual ceiling kernel selfMap contraction
    forcing_pressure multiplier₀ multiplier₁ nonlinear_cost qlower row_bound amplitude_le decay_le defect_cost
  refine exists_through_original_rows_of_nonlinear_control order determinant phi A lengths positive horizon cells
    r nodal initial nu ρ δ B G K0 Jd viscous radius length chain start finish cell lower upper P
    kernel_bound initial_bound source velocity damping residual ceiling kernel selfMap contraction forcing_pressure
    ?_ qlower row_bound amplitude_le decay_le defect_cost
  intro i hi u ctx
  have time (τ : ℝ) (hτ : τ ∈ Icc (chain.time i) (chain.time (i + 1))) :=
    Icc_subset_Icc (lower i hi) ((chain.consecutive i hi).trans_le (upper i hi)) hτ
  have cell_bounds (τ : ℝ) (hτ : τ ∈ Icc (chain.time i) (chain.time (i + 1))) :=
    reference_cell_bounds K phi ρ L horizon cells r (cell i) (time τ hτ)
  obtain ⟨finite, bound⟩ := HeatRow.nonlinear_integral_rowMass (a := a) radius.le viscous.le ctx.ordered
    ctx.integrable ctx.solenoidal_v ctx.solenoidal_u ctx.finite_v ctx.finite_u ctx.moment_v
    (fun τ hτ => (cell_bounds τ hτ).1.trans (velocity i hi))
    (fun τ hτ => (cell_bounds τ hτ).2.1.trans (damping i hi)) ctx.error_bound
    (multiplier₀ i hi).1 (multiplier₁ i hi).1 (multiplier₀ i hi).2 (multiplier₁ i hi).2
  exact ⟨finite, bound.trans (nonlinear_cost i hi)⟩

end Navier.Stokes3Analytic.Observation.HeatRowReal

/-- info: 'Navier.Stokes3Analytic.Observation.HeatRowReal.exists_through_original_rows' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Stokes3Analytic.Observation.HeatRowReal.exists_through_original_rows

/-- info: 'Navier.Stokes3Analytic.Observation.HeatRowReal.exists_through_original_rows_of_nonlinear_control' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Stokes3Analytic.Observation.HeatRowReal.exists_through_original_rows_of_nonlinear_control

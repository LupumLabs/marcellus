import Navier.Stokes3Analytic.Observation.Excursion
import Navier.Stokes3Analytic.Observation.HeatReference
import Navier.Stokes3Analytic.Reference.RealContinuation

/-! Terminal tangential error for the solution supplied by the real-kernel continuation chain. -/

namespace Navier.Stokes3Analytic.Observation.HeatReal

open Set Trace HeatTerminal HeatReference
open Reference Reference.Supplier

/-- The original-row real continuation gives one solution for both the terminal
analytic radius and the terminal tangential observation. -/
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
    (P : Patch) {NL DF : ℕ → ℝ} {lo hi W : Mode → ℝ} {amplitude decay : Fin M → Mode → ℝ} :
    let L := rationalLengths lengths positive
    let U := initialField K phi A
    let g := Residual.forcing nu L U
    let v := reference K phi T r
    let J := carrier K (2 * N)
    (∀ i < m, ∀ p q, p ∈ Lattice.latticeOf K → q ∈ Lattice.latticeOf K → p ≠ 0 → q ≠ 0 →
      Kernel.kernelReal ρ L p q ≤ chain.C i) →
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
    (∀ i < m, (chain.step i).h * nonlinearMajorant ρ nu ((T : ℝ) - chain.time (i + 1))
      (chain.step i).V (chain.step i).D (min (chain.step i).b (chain.step (i + 1)).r) ≤ NL i) →
    (∀ l ∈ J, 0 ≤ lo l ∧ lo l ≤ ‖kappa L l‖) → (∀ l ∈ J, ‖kappa L l‖ ≤ hi l) →
    (∀ l ∈ J, ‖patchIntegral L P l‖ ≤ W l) →
    (∀ c : Fin M, ∀ l ∈ J, defectCoefficientMass K phi A nu L T r c l ≤ amplitude c l) →
    (∀ c : Fin M, ∀ l ∈ J,
      Real.exp (-(nu * lo l ^ 2 * ((T : ℝ) - (c.val + 1 : ℕ) * cellWidth T M))) ≤ decay c l) →
    (∀ c : Fin M, (nu * ∑ l ∈ J, W l * hi l * amplitude c l * decay c l *
      HeatDefect.cellFactor (nu * lo l ^ 2) (cellWidth T M)) ≤ DF c.val) →
    ∃ u, Gluing.Solves nu ρ L B U g (T : ℝ) u ∧
      (∀ t ∈ Icc 0 (T : ℝ), Lattice.Supported (Lattice.latticeOf K) (u t)) ∧
      normRho ρ L (u (T : ℝ) - v (T : ℝ)) ≤ (chain.step m).r ∧
      ‖observe nu L P (u (T : ℝ) - v (T : ℝ))‖ ≤
        P.area * nu * (∑ i ∈ Finset.range m, NL i) + ∑ j ∈ Finset.range M, DF j ∧
      ∀ w, Mild.PathIn ρ L (T : ℝ) w →
        (∀ t ∈ Icc 0 (T : ℝ), Solenoidal L (w t)) →
        (∀ t ∈ Icc 0 (T : ℝ), w t = Local.mild nu L U g w t) →
        ∀ t ∈ Icc 0 (T : ℝ), w t = u t := by
  intro L U g v J kernel_bound initial_bound source velocity damping residual ceiling kernel selfMap contraction
    nonlinear_cost qlower qupper patch amplitude_le decay_le defect_cost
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
  have cost (i : ℕ) (hi : i < m) : (p.node (i + 1) - p.node i) *
      nonlinearMajorant ρ nu ((T : ℝ) - p.node (i + 1)) (chain.step i).V (chain.step i).D
        (min (chain.step i).b (chain.step (i + 1)).r) ≤ NL i := by
    have width : p.node (i + 1) - p.node i = (chain.step i).h := by
      change chain.time (i + 1) - chain.time i = _
      rw [end_eq i hi, add_sub_cancel_left]
    simpa only [width] using nonlinear_cost i hi
  refine ⟨u, sol, supported, terminal, ?_, unique⟩
  exact HeatReference.terminal_le order determinant phi A lengths positive horizon cells r nodal initial
    viscous.le radius P p cell placement sol velocity damping outgoing cost qlower qupper patch
    amplitude_le decay_le defect_cost

end Navier.Stokes3Analytic.Observation.HeatReal

/-- info: 'Navier.Stokes3Analytic.Observation.HeatReal.exists_through_original_rows' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Stokes3Analytic.Observation.HeatReal.exists_through_original_rows

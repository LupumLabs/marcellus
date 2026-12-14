import Navier.Stokes3Analytic.Reference.Supplier

/-! Original Hermite rows supply the analytic premises of a real-kernel
continuation chain. The exact kernel bound and finite comparisons remain inputs. -/

namespace Navier.Stokes3Analytic.Reference.RealContinuation

open Set Filter Topology Supplier

/-- The original initial field and its constant forcing have the same lattice as the rows. -/
theorem initial_forcing_supported {K : IntMatrix} {N : ℕ} (order : 1 ≤ N)
    (phi : Fin 3 → ℚ) (A : Fin 3 → Fin 3 → ℚ) (nu : ℝ) (L : Lengths) :
    Lattice.Supported (Lattice.latticeOf K) (initialField K phi A) ∧
      ∀ t, Lattice.Supported (Lattice.latticeOf K) (Residual.forcing nu L (initialField K phi A) t) := by
  have finite := initialField_onCarrier order K phi A
  exact ⟨fun l outside => finite l (fun inside => outside (carrier_lattice K N inside)),
    fun _ l outside => Residual.diagonal_onCarrier finite nu L l
      (fun inside => outside (carrier_lattice K N inside))⟩

/-- Original rows supply the Dini bound for each substep of a real-kernel chain. -/
theorem reference_dini_of_chain {K : IntMatrix} {N M m : ℕ} (order : 1 ≤ N)
    (determinant : K.det ≠ 0) (phi : Fin 3 → ℚ) (A : Fin 3 → Fin 3 → ℚ)
    (lengths : Fin 3 → ℚ) (positive : ∀ i, 0 < lengths i) {T : ℚ}
    (horizon : 0 < T) (cells : 0 < M) (r : Rows N M)
    (nodal : NodalSolenoidal K lengths r) (initial : InitialNodes A r) (nu ρ G : ℝ)
    (viscous : 0 < nu) (radius : 0 ≤ ρ) (chain : Continuation.ChainC nu m)
    (start : chain.time 0 = 0) (cell : ℕ → Fin M)
    (lower : ∀ i < m, (cell i : ℕ) * cellWidth T M ≤ chain.time i)
    (upper : ∀ i < m, chain.time i + (chain.step i).h ≤
      ((cell i).val + 1 : ℕ) * cellWidth T M)
    (kernel_bound : ∀ i < m, ∀ p q, p ∈ Lattice.latticeOf K → q ∈ Lattice.latticeOf K →
      p ≠ 0 → q ≠ 0 → Kernel.kernelReal ρ (rationalLengths lengths positive) p q ≤ chain.C i)
    (source : (∑ l ∈ carrier K N, weight ρ (rationalLengths lengths positive) l *
      ‖Residual.diagonal nu (rationalLengths lengths positive) (initialField K phi A) l‖) ≤ G)
    (velocity : ∀ i < m, Residual.majorant (carrier K N) ρ (rationalLengths lengths positive) 0
      (cellCoefficients K phi (cellWidth T M) r (cell i)) ≤ (chain.step i).V)
    (damping : ∀ i < m, Residual.majorant (carrier K N) ρ (rationalLengths lengths positive) 1
      (cellCoefficients K phi (cellWidth T M) r (cell i)) ≤ (chain.step i).D)
    (residual : ∀ i < m,
      Residual.majorant (carrier K N ∪ Residual.sumCarrier (carrier K N) (carrier K N))
        ρ (rationalLengths lengths positive) 0
        (Residual.residualCoefficients nu (rationalLengths lengths positive) (cellWidth T M)
          (initialField K phi A) (cellCoefficients K phi (cellWidth T M) r (cell i))) ≤ (chain.step i).ε)
    {T' B : ℝ} {u : ℝ → Coeff} (time_order : T' ≤ (T : ℝ))
    (sol : Gluing.Solves nu ρ (rationalLengths lengths positive) B (initialField K phi A)
      (Residual.forcing nu (rationalLengths lengths positive) (initialField K phi A)) T' u) :
    ContinuousOn (fun x => normRho ρ (rationalLengths lengths positive)
        (u x - reference K phi T r x)) (Icc 0 T') ∧
      ∀ i < m, ∀ x ∈ Ico (chain.time i) (chain.time i + (chain.step i).h), x < T' → ∀ q,
        Continuation.polynomialC nu (chain.C i) (chain.step i).D (chain.step i).V (chain.step i).ε
          (normRho ρ (rationalLengths lengths positive) (u x - reference K phi T r x)) < q →
            ∃ᶠ z in 𝓝[>] x, slope (fun y => normRho ρ (rationalLengths lengths positive)
              (u y - reference K phi T r y)) x z < q := by
  let L := rationalLengths lengths positive
  have placement (i : ℕ) (inside : i < m) :
      Icc (chain.time i) (chain.time i + (chain.step i).h) ⊆
        Icc ((cell i : ℕ) * cellWidth T M) (((cell i).val + 1 : ℕ) * cellWidth T M) :=
    Icc_subset_Icc (lower i inside) (upper i inside)
  have forcing := original_forcingPath order determinant phi A lengths positive
    horizon cells r nodal initial nu ρ G source
  have supported := initial_forcing_supported (K := K) order phi A nu L
  exact Error.dini_of_referenceC .real
    (u0 := initialField K phi A) (g := Residual.forcing nu L (initialField K phi A))
    (u := u) (v := reference K phi T r)
    (d := fun _ => Residual.actual nu L (initialField K phi A)
      (reference K phi T r) (referenceRate K phi T r))
    chain viscous radius start forcing (reference_pathIn K phi T r ρ L)
    (fun t ht => reference_solenoidal phi lengths positive horizon cells r nodal ht)
    (fun t _ => reference_meanZero determinant phi T r t) supported.1
    (fun t _ => supported.2 t) (fun t _ => reference_lattice K phi T r t)
    (fun t _ => reference_real K phi T r t) kernel_bound
    (fun i hi l => (reference_residual_continuousOn_cell K phi A nu L horizon cells r (cell i) l).mono
      (placement i hi))
    (fun _ _ t _ => FinitePath.inX (reference_residual_onCarrier order K phi A nu L T r t) ρ L)
    (fun _ _ l s _ t _ _ => reference_duhamel K phi A nu L T r s t l)
    (fun i hi t ht => ((reference_cell_bounds K phi ρ L horizon cells r (cell i)
      (placement i hi ht)).1).trans (velocity i hi))
    (fun _ _ t _ => FinitePath.inH (packet_onCarrier K N _) ρ L)
    (fun i hi t ht => ((reference_cell_bounds K phi ρ L horizon cells r (cell i)
      (placement i hi ht)).2.1).trans (damping i hi))
    (fun i hi t ht => (reference_residual_majorant order K phi A nu ρ L horizon cells r (cell i)
      (placement i hi ht)).trans (residual i hi))
    (fun i hi => (reference_dissipation_bound K phi ρ L horizon cells r (cell i) (placement i hi)).2)
    time_order sol

/-- The real-kernel chain gives a unique lattice-supported solution, including its
error at the terminal time and on every closed substep. -/
theorem exists_through_original_rows {K : IntMatrix} {N M m : ℕ} (order : 1 ≤ N)
    (determinant : K.det ≠ 0) (phi : Fin 3 → ℚ) (A : Fin 3 → Fin 3 → ℚ)
    (lengths : Fin 3 → ℚ) (positive : ∀ i, 0 < lengths i) {T : ℚ}
    (horizon : 0 < T) (cells : 0 < M) (r : Rows N M)
    (nodal : NodalSolenoidal K lengths r) (initial : InitialNodes A r)
    (nu ρ δ B G K0 Jd : ℝ) (viscous : 0 < nu) (radius : 0 ≤ ρ) (length : 0 < δ)
    (chain : Continuation.ChainC nu m)
    (start : chain.time 0 = 0) (finish : chain.time m = (T : ℝ)) (cell : ℕ → Fin M)
    (lower : ∀ i < m, (cell i : ℕ) * cellWidth T M ≤ chain.time i)
    (upper : ∀ i < m, chain.time i + (chain.step i).h ≤
      ((cell i).val + 1 : ℕ) * cellWidth T M)
    (kernel_bound : ∀ i < m, ∀ p q, p ∈ Lattice.latticeOf K → q ∈ Lattice.latticeOf K →
      p ≠ 0 → q ≠ 0 → Kernel.kernelReal ρ (rationalLengths lengths positive) p q ≤ chain.C i)
    (initial_bound : (∑ l ∈ carrier K N, weight ρ (rationalLengths lengths positive) l *
      ‖initialField K phi A l‖) ≤ K0)
    (source : (∑ l ∈ carrier K N, weight ρ (rationalLengths lengths positive) l *
      ‖Residual.diagonal nu (rationalLengths lengths positive) (initialField K phi A) l‖) ≤ G)
    (velocity : ∀ i < m, Residual.majorant (carrier K N) ρ (rationalLengths lengths positive) 0
      (cellCoefficients K phi (cellWidth T M) r (cell i)) ≤ (chain.step i).V)
    (damping : ∀ i < m, Residual.majorant (carrier K N) ρ (rationalLengths lengths positive) 1
      (cellCoefficients K phi (cellWidth T M) r (cell i)) ≤ (chain.step i).D)
    (residual : ∀ i < m,
      Residual.majorant (carrier K N ∪ Residual.sumCarrier (carrier K N) (carrier K N))
        ρ (rationalLengths lengths positive) 0
        (Residual.residualCoefficients nu (rationalLengths lengths positive) (cellWidth T M)
          (initialField K phi A) (cellCoefficients K phi (cellWidth T M) r (cell i))) ≤ (chain.step i).ε)
    (ceiling : ∀ i < m, (chain.step i).V + (chain.step i).b ≤ K0)
    (kernel : Mild.J nu δ ≤ Jd) (selfMap : K0 + δ * G + Jd * B ^ 2 ≤ B)
    (contraction : 2 * B * Jd < 1) :
    let L := rationalLengths lengths positive
    let U := initialField K phi A
    let g := Residual.forcing nu L U
    let v := reference K phi T r
    ∃ u, Gluing.Solves nu ρ L B U g (T : ℝ) u ∧
      (∀ t ∈ Icc 0 (T : ℝ), Lattice.Supported (Lattice.latticeOf K) (u t)) ∧
      normRho ρ L (u (T : ℝ) - v (T : ℝ)) ≤ (chain.step m).r ∧
      (∀ i ≤ m, normRho ρ L (u (chain.time i) - v (chain.time i)) ≤ (chain.step i).r) ∧
      (∀ i < m, ∀ t ∈ Icc (chain.time i) (chain.time i + (chain.step i).h),
        normRho ρ L (u t - v t) ≤ (chain.step i).b) ∧
      ∀ w, Mild.PathIn ρ L (T : ℝ) w →
        (∀ t ∈ Icc 0 (T : ℝ), Solenoidal L (w t)) →
        (∀ t ∈ Icc 0 (T : ℝ), w t = Local.mild nu L U g w t) →
          ∀ t ∈ Icc 0 (T : ℝ), w t = u t := by
  dsimp only
  let L := rationalLengths lengths positive
  let U := initialField K phi A
  let g := Residual.forcing nu L U
  let v := reference K phi T r
  have properties := initialField_properties order determinant phi A lengths positive
    horizon cells r nodal initial
  have forcing := original_forcingPath order determinant phi A lengths positive
    horizon cells r nodal initial nu ρ G source
  have initialNorm : normRho ρ L U ≤ K0 := by
    rw [FinitePath.normRho_eq_sum (initialField_onCarrier order K phi A)]
    exact initial_bound
  have positiveT : (0 : ℝ) < T := by exact_mod_cast horizon
  have steps : 0 < m := by
    by_contra absent
    have zero : m = 0 := by omega
    subst m
    rw [start] at finish
    linarith
  have initialError : normRho ρ L (U - v 0) ≤ (chain.step 0).r := by
    change normRho ρ L (U - reference K phi T r 0) ≤ _
    rw [reference_initial order K phi A horizon cells r initial]
    simpa [normRho, U] using (chain.admitted 0 steps).2.2.2.2
  have initialAt {a : ℝ} (nonneg : 0 ≤ a) {u : ℝ → Coeff}
      (sol : Gluing.Solves nu ρ L B U g a u) :
      normRho ρ L (u (chain.time 0) - v (chain.time 0)) ≤ (chain.step 0).r := by
    have at_zero : u 0 = U :=
      ((sol.2 0 ⟨le_rfl, nonneg⟩).2.2.2.2).trans (Gluing.mild_zero _ _ _ _ _)
    simpa only [start, at_zero] using initialError
  have dini := fun {a : ℝ} {u : ℝ → Coeff} (below : a ≤ (T : ℝ))
      (sol : Gluing.Solves nu ρ L B U g a u) =>
    reference_dini_of_chain order determinant phi A lengths positive horizon cells r nodal initial
      nu ρ G viscous radius chain start cell lower upper kernel_bound source velocity damping residual below sol
  obtain ⟨u, sol, unique⟩ := RestartMesh.exists_through_of_restart_bound viscous radius length positiveT
    (FinitePath.inX (initialField_onCarrier order K phi A) ρ L)
    properties.1 properties.2.1 properties.2.2 initialNorm forcing kernel selfMap contraction (by
      intro a positive_a below u sol
      obtain ⟨continuous, slopeBound⟩ := dini below.le sol
      exact Gluing.restart_from_chainC chain
        (R := fun t => normRho ρ L (u t - v t)) viscous (fun _ => rfl)
        (by simpa only [start] using positive_a) (by simpa only [finish] using below.le)
        (by simpa only [start] using continuous) slopeBound
        (initialAt positive_a.le sol) (sol.1.inX ⟨positive_a.le, le_rfl⟩)
        (fun _ _ t _ => FinitePath.inX (packet_onCarrier K N _) ρ L)
        (fun i hi t ht => ((reference_cell_bounds K phi ρ L horizon cells r (cell i)
          (Icc_subset_Icc (lower i hi) (upper i hi) ht)).1).trans (velocity i hi)) ceiling)
  have supported := initial_forcing_supported (K := K) order phi A nu L
  have lattice := Lattice.solves_supported viscous radius sol supported.1 (fun t _ => supported.2 t)
  obtain ⟨continuous, slopeBound⟩ := dini le_rfl sol
  have bounds := chain.continuation (R := fun t => normRho ρ L (u t - v t)) viscous
    (by simpa only [start, finish] using continuous) (fun i hi t ht q below => by
      have last : chain.time i + (chain.step i).h ∈ Icc (chain.time i) (chain.time i + (chain.step i).h) :=
        ⟨le_add_of_nonneg_right (chain.admitted i hi).1.le, le_rfl⟩
      have endpoint : chain.time i + (chain.step i).h ≤ (T : ℝ) :=
        ((chain.substep_subset hi) last).2.trans_eq finish
      exact slopeBound i hi t ht (ht.2.trans_le endpoint) q below)
    (initialAt positiveT.le sol)
  exact ⟨u, sol, lattice, by simpa only [finish] using bounds.1 m le_rfl,
    bounds.1, bounds.2, unique⟩

end Navier.Stokes3Analytic.Reference.RealContinuation

/-- info: 'Navier.Stokes3Analytic.Reference.RealContinuation.reference_dini_of_chain' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Stokes3Analytic.Reference.RealContinuation.reference_dini_of_chain

/-- info: 'Navier.Stokes3Analytic.Reference.RealContinuation.exists_through_original_rows' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Stokes3Analytic.Reference.RealContinuation.exists_through_original_rows

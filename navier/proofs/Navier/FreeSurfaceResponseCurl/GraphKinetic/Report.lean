import Navier.FreeSurfaceResponseCurl.GraphKinetic.ReportWords
import Navier.FreeSurfaceResponseCurl.GraphKinetic.Source

/-! Match the native weighted reductions against operands determined by the
original receipt, then enclose all eight physical quantities. -/

open Aeneas Aeneas.Std

namespace Navier.FreeSurfaceResponseCurl.GraphKinetic

open Navier.FreeSurfaceResponseDetail (Receipt)
open Navier.FreeSurfaceResponseVerticalEnstrophy (AdmittedParameters)
open NavierFreeSurfaceResponseDetailSource.free_surface.response (Prepared)
open GraphFlux (ExactSpectrum IntegerSpectrum)
open GraphFlux.ExactSpectrum (band)
open scoped BigOperators

set_option autoImplicit false
set_option warningAsError true

noncomputable section

/-- The lengths of the dense column integrands before integrating in depth. -/
structure ColumnSizes where
  energy : ℕ
  rate : ℕ
  dissipation : ℕ
  linearBulk : ℕ
  advection : ℕ

structure ColumnSizes.Covers (sizes : ColumnSizes) (o : Operands) : Prop where
  energy : o.energyPolynomial.support ⊆ Finset.range sizes.energy
  rate : o.powerPolynomial.support ⊆ Finset.range sizes.rate
  dissipation : o.dissipationPolynomial.support ⊆ Finset.range sizes.dissipation
  linearBulk : o.linearBulkPolynomial.support ⊆ Finset.range sizes.linearBulk
  advection : o.advectionPolynomial.support ⊆ Finset.range sizes.advection

def columnPairs (h : ℚ) (chart : ExactSpectrum) (a : DepthSpectrum)
    (size : ℕ) : List (WeightedPair ExactSpectrum) :=
  List.ofFn fun n : Fin size => ⟨h / (n.val + 1 : ℚ), a.coeff n.val, chart ^ (n.val + 1)⟩

theorem spectraOfPairs_column (h : ℚ) (chart : ExactSpectrum) (a : DepthSpectrum) (size : ℕ)
    (covers : a.support ⊆ Finset.range size) :
    spectraOfPairs (columnPairs h chart a size) = columnSpectrum h chart a := by
  rw [columnSpectrum_eq_range h chart a size covers]
  simp only [spectraOfPairs, columnPairs, List.map_ofFn, List.sum_ofFn, WeightedPair.spectrum,
    Function.comp_def]
  exact Fin.sum_univ_eq_sum_range (fun j =>
    GraphFlux.ExactSpectrum.rational (h / (j + 1 : ℚ)) * a.coeff j * chart ^ (j + 1)) size

private theorem spectraOfPairs_append (a b : List (WeightedPair ExactSpectrum)) :
    spectraOfPairs (a ++ b) = spectraOfPairs a + spectraOfPairs b := by
  simp [spectraOfPairs]

namespace Operands

def viscousPairs (o : Operands) : List (WeightedPair ExactSpectrum) :=
  List.ofFn fun i : Fin 3 =>
    ⟨o.stress.parameters.viscosity, (o.velocityPolynomial i).eval o.stress.volume.chart,
      ∑ j : Fin 3,
        (o.gradientPolynomial i j + o.gradientPolynomial j i).eval o.stress.volume.chart *
          o.stress.normalSpectrum j⟩

theorem spectraOfPairs_viscous (o : Operands) :
    spectraOfPairs o.viscousPairs = o.viscousWorkSpectrum := by
  have gradient (i j : Fin 3) : (o.gradientPolynomial i j).eval o.stress.volume.chart =
      o.stress.gradientSpectrum o.stress.volume.chart i j :=
    eval_modePolynomial _ _
  simp only [spectraOfPairs, viscousPairs, List.map_ofFn, List.sum_ofFn, Function.comp_def,
    WeightedPair.spectrum, viscousWorkSpectrum, Polynomial.eval_add, gradient,
    GraphStress.Operands.stressSpectrum, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  ring

/-- The columns terminate at one power beyond the integrand coefficient.
The graph contributions pair fully substituted Cartesian spectra. -/
def referencePairs (o : Operands) (sizes : ColumnSizes) :
    Ledger (List (WeightedPair ExactSpectrum)) :=
  let h := o.stress.parameters.depth
  let r := o.stress.volume.chart
  let f := o.stress.volume.full
  let e := band o.heightRate
  let p := GraphStress.pressureSpectrum o.stress.parameters o.stress.poloidal
    o.stress.poloidalRate r
  { energy := columnPairs h r o.energyPolynomial sizes.energy
    rate := columnPairs h r o.powerPolynomial sizes.rate ++ [⟨1, o.topEnergy, e⟩]
    dissipation := columnPairs h r o.dissipationPolynomial sizes.dissipation
    pressureWork := [⟨-1, p, f⟩]
    viscousWork := o.viscousPairs
    linearBulk := columnPairs h r o.linearBulkPolynomial sizes.linearBulk
    advection := columnPairs h r o.advectionPolynomial sizes.advection
    slip := [⟨1, o.topEnergy, e - f⟩] }

theorem referencePairs_spectra (o : Operands) (sizes : ColumnSizes) (covered : sizes.Covers o) :
    (o.referencePairs sizes).map spectraOfPairs = o.spectra := by
  have column (a : DepthSpectrum) (n : ℕ) (h : a.support ⊆ Finset.range n) :
      spectraOfPairs (columnPairs o.stress.parameters.depth o.stress.volume.chart a n) =
        o.integrate a :=
    spectraOfPairs_column _ _ _ _ h
  apply Ledger.ext
  · exact column _ _ covered.energy
  · simp only [Ledger.map, referencePairs, spectra]
    rw [spectraOfPairs_append, column _ _ covered.rate]
    simp [spectraOfPairs, WeightedPair.spectrum]
  · exact column _ _ covered.dissipation
  · simp [Ledger.map, referencePairs, spectra, pressureWorkSpectrum, spectraOfPairs,
      WeightedPair.spectrum]
  · exact o.spectraOfPairs_viscous
  · exact column _ _ covered.linearBulk
  · exact column _ _ covered.advection
  · simp [Ledger.map, referencePairs, spectra, spectraOfPairs, WeightedPair.spectrum]

end Operands

structure Ledger.Rel {α β : Type} (r : α → β → Prop) (a : Ledger α) (b : Ledger β) : Prop where
  energy : r a.energy b.energy
  rate : r a.rate b.rate
  dissipation : r a.dissipation b.dissipation
  pressureWork : r a.pressureWork b.pressureWork
  viscousWork : r a.viscousWork b.viscousWork
  linearBulk : r a.linearBulk b.linearBulk
  advection : r a.advection b.advection
  slip : r a.slip b.slip

abbrev NativePairs := Ledger (List (WeightedPair IntegerSpectrum))

def NativePairs.words (native : NativePairs) : Ledger SignedWords :=
  (native.map accumulatePairs).map signedWords

theorem nativeAccumulation_eq (o : Operands) (sizes : ColumnSizes) (native : NativePairs)
    (covered : sizes.Covers o)
    (checked : Ledger.Rel (List.Forall₂ WeightedPair.Matches) native (o.referencePairs sizes)) :
    native.map accumulatePairs = o.spectra.map constantMean := by
  rw [← o.referencePairs_spectra sizes covered]
  apply Ledger.ext
  · exact accumulatePairs_eq checked.energy
  · exact accumulatePairs_eq checked.rate
  · exact accumulatePairs_eq checked.dissipation
  · exact accumulatePairs_eq checked.pressureWork
  · exact accumulatePairs_eq checked.viscousWork
  · exact accumulatePairs_eq checked.linearBulk
  · exact accumulatePairs_eq checked.advection
  · exact accumulatePairs_eq checked.slip

/-- Coefficient checks of the native operand pairs certify all eight
physical enclosures. The final accumulator values and words are computed. -/
theorem source_report_q96_encloses (receipt : Receipt) (admitted : AdmittedParameters receipt)
    (sizes : ColumnSizes) (native : NativePairs)
    (covered : sizes.Covers (sourceOperands receipt admitted))
    (checked : Ledger.Rel (List.Forall₂ WeightedPair.Matches) native
      ((sourceOperands receipt admitted).referencePairs sizes)) :
    Ledger.Rel SignedWords.Encloses native.words (sourceOperands receipt admitted).physicalLedger := by
  let o := sourceOperands receipt admitted
  unfold NativePairs.words
  rw [nativeAccumulation_eq o sizes native covered checked, ← o.spectra_mean]
  constructor <;> exact signedWords_encloses _

theorem successful_commit_q96_enclosures (prepared : Prepared)
    (below : prepared.state.steps.val < U64.max) (admitted : AdmittedParameters prepared.receipt)
    (sizes : ColumnSizes) (native : NativePairs)
    (covered : sizes.Covers (sourceOperands prepared.receipt admitted))
    (checked : Ledger.Rel (List.Forall₂ WeightedPair.Matches) native
      ((sourceOperands prepared.receipt admitted).referencePairs sizes)) :
    let o := sourceOperands prepared.receipt admitted
    let committed := Navier.FreeSurfaceResponseDetailSource.Commit.committed prepared below
    Prepared.commit prepared = Result.ok (prepared.receipt, committed) ∧
      o.stress.volume = GraphFlux.operandsFromState prepared.receipt
        (Continuation.wordState committed.state.values) ∧
      Ledger.Rel SignedWords.Encloses native.words o.physicalLedger := by
  obtain ⟨call, state⟩ := sourceOperands_of_commit prepared below admitted
  exact ⟨call, state, source_report_q96_encloses _ _ sizes native covered checked⟩

end
end Navier.FreeSurfaceResponseCurl.GraphKinetic

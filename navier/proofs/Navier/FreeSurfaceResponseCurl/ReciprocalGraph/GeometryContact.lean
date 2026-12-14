import Navier.FreeSurfaceResponseCurl.ReciprocalGraph.Certificate
import Navier.FreeSurfaceResponseCurl.ReciprocalGraph.SourceCell
import Navier.FreeSurfaceResponseCurl.GraphHeightUpdate.SourceReceipt

/-! The two B5 geometries and the two distinct source contacts at the join. -/

namespace Navier.FreeSurfaceResponseCurl.ReciprocalGraph

open Aeneas Aeneas.Std
open Navier.FreeSurfaceResponse Navier.Semantics FreeSurfaceHorizontalRealization
open Navier.FreeSurfaceResponseSource.Capture (arrayAt descriptor)
open NavierReciprocalGraphDecisionSource (inverseCoefficient inverse_words weight weight_words)
open GraphWindImpulse (Trajectory)
open scoped ContDiff RealInnerProductSpace BigOperators

set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 3500000

noncomputable section

variable {ν ι : Type} [Fintype ν] [Fintype ι] [DecidableEq ν] [DecidableEq ι]

local notation "V" => Coordinates ν
local notation "H" => HeightEnergy ι

def catalogueOnly (band : Band ι) (a : Heights ι) : Heights ι := by
  classical
  exact fun m ph => if GraphFlux.Spectrum.InCatalogue (band.frequency m).wavevector then a m ph else 0

def frozenGeometry (p : Parameters) (band : Band ι) (projected : Bool) (source : H) : Horizontal → ℝ :=
  surface p band (if projected then catalogueOnly band (heightPhases source) else heightPhases source)

omit [DecidableEq ι] in
theorem frozenGeometry_smooth (p : Parameters) (band : Band ι) (projected : Bool) (source : H) :
    ContDiff ℝ ∞ (frozenGeometry p band projected source) := by
  change ContDiff ℝ ∞ (fun x => frozenGeometry p band projected source x)
  simp only [frozenGeometry, surface, bandHeight, height_apply, angle, Pi.smul_apply, smul_eq_mul]
  apply ContDiff.sum
  intro m _
  fun_prop

/-- Reindex the exact B4 endpoint words on the B5 height support, inserting
zero only on new coordinates. This is the incoming state of both B5 solves. -/
def StateWords.extendHeight {κ expanded : Type} (words : StateWords ν κ) (prior : expanded → Option κ) :
    StateWords ν expanded where
  velocity := words.velocity
  height := fun i => (prior i).elim 0#u64 words.height
  finiteVelocity := words.finiteVelocity
  finiteHeight := by
    intro i
    cases h : prior i with
    | none => simp
    | some j => simpa [h] using words.finiteHeight j

omit [Fintype ν] [DecidableEq ν] in
theorem StateWords.extendHeight_words {κ expanded : Type} (words : StateWords ν κ)
    (prior : expanded → Option κ) :
    (words.extendHeight prior).velocity = words.velocity ∧
      (∀ i j, prior i = some j → (words.extendHeight prior).height i = words.height j) ∧
      (∀ i, prior i = none → (words.extendHeight prior).height i = 0#u64) := by
  refine ⟨rfl, ?_, ?_⟩
  · intro i j same
    simp [StateWords.extendHeight, same]
  · intro i absent
    simp [StateWords.extendHeight, absent]

/-- B4 freezes the original source vertex, reached through the committed
cell's stored graph and active Cartesian velocity at the original time zero. -/
theorem b4_original_source (c : Trajectory) (method : c.receipt.method = .RadauIIA) :
    c.graph 0 = Continuation.resetGraph c.parameters (GraphHeightUpdate.originalVertex c 0) ∧
      c.velocity 0 = Projection.activeVelocity c.parameters c.order
        (fun s m ph i => ((GraphHeightUpdate.originalVertex c 0).velocity s m ph i : ℝ)) := by
  simpa using GraphHeightUpdate.radau_dense_nodes c method 0

/-- The committed flat-cell join separately checks the source, clock,
orders, parameters and ramp load. It supplies the following original affine
load. The reciprocal B5 source is supplied by extendHeight above. -/
theorem b4_b5_receipt_contact (first next : Trajectory)
    (joined : Continuation.ReceiptContact first.receipt next.receipt) :
    Continuation.sourceBase first.receipt = Continuation.wordState next.receipt.source ∧
      first.order = next.order ∧
      (Navier.FreeSurfaceResponseDetailSource.Commit.endpointTime first.receipt).bits = next.receipt.start.bits ∧
      (∀ m, first.endLoad m = next.startLoad m) :=
  ⟨joined.base_eq, joined.order_eq, joined.clock, joined.joinLoad_eq⟩

theorem original_radau_load (c : Trajectory) (method : c.receipt.method = .RadauIIA)
    (m : Fin 3) (j : Fin 2) :
    ((Continuation.sourceWindCell c.receipt c.admitted).load m j).realLoad =
      OriginalLoad.affine (c.startLoad m).realLoad (c.endLoad m).realLoad
        (if j = 0 then 1 / 3 else 1) := by
  rw [Continuation.sourceWindCell_load, Trajectory.startLoad, Trajectory.endLoad,
    Continuation.sourceTraction_denotes, Continuation.sourceTraction_denotes, method]
  fin_cases j <;> rfl

/-- The reciprocal residual uses the same Radau rows and quadrature
weights as the separately captured committed method descriptor. -/
theorem radau_words_match_committed_descriptor (j k : Fin 2) :
    let d := descriptor .RadauIIA
    inverseCoefficient j k = ((arrayAt (arrayAt d.matrix j) k).val : ℝ) / (d.scale.val : ℝ) ∧
      weight j = ((arrayAt d.weights j).val : ℝ) / (d.denominator.val : ℝ) := by
  have cases : ∀ i : Fin 2, i = 0 ∨ i = 1 := by decide
  rcases cases j with rfl | rfl <;> rcases cases k with rfl | rfl
  · change _ = ((3 : ℤ) : ℝ) / ((2 : ℕ) : ℝ) ∧ _ = ((3 : ℕ) : ℝ) / ((4 : ℕ) : ℝ)
    simpa using And.intro inverse_words.1 weight_words.1
  · change _ = ((1 : ℤ) : ℝ) / ((2 : ℕ) : ℝ) ∧ _ = ((3 : ℕ) : ℝ) / ((4 : ℕ) : ℝ)
    simpa using And.intro inverse_words.2.1 weight_words.1
  · change _ = ((-9 : ℤ) : ℝ) / ((2 : ℕ) : ℝ) ∧ _ = ((1 : ℕ) : ℝ) / ((4 : ℕ) : ℝ)
    simpa using And.intro inverse_words.2.2.1 weight_words.2
  · change _ = ((5 : ℤ) : ℝ) / ((2 : ℕ) : ℝ) ∧ _ = ((1 : ℕ) : ℝ) / ((4 : ℕ) : ℝ)
    simpa using And.intro inverse_words.2.2.2 weight_words.2

/-- Flux rows in physical normalized phase coordinates. This is the
assembly match for each separately frozen graph. -/
def IsGraphTrace (p : Parameters) (band : Band ι) (trace : Trace ν (PhaseIndex ι))
    (ζ : Horizontal → ℝ) (velocity : V → Transport.SlabVelocity) : Prop :=
  ∀ test, heightPhases (rowMap trace.matrix test) = projectedFlux p band ζ (velocity test)

omit [DecidableEq ι] in
/-- A matched trace transpose acts on the entire height pressure for either
geometry. Geometry projection only changes the graph in the flux test. -/
theorem graph_trace_pressure (p : Parameters) (band : Band ι) (trace : Trace ν (PhaseIndex ι))
    (ζ : Horizontal → ℝ) (smooth : ContDiff ℝ ∞ ζ)
    (velocity : V → Transport.SlabVelocity) (smoothV : ∀ test, Transport.SmoothVelocity (velocity test))
    (matchedTrace : IsGraphTrace p band trace ζ velocity)
    (s : Metric V H) (physicalC : ∀ η i, s.stiffness η i = phaseStiffness p band i * η i)
    (η : H) (test : V) :
    inner ℝ test (- (rowMap trace.matrix).adjoint (s.stiffness η)) =
      restoringWork p band ζ (heightPhases η) (velocity test) := by
  rw [inner_neg_right, ContinuousLinearMap.adjoint_inner_right,
    restoringWork_eq_negative_transpose p band smooth _ (smoothV test), ← matchedTrace test]
  congr 1
  rw [PiLp.inner_apply, Fintype.sum_prod_type]
  unfold potentialPair
  refine Finset.sum_congr rfl fun m _ => Finset.sum_congr rfl fun ph _ => ?_
  rw [physicalC]
  rfl

section Solves

variable {index : Type} [Fintype index] [LinearOrder index]

local notation "U" => Coordinates index
local notation "Z" => EnergyState U H

omit [DecidableEq ι] in
/-- Each exact energy-coordinate solve used by the observer certificate
denotes the raw physical graph equations on the complete height space.
The duration-scaled weak force uses the fixed-slab load and dissipation. -/
theorem exact_frozen_graph_rows (slab : SlabCheck index) (p : Parameters) (band : Band ι)
    (D : ℝ) (source : Z) (wind : Fin 2 → U) (projected : Bool)
    (trace : Trace index (PhaseIndex ι))
    (velocity : U → Transport.SlabVelocity) (smoothV : ∀ test, Transport.SmoothVelocity (velocity test))
    (traceMatch : IsGraphTrace p band trace (frozenGeometry p band projected source.snd) velocity)
    (stage : Fin 2 → Z) :
    let s := slab.metric p band
    Stages (s.viscous (rowMap slab.viscosity)) (s.flux (rowMap trace.matrix)) D (s.state source)
      (fun j => WithLp.toLp 2 (s.dual (wind j), 0)) stage →
    ∀ j,
      let z := s.unscale (stage j)
      let d := inverseTableau (fun i => s.unscale (stage i) - source) j
      let ζ := frozenGeometry p band projected source.snd
      heightPhases d.snd = (fun m ph => D * projectedFlux p band ζ (velocity z.fst) m ph) ∧
      ∀ test : U,
        inner ℝ test (rowMap slab.mass d.fst) + D * inner ℝ test (rowMap slab.viscosity z.fst) =
          D * (inner ℝ test (wind j) + restoringWork p band ζ (heightPhases z.snd) (velocity test)) := by
  intro s solved j z d ζ
  have rawZero := s.raw_zero_of_exact_stages (rowMap slab.viscosity) (rowMap trace.matrix)
    D source wind stage solved j
  constructor
  · have row := congrArg (fun r : Z => r.snd) rawZero
    change d.snd - D • rowMap trace.matrix z.fst = 0 at row
    rw [sub_eq_zero.mp row]
    funext m ph
    change D * heightPhases (rowMap trace.matrix z.fst) m ph =
      D * projectedFlux p band ζ (velocity z.fst) m ph
    rw [traceMatch z.fst]
  · intro test
    have row := congrArg (fun r : Z => r.fst) rawZero
    change s.mass d.fst + D • (rowMap slab.viscosity z.fst +
      (rowMap trace.matrix).adjoint (s.stiffness z.snd) - wind j) = 0 at row
    have pair := congrArg (inner ℝ test) row
    simp only [inner_add_right, real_inner_smul_right, inner_sub_right, inner_zero_right] at pair
    have normal := graph_trace_pressure p band trace ζ (frozenGeometry_smooth p band _ _)
      velocity smoothV traceMatch s
      (finiteMetric_stiffness slab.massUpper slab.massPivots _ slab.massPivotsPos (phaseStiffness_pos p band))
      z.snd test
    rw [inner_neg_right, neg_eq_iff_eq_neg] at normal
    rw [normal, show s.mass = rowMap slab.mass from slab.mass_eq p band] at pair
    linarith only [pair]

end Solves

private def generatedPhases (band : Band ι) : Finset (PhaseIndex ι) := by
  classical
  exact Finset.univ.filter (fun i => ¬ GraphFlux.Spectrum.InCatalogue (band.frequency i.1).wavevector)

def generatedReturn (p : Parameters) (band : Band ι) (trace : Trace ν (PhaseIndex ι))
    (source : H) (v : ν) : Bounds :=
  Bounds.sum (generatedPhases band) (fun h =>
    Bounds.scale (phaseStiffness p band h * source h) (trace.intervals h v))

/-- A strict signed interval on a generated-pressure row witnesses a
nonzero generated contribution even on the projected geometry. -/
theorem generated_return_nonzero (p : Parameters) (band : Band ι) (trace : Trace ν (PhaseIndex ι))
    (s : Metric V H) (physicalC : ∀ η i, s.stiffness η i = phaseStiffness p band i * η i)
    (source : H) (v : ν)
    (witness : 0 < (generatedReturn p band trace source v).lower ∨
      (generatedReturn p band trace source v).upper < 0) :
    (rowMap trace.matrix).adjoint (s.stiffness source) v -
      (rowMap trace.matrix).adjoint
        (s.stiffness (WithLp.toLp 2 (fun i => catalogueOnly band (heightPhases source) i.1 i.2))) v ≠ 0 := by
  classical
  have interval := Bounds.sum_contains (is := generatedPhases band) fun h _ =>
    Bounds.scale_contains (trace.contained h v) (phaseStiffness p band h * source h)
  have difference :
      (rowMap trace.matrix).adjoint (s.stiffness source) v -
          (rowMap trace.matrix).adjoint
            (s.stiffness (WithLp.toLp 2 (fun i => catalogueOnly band (heightPhases source) i.1 i.2))) v =
        ∑ h ∈ generatedPhases band, trace.matrix h v * (phaseStiffness p band h * source h) := by
    simp only [rowMap_adjoint, physicalC, ← Finset.sum_sub_distrib, generatedPhases, Finset.sum_filter]
    refine Finset.sum_congr rfl fun h _ => ?_
    by_cases inCatalogue : GraphFlux.Spectrum.InCatalogue (band.frequency h.1).wavevector
    · simp [catalogueOnly, inCatalogue, heightPhases]
    · simp [catalogueOnly, inCatalogue]
  rw [difference]
  change (generatedReturn p band trace source v).Contains _ at interval
  rcases witness with positive | negative
  · exact ne_of_gt (positive.trans_le interval.1)
  · exact ne_of_lt (interval.2.trans_lt negative)

end
end Navier.FreeSurfaceResponseCurl.ReciprocalGraph

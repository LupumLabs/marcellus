import Mathlib.Algebra.Module.BigOperators
import Mathlib.Algebra.Module.LinearMap.Basic
import Mathlib.Analysis.Convex.Combination
import Mathlib.LinearAlgebra.Matrix.Stochastic
import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.Tactic.Abel
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Module

/-! The finite triangular corrector, on the incoming and outgoing sides of each overlap.

The past is a finite list, newest window first. Index `j` represents age `j + 1`
on the current outgoing cut. The residual at age zero on the incoming side comes
from the current frozen window. A single scalar multiplies every residual within
one width. The physical choice is `-(rho * h)`.
-/

namespace Navier.ChronologicalCorrelation

open scoped BigOperators

set_option autoImplicit false
set_option warningAsError true

/-- On one frozen full window, first evolve, inject the source, then remap. -/
structure FrozenWindow (𝕜 V : Type*) [Field 𝕜] [AddCommGroup V] [Module 𝕜 V] where
  evolution : V →ₗ[𝕜] V
  overlap : V →ₗ[𝕜] V
  residual : V

variable {𝕜 V : Type*} [Field 𝕜] [AddCommGroup V] [Module 𝕜 V]

def FrozenWindow.source (w : FrozenWindow 𝕜 V) (scale : 𝕜) : V := scale • w.residual

/-- The homogeneous full-window map, in physical order. -/
def FrozenWindow.transport (w : FrozenWindow 𝕜 V) : V →ₗ[𝕜] V := w.overlap.comp w.evolution

/-- Use the recorded evolution and overlap matrices on the given nodal index type. -/
def FrozenWindow.ofMatrices {ι : Type*} [Fintype ι] (P M : Matrix ι ι 𝕜) (r : ι → 𝕜) :
    FrozenWindow 𝕜 (ι → 𝕜) := ⟨P.mulVecLin, M.mulVecLin, r⟩

/-- The source of age `j + 1`, on the current outgoing cut. -/
def transportedSource (scale : 𝕜) : List (FrozenWindow 𝕜 V) → ℕ → V
  | [], _ => 0
  | w :: _, 0 => w.overlap (w.source scale)
  | w :: past, j + 1 => w.transport (transportedSource scale past j)

@[simp] theorem transportedSource_newest (scale : 𝕜) (past : List (FrozenWindow 𝕜 V))
    (w : FrozenWindow 𝕜 V) :
    transportedSource scale (w :: past) 0 = w.overlap (w.source scale) := rfl

theorem transportedSource_age (scale : 𝕜) (past : List (FrozenWindow 𝕜 V))
    (w : FrozenWindow 𝕜 V) (j : ℕ) :
    transportedSource scale (w :: past) (j + 1) =
      w.overlap (w.evolution (transportedSource scale past j)) := rfl

theorem transportedSource_zero_prehistory (scale : 𝕜) (past : List (FrozenWindow 𝕜 V))
    (j : ℕ) (missing : past.length ≤ j) : transportedSource scale past j = 0 := by
  induction past generalizing j with
  | nil => rfl
  | cons w past ih =>
    cases j with
    | zero => simp at missing
    | succ j =>
      rw [transportedSource, ih j (by simpa using missing), map_zero]

private theorem transportedSource_at_origin (scale : 𝕜) (later earlier : List (FrozenWindow 𝕜 V))
    (origin : FrozenWindow 𝕜 V) :
    transportedSource scale (later ++ origin :: earlier) later.length =
      later.foldr (fun w v => w.transport v) (origin.overlap (origin.source scale)) := by
  induction later with
  | nil => rfl
  | cons w later ih =>
    simp only [List.cons_append, List.length_cons, transportedSource, List.foldr_cons, ih]

/-- With both pieces supplied in ordinary chronological order, the contributing
source crosses its own overlap and then precisely the following full windows. -/
theorem transportedSource_chronological (scale : 𝕜) (earlier later : List (FrozenWindow 𝕜 V))
    (origin : FrozenWindow 𝕜 V) :
    transportedSource scale (earlier ++ origin :: later).reverse later.length =
      later.foldl (fun v w => w.transport v) (origin.overlap (origin.source scale)) := by
  simpa only [List.reverse_append, List.reverse_cons, List.append_assoc, List.singleton_append,
    List.length_reverse, List.foldr_reverse] using
    transportedSource_at_origin scale later.reverse earlier.reverse origin

/-- Once the source lies in the retained part of the past, older data have no effect. -/
theorem transportedSource_append_of_lt (scale : 𝕜) (recent older : List (FrozenWindow 𝕜 V))
    (j : ℕ) (retained : j < recent.length) :
    transportedSource scale (recent ++ older) j = transportedSource scale recent j := by
  induction recent generalizing j with
  | nil => simp at retained
  | cons w recent ih =>
    cases j with
    | zero => rfl
    | succ j =>
      simp only [List.cons_append, transportedSource, ih j (by simpa using retained)]

theorem transportedSource_eq_smul_residual (scale : 𝕜) (past : List (FrozenWindow 𝕜 V)) (j : ℕ) :
    transportedSource scale past j = scale • transportedSource 1 past j := by
  induction past generalizing j with
  | nil => simp [transportedSource]
  | cons w past ih =>
    cases j with
    | zero => simp [transportedSource, FrozenWindow.source]
    | succ j => simp [transportedSource, ih]

def inverseWindowCount (𝕜 : Type*) [Field 𝕜] (K : ℕ) : 𝕜 := ((K + 1 : ℕ) : 𝕜)⁻¹

/-- The age `j + 1` has weight `(K - j) / (K + 1)` on the retained range. -/
def triangularWeight (𝕜 : Type*) [Field 𝕜] (K j : ℕ) : 𝕜 :=
  ((K : 𝕜) - j) * inverseWindowCount 𝕜 K

@[simp] theorem triangularWeight_oldest (K : ℕ) : triangularWeight 𝕜 K K = 0 := by
  simp [triangularWeight]

theorem triangularWeight_age (K j : ℕ) :
    triangularWeight 𝕜 K (j + 1) = triangularWeight 𝕜 K j - inverseWindowCount 𝕜 K := by
  simp only [triangularWeight, Nat.cast_add, Nat.cast_one]
  ring

theorem triangularWeight_newest [CharZero 𝕜] (K : ℕ) :
    triangularWeight 𝕜 K 0 = 1 - inverseWindowCount 𝕜 K := by
  have nonzero : ((K + 1 : ℕ) : 𝕜) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero K)
  simp only [triangularWeight, Nat.cast_zero, sub_zero, inverseWindowCount]
  field_simp [nonzero]
  simp

def transportedSum (K : ℕ) (scale : 𝕜) (past : List (FrozenWindow 𝕜 V)) : V :=
  ∑ j ∈ Finset.range K, transportedSource scale past j

/-- Recomputed directly from the previous `K` windows on the outgoing cut. -/
def outgoingPotential (K : ℕ) (scale : 𝕜) (past : List (FrozenWindow 𝕜 V)) : V :=
  ∑ j ∈ Finset.range K, triangularWeight 𝕜 K j • transportedSource scale past j

@[simp] theorem outgoingPotential_initial (K : ℕ) (scale : 𝕜) :
    outgoingPotential K scale ([] : List (FrozenWindow 𝕜 V)) = 0 := by
  simp [outgoingPotential, transportedSource]

theorem outgoingPotential_append_of_le (K : ℕ) (scale : 𝕜)
    (recent older : List (FrozenWindow 𝕜 V)) (retained : K ≤ recent.length) :
    outgoingPotential K scale (recent ++ older) = outgoingPotential K scale recent := by
  apply Finset.sum_congr rfl
  intro j hj
  rw [transportedSource_append_of_lt scale recent older j ((Finset.mem_range.mp hj).trans_le retained)]

/-- The completed defect before the current overlap. -/
def completedDefect (K : ℕ) (scale : 𝕜) (past : List (FrozenWindow 𝕜 V))
    (w : FrozenWindow 𝕜 V) : V :=
  inverseWindowCount 𝕜 K • (w.source scale + w.evolution (transportedSum K scale past))

/-- The completed incoming potential from the evolution equation. -/
def completedIncoming (K : ℕ) (scale : 𝕜) (past : List (FrozenWindow 𝕜 V))
    (w : FrozenWindow 𝕜 V) : V :=
  w.evolution (outgoingPotential K scale past) + w.source scale - completedDefect K scale past w

theorem evolution_source_identity (K : ℕ) (scale : 𝕜) (past : List (FrozenWindow 𝕜 V))
    (w : FrozenWindow 𝕜 V) :
    w.source scale = completedIncoming K scale past w - w.evolution (outgoingPotential K scale past)
      + completedDefect K scale past w := by
  unfold completedIncoming
  abel

/-- `g₀` is the current residual. Every older residual reaches this same incoming
cut through its original overlap, the intervening full windows, and the current evolution. -/
def incomingResidualTerm (past : List (FrozenWindow 𝕜 V)) (w : FrozenWindow 𝕜 V) : ℕ → V
  | 0 => w.residual
  | j + 1 => w.evolution (transportedSource 1 past j)

theorem incomingResidualTerm_zero_prehistory (past : List (FrozenWindow 𝕜 V)) (w : FrozenWindow 𝕜 V)
    (j : ℕ) (missing : past.length ≤ j) : incomingResidualTerm past w (j + 1) = 0 := by
  rw [incomingResidualTerm, transportedSource_zero_prehistory _ _ _ missing, map_zero]

theorem incomingResidualTerm_chronological (earlier later : List (FrozenWindow 𝕜 V))
    (origin w : FrozenWindow 𝕜 V) :
    incomingResidualTerm (earlier ++ origin :: later).reverse w (later.length + 1) =
      w.evolution (later.foldl (fun v step => step.transport v) (origin.overlap origin.residual)) := by
  rw [incomingResidualTerm, transportedSource_chronological, FrozenWindow.source, one_smul]

def residualMean (K : ℕ) (past : List (FrozenWindow 𝕜 V)) (w : FrozenWindow 𝕜 V) : V :=
  inverseWindowCount 𝕜 K • ∑ j ∈ Finset.range (K + 1), incomingResidualTerm past w j

theorem completedDefect_eq_residualMean (K : ℕ) (scale : 𝕜) (past : List (FrozenWindow 𝕜 V))
    (w : FrozenWindow 𝕜 V) : completedDefect K scale past w = scale • residualMean K past w := by
  have scaled : transportedSum K scale past = scale • transportedSum K 1 past := by
    simp only [transportedSum, Finset.smul_sum]
    exact Finset.sum_congr rfl fun j _ => transportedSource_eq_smul_residual scale past j
  have mean : residualMean K past w =
      inverseWindowCount 𝕜 K • (w.residual + w.evolution (transportedSum K 1 past)) := by
    rw [residualMean, Finset.sum_range_succ']
    simp only [incomingResidualTerm, transportedSum, map_sum, add_comm]
  rw [completedDefect, mean, scaled, map_smul, FrozenWindow.source, ← smul_add, smul_comm]

/-- Before the overlap, all retained old terms have lost one equal share and the
new source has the largest weight. The outgoing formula is independent of this expansion. -/
theorem completedIncoming_expansion [CharZero 𝕜] (K : ℕ) (scale : 𝕜)
    (past : List (FrozenWindow 𝕜 V)) (w : FrozenWindow 𝕜 V) :
    completedIncoming K scale past w =
      triangularWeight 𝕜 K 0 • w.source scale +
        ∑ j ∈ Finset.range K,
          triangularWeight 𝕜 K (j + 1) • w.evolution (transportedSource scale past j) := by
  simp only [completedIncoming, completedDefect, outgoingPotential, transportedSum, map_sum,
    map_smul, smul_add, Finset.smul_sum, triangularWeight_age, triangularWeight_newest,
    sub_smul, one_smul, Finset.sum_sub_distrib]
  abel

private theorem triangularSum_shift (K : ℕ) (f : ℕ → V) :
    (∑ j ∈ Finset.range K, triangularWeight 𝕜 K j • f j) =
      triangularWeight 𝕜 K 0 • f 0 +
        ∑ j ∈ Finset.range K, triangularWeight 𝕜 K (j + 1) • f (j + 1) := by
  calc
    _ = ∑ j ∈ Finset.range (K + 1), triangularWeight 𝕜 K j • f j := by
      rw [Finset.sum_range_succ]
      simp
    _ = _ := by rw [Finset.sum_range_succ', add_comm]

/-- The independently recomputed next outgoing potential equals the previous
incoming value after the actual overlap. Thus the remap has zero defect. -/
theorem outgoingPotential_after_overlap [CharZero 𝕜] (K : ℕ) (scale : 𝕜)
    (past : List (FrozenWindow 𝕜 V)) (w : FrozenWindow 𝕜 V) :
    outgoingPotential K scale (w :: past) = w.overlap (completedIncoming K scale past w) := by
  rw [outgoingPotential, triangularSum_shift, completedIncoming_expansion]
  simp [transportedSource, FrozenWindow.transport, map_sum]

@[simp] theorem outgoingPotential_zero_memory (scale : 𝕜) (past : List (FrozenWindow 𝕜 V)) :
    outgoingPotential 0 scale past = 0 := by simp [outgoingPotential]

@[simp] theorem completedDefect_zero_memory (scale : 𝕜) (past : List (FrozenWindow 𝕜 V))
    (w : FrozenWindow 𝕜 V) : completedDefect 0 scale past w = w.source scale := by
  simp [completedDefect, transportedSum, inverseWindowCount]

@[simp] theorem completedIncoming_zero_memory (scale : 𝕜) (past : List (FrozenWindow 𝕜 V))
    (w : FrozenWindow 𝕜 V) : completedIncoming 0 scale past w = 0 := by
  simp [completedIncoming]

@[simp] theorem residualMean_zero_memory (past : List (FrozenWindow 𝕜 V)) (w : FrozenWindow 𝕜 V) :
    residualMean 0 past w = w.residual := by
  simp [residualMean, inverseWindowCount, incomingResidualTerm]

/-- The first nontrivial memory retains the immediately preceding, already remapped source. -/
theorem one_window_corrector [CharZero 𝕜] (scale : 𝕜) (past : List (FrozenWindow 𝕜 V))
    (w : FrozenWindow 𝕜 V) :
    outgoingPotential 1 scale past = (2 : 𝕜)⁻¹ • transportedSource scale past 0 ∧
      completedDefect 1 scale past w =
        (2 : 𝕜)⁻¹ • (w.source scale + w.evolution (transportedSource scale past 0)) ∧
      completedIncoming 1 scale past w = (2 : 𝕜)⁻¹ • w.source scale := by
  norm_num [outgoingPotential, completedDefect, transportedSum, completedIncoming_expansion,
    triangularWeight, inverseWindowCount, Finset.sum_range_succ]

/-- At two windows, the oldest source still enters the defect but drops from the incoming potential. -/
theorem two_window_corrector [CharZero 𝕜] (scale : 𝕜) (past : List (FrozenWindow 𝕜 V))
    (w : FrozenWindow 𝕜 V) :
    outgoingPotential 2 scale past = (2 / 3 : 𝕜) • transportedSource scale past 0 +
        (1 / 3 : 𝕜) • transportedSource scale past 1 ∧
      completedDefect 2 scale past w = (1 / 3 : 𝕜) • (w.source scale +
        w.evolution (transportedSource scale past 0 + transportedSource scale past 1)) ∧
      completedIncoming 2 scale past w = (2 / 3 : 𝕜) • w.source scale +
        (1 / 3 : 𝕜) • w.evolution (transportedSource scale past 0) := by
  norm_num [outgoingPotential, completedDefect, transportedSum, completedIncoming_expansion,
    triangularWeight, inverseWindowCount, Finset.sum_range_succ, div_eq_mul_inv]

/-- Interpolation on the frozen window at elapsed fraction `t`. -/
def partialPotential (K : ℕ) (scale : 𝕜) (past : List (FrozenWindow 𝕜 V))
    (w : FrozenWindow 𝕜 V) (t : 𝕜) : V :=
  (1 - t) • outgoingPotential K scale past + t • completedIncoming K scale past w

@[simp] theorem partialPotential_start (K : ℕ) (scale : 𝕜) (past : List (FrozenWindow 𝕜 V))
    (w : FrozenWindow 𝕜 V) : partialPotential K scale past w 0 = outgoingPotential K scale past := by
  simp [partialPotential]

@[simp] theorem partialPotential_finish (K : ℕ) (scale : 𝕜) (past : List (FrozenWindow 𝕜 V))
    (w : FrozenWindow 𝕜 V) : partialPotential K scale past w 1 = completedIncoming K scale past w := by
  simp [partialPotential]

/-- The current overlap is needed only on the next outgoing cut. The prospective
incoming value and every partial query already use only the frozen evolution and word. -/
theorem incoming_independent_of_current_overlap (K : ℕ) (scale : 𝕜)
    (past : List (FrozenWindow 𝕜 V)) (w : FrozenWindow 𝕜 V) (M : V →ₗ[𝕜] V) :
    completedIncoming K scale past {w with overlap := M} = completedIncoming K scale past w ∧
      completedDefect K scale past {w with overlap := M} = completedDefect K scale past w ∧
      ∀ t, partialPotential K scale past {w with overlap := M} t = partialPotential K scale past w t :=
  ⟨rfl, rfl, fun _ => rfl⟩

/-- Acting on an outgoing vector, the elapsed evolution is `I + t (P - I)`. -/
def FrozenWindow.partialEvolution (w : FrozenWindow 𝕜 V) (t : 𝕜) (v : V) : V :=
  v + t • (w.evolution v - v)

/-- At a partial stop the remainder scales by the elapsed fraction of this very window.
The current overlap enters only if the query subsequently crosses the completed cut. -/
theorem partial_defect_eq_fraction (K : ℕ) (scale : 𝕜) (past : List (FrozenWindow 𝕜 V))
    (w : FrozenWindow 𝕜 V) (t : 𝕜) :
    w.partialEvolution t (outgoingPotential K scale past) + t • w.source scale -
        partialPotential K scale past w t = t • completedDefect K scale past w := by
  unfold FrozenWindow.partialEvolution partialPotential completedIncoming
  module

/-- In physical units the full residual average is multiplied by the elapsed
duration `s`, even when the window is queried before its full duration `h`. -/
theorem partial_defect_eq_elapsed_residualMean (K : ℕ) (rho s h : 𝕜) (duration : h ≠ 0)
    (past : List (FrozenWindow 𝕜 V)) (w : FrozenWindow 𝕜 V) :
    w.partialEvolution (s / h) (outgoingPotential K (-(rho * h)) past) +
        (s / h) • w.source (-(rho * h)) -
        partialPotential K (-(rho * h)) past w (s / h) =
      (-(rho * s)) • residualMean K past w := by
  rw [partial_defect_eq_fraction, completedDefect_eq_residualMean, smul_smul]
  congr 1
  field_simp

/-- Any older history can be discarded when the most recent part already has
`K` windows. This includes both traces, the defect, and every partial cut. -/
theorem triangular_locality (K : ℕ) (scale : 𝕜) (recent older : List (FrozenWindow 𝕜 V))
    (retained : K ≤ recent.length) (w : FrozenWindow 𝕜 V) :
    outgoingPotential K scale (recent ++ older) = outgoingPotential K scale recent ∧
      completedDefect K scale (recent ++ older) w = completedDefect K scale recent w ∧
      completedIncoming K scale (recent ++ older) w = completedIncoming K scale recent w ∧
      residualMean K (recent ++ older) w = residualMean K recent w ∧
      ∀ t, partialPotential K scale (recent ++ older) w t = partialPotential K scale recent w t := by
  have total (a : 𝕜) : transportedSum K a (recent ++ older) = transportedSum K a recent := by
    exact Finset.sum_congr rfl fun j hj =>
      transportedSource_append_of_lt a recent older j ((Finset.mem_range.mp hj).trans_le retained)
  have defect (a : 𝕜) : completedDefect K a (recent ++ older) w = completedDefect K a recent w := by
    simp only [completedDefect, total]
  have outgoing := outgoingPotential_append_of_le K scale recent older retained
  have incoming : completedIncoming K scale (recent ++ older) w = completedIncoming K scale recent w := by
    simp only [completedIncoming, outgoing, defect]
  refine ⟨outgoing, defect scale, incoming, ?_, fun t => ?_⟩
  · simpa only [completedDefect_eq_residualMean, one_smul] using defect 1
  · simp only [partialPotential, outgoing, incoming]

/-- Each residual lies in `S` and both linear stages preserve `S`. -/
def FrozenWindow.preservesSet (w : FrozenWindow 𝕜 V) (S : Set V) : Prop :=
  w.residual ∈ S ∧ Set.MapsTo w.evolution S S ∧ Set.MapsTo w.overlap S S

theorem transportedResidual_mem (S : Set V) (initial : (0 : V) ∈ S)
    (past : List (FrozenWindow 𝕜 V)) (admitted : ∀ w ∈ past, w.preservesSet S) (j : ℕ) :
    transportedSource (1 : 𝕜) past j ∈ S := by
  induction past generalizing j with
  | nil => exact initial
  | cons w past ih =>
    obtain ⟨residual, evolve, remap⟩ := admitted w List.mem_cons_self
    cases j with
    | zero => simpa only [transportedSource, FrozenWindow.source, one_smul] using remap residual
    | succ j =>
      exact remap (evolve (ih (fun v hv => admitted v (List.mem_cons_of_mem w hv)) j))

theorem incomingResidualTerm_mem (S : Set V) (initial : (0 : V) ∈ S)
    (past : List (FrozenWindow 𝕜 V)) (w : FrozenWindow 𝕜 V)
    (admitted : ∀ step ∈ w :: past, step.preservesSet S) (j : ℕ) :
    incomingResidualTerm past w j ∈ S := by
  obtain ⟨residual, evolve, _⟩ := admitted w List.mem_cons_self
  cases j with
  | zero => exact residual
  | succ j =>
    exact evolve (transportedResidual_mem S initial past
      (fun v hv => admitted v (List.mem_cons_of_mem w hv)) j)

/-- Apply once per endpoint coordinate. An identity endpoint row and zero raw
endpoint residual pin every transported source and both traces of the potential. -/
theorem triangular_endpoint_zero (coordinate : V →ₗ[𝕜] 𝕜) (K : ℕ) (scale : 𝕜)
    (past : List (FrozenWindow 𝕜 V)) (w : FrozenWindow 𝕜 V)
    (fixed : ∀ step ∈ w :: past, coordinate step.residual = 0 ∧
      (∀ v, coordinate (step.evolution v) = coordinate v) ∧
      (∀ v, coordinate (step.overlap v) = coordinate v)) :
    (∀ j, coordinate (transportedSource scale past j) = 0) ∧
      coordinate (transportedSum K scale past) = 0 ∧ coordinate (outgoingPotential K scale past) = 0 ∧
      coordinate (completedDefect K scale past w) = 0 ∧ coordinate (completedIncoming K scale past w) = 0 ∧
      ∀ t, coordinate (partialPotential K scale past w t) = 0 := by
  have stable (step : FrozenWindow 𝕜 V) (mem : step ∈ past) :
      step.preservesSet {v | coordinate v = 0} := by
    obtain ⟨r, e, m⟩ := fixed step (List.mem_cons_of_mem w mem)
    exact ⟨r, fun v hv => (e v).trans hv, fun v hv => (m v).trans hv⟩
  have raw (j : ℕ) : coordinate (transportedSource (1 : 𝕜) past j) = 0 :=
    transportedResidual_mem {v | coordinate v = 0} (map_zero coordinate) past stable j
  have source (j : ℕ) : coordinate (transportedSource scale past j) = 0 := by
    rw [transportedSource_eq_smul_residual, map_smul, raw, smul_zero]
  obtain ⟨residual, evolve, _⟩ := fixed w List.mem_cons_self
  have total : coordinate (transportedSum K scale past) = 0 := by
    simp [transportedSum, map_sum, source]
  have outgoing : coordinate (outgoingPotential K scale past) = 0 := by
    simp [outgoingPotential, map_sum, source]
  have defect : coordinate (completedDefect K scale past w) = 0 := by
    simp [completedDefect, FrozenWindow.source, residual, evolve, total]
  have incoming : coordinate (completedIncoming K scale past w) = 0 := by
    simp [completedIncoming, FrozenWindow.source, evolve, residual, outgoing, defect]
  refine ⟨source, total, outgoing, defect, incoming, fun t => ?_⟩
  simp [partialPotential, outgoing, incoming]

section Ordered

variable [LinearOrder 𝕜] [IsStrictOrderedRing 𝕜]

/-- A common convex set containing zero and preserved by the recorded stages
contains the entire finite residual average, including during startup. -/
theorem residualMean_mem_convex (S : Set V) (convex : Convex 𝕜 S) (initial : (0 : V) ∈ S)
    (K : ℕ) (past : List (FrozenWindow 𝕜 V)) (w : FrozenWindow 𝕜 V)
    (admitted : ∀ step ∈ w :: past, step.preservesSet S) : residualMean K past w ∈ S := by
  rw [residualMean, Finset.smul_sum]
  apply convex.sum_mem
  · intro j _
    exact inv_nonneg.mpr (Nat.cast_nonneg _)
  · simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul, inverseWindowCount]
    exact mul_inv_cancel₀ (Nat.cast_ne_zero.mpr (Nat.succ_ne_zero K))
  · exact fun j _ => incomingResidualTerm_mem S initial past w admitted j

/-- The componentwise interval of radius `B` on a nodal mesh. -/
def componentBox (ι : Type*) (B : 𝕜) : Set (ι → 𝕜) :=
  Set.Icc (fun _ => -B) (fun _ => B)

theorem mem_componentBox_iff {ι : Type*} {B : 𝕜} {v : ι → 𝕜} :
    v ∈ componentBox ι B ↔ ∀ i, |v i| ≤ B := by
  constructor
  · intro h i
    exact abs_le.mpr ⟨h.1 i, h.2 i⟩
  · intro h
    exact ⟨fun i => (abs_le.mp (h i)).1, fun i => (abs_le.mp (h i)).2⟩

/-- Row stochasticity of the actual two matrices suffices to bound the
transport of a source at every component, including exceptional boundary rows. -/
theorem FrozenWindow.ofMatrices_preserves_componentBox {ι : Type*} [Fintype ι] [DecidableEq ι]
    (P M : Matrix ι ι 𝕜) (r : ι → 𝕜) (B : 𝕜) (bounded : ∀ i, |r i| ≤ B)
    (evolution : P ∈ Matrix.rowStochastic 𝕜 ι) (overlap : M ∈ Matrix.rowStochastic 𝕜 ι) :
    (FrozenWindow.ofMatrices P M r).preservesSet (componentBox ι B) := by
  have maps (A : Matrix ι ι 𝕜) (stochastic : A ∈ Matrix.rowStochastic 𝕜 ι) :
      Set.MapsTo A.mulVecLin (componentBox ι B) (componentBox ι B) := by
    intro v hv
    rw [mem_componentBox_iff] at hv ⊢
    intro i
    change |∑ j, A i j * v j| ≤ B
    calc
      _ ≤ ∑ j, |A i j * v j| := Finset.abs_sum_le_sum_abs _ _
      _ = ∑ j, A i j * |v j| := by
        simp only [abs_mul, abs_of_nonneg (Matrix.nonneg_of_mem_rowStochastic stochastic)]
      _ ≤ ∑ j, A i j * B := Finset.sum_le_sum fun j _ =>
        mul_le_mul_of_nonneg_left (hv j) (Matrix.nonneg_of_mem_rowStochastic stochastic)
      _ = B := by rw [← Finset.sum_mul, Matrix.sum_row_of_mem_rowStochastic stochastic, one_mul]
  exact ⟨mem_componentBox_iff.mpr bounded, maps P evolution, maps M overlap⟩

/-- In particular, the nearest-even residual radius `B = 1 / 2` also bounds the mean. -/
theorem residualMean_component_bound {ι : Type*} (B : 𝕜) (nonneg : 0 ≤ B)
    (K : ℕ) (past : List (FrozenWindow 𝕜 (ι → 𝕜))) (w : FrozenWindow 𝕜 (ι → 𝕜))
    (admitted : ∀ step ∈ w :: past, step.preservesSet (componentBox ι B)) (i : ι) :
    |residualMean K past w i| ≤ B := by
  have zero_mem : (0 : ι → 𝕜) ∈ componentBox ι B :=
    mem_componentBox_iff.mpr fun _ => by simpa using nonneg
  exact mem_componentBox_iff.mp
    (residualMean_mem_convex _ (convex_Icc _ _) zero_mem K past w admitted) i

end Ordered

end Navier.ChronologicalCorrelation

/-- info: 'Navier.ChronologicalCorrelation.transportedSource_chronological' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.ChronologicalCorrelation.transportedSource_chronological

/-- info: 'Navier.ChronologicalCorrelation.completedDefect_eq_residualMean' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.ChronologicalCorrelation.completedDefect_eq_residualMean

/-- info: 'Navier.ChronologicalCorrelation.outgoingPotential_after_overlap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.ChronologicalCorrelation.outgoingPotential_after_overlap

/-- info: 'Navier.ChronologicalCorrelation.partial_defect_eq_elapsed_residualMean' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.ChronologicalCorrelation.partial_defect_eq_elapsed_residualMean

/-- info: 'Navier.ChronologicalCorrelation.triangular_endpoint_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.ChronologicalCorrelation.triangular_endpoint_zero

/-- info: 'Navier.ChronologicalCorrelation.residualMean_component_bound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.ChronologicalCorrelation.residualMean_component_bound

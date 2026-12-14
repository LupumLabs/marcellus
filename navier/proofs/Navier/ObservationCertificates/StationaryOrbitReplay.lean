import Navier.ObservationCertificates.StationaryReplayCapture
import Navier.StationaryReplayCapture.Signs

/-! Successful checks of the scoped arithmetic leaves imply the full
stationary variance-rate bound. The native adapter accounts for the
sparse views, word framing, and integer combination identities. -/

namespace Navier.ObservationCertificates.StationaryReplay

open Aeneas Aeneas.Std Result NavierStationaryReplayCapture
open Navier.StationaryReplayCapture
open StationaryKernel ResidualMemory

noncomputable section

variable {n : ℕ} {entry period generators : Usize}

/-- The vector views of one replay. Indices follow the Rust layout. -/
structure OrbitTape (n : ℕ) (entry period generators : Usize) where
  scale : ℤ
  coefficientScale : ℤ
  residual : Words n
  primal : Words n
  dual : Words n
  prefixRows : Fin (entry.val + 1) → Words n
  trace : Fin generators.val → Fin (period.val + 1) → Words n
  height : Fin generators.val → ℤ
  entryWeights : Fin generators.val → ℤ
  blockWeights : Fin generators.val → Fin generators.val → ℤ

def OrbitTape.wordOrbit (o : OrbitTape n entry period generators) :
    OrbitWords n entry.val period.val generators.val where
  scale := o.scale
  coefficientScale := o.coefficientScale
  residual := o.residual.read
  primal := o.primal.read
  dual := o.dual.read
  prefixRows j := (o.prefixRows j).read
  trace k j := (o.trace k j).read
  height := o.height
  entryWeights := o.entryWeights
  blockWeights := o.blockWeights

/-- An exact comparison at its required location in the checked tape. -/
def SignAt (tape : Slice replay.Comparison) (index : ℕ) (lhs rhs : ℤ) : Prop :=
  ∃ row, tape.val[index]? = some row ∧ row.lhs.val = lhs ∧ row.rhs.val = rhs

private theorem SignAt.le {tape : Slice replay.Comparison} {index : ℕ} {lhs rhs : ℤ}
    (atIndex : SignAt tape index lhs rhs)
    (safe : ∀ row ∈ tape.val, row.lhs.val ≤ row.rhs.val) : lhs ≤ rhs := by
  obtain ⟨row, index_eq, left_eq, right_eq⟩ := atIndex
  rw [← left_eq, ← right_eq]
  exact safe row (List.mem_of_getElem? index_eq)

/-- Native obligations around the emitted folds. The sign tape compares
each measured pairing at its actual prefix or generator residue index. -/
structure ReplayInput (t : LawTape n) (o : OrbitTape n entry period generators) where
  admission : t.Admission
  scale_pos : 0 < o.scale
  coefficientScale_pos : 0 < o.coefficientScale
  primal : ∀ i, t.ForwardCall o.primal i
    (t.transitionScale * (o.prefixRows 0).read i)
  residual : ∀ i, o.residual.read i = o.primal.read i - (o.prefixRows 0).read i
  dual : ∀ i, t.AdjointCall o.dual i
    (t.masses.read i * t.transitionScale * (o.dual.read i - o.residual.read i))
  prefixSteps : ∀ (j : Fin entry.val) i, t.ForwardCall (o.prefixRows j.castSucc) i
    (t.transitionScale * (o.prefixRows j.succ).read i)
  trace : ∀ k (j : Fin period.val) i, t.ForwardCall (o.trace k j.castSucc) i
    (t.transitionScale * (o.trace k j.succ).read i)
  entry_nonneg : ∀ j, 0 ≤ o.entryWeights j
  block_nonneg : ∀ k j, 0 ≤ o.blockWeights k j
  entryEq : ∀ i, OrbitWords.combination o.entryWeights (fun k => (o.trace k 0).read i) =
    o.coefficientScale * (o.prefixRows (Fin.last entry.val)).read i
  entry_height : OrbitWords.combination o.entryWeights o.height = o.coefficientScale * o.scale
  block : ∀ k i, OrbitWords.combination (o.blockWeights k) (fun j => (o.trace j 0).read i) =
    o.coefficientScale * (o.trace k (Fin.last period.val)).read i
  block_height : ∀ k, OrbitWords.combination (o.blockWeights k) o.height =
    o.coefficientScale * o.height k
  threshold : ℤ
  threshold_fold : t.PairCall o.dual (o.prefixRows 0) threshold
  prefixPairs : Slice replay.Comparison
  residuePairs : Slice replay.Comparison
  signs : replay.check_signs prefixPairs residuePairs entry period generators = ok true
  early : ∀ j : Fin (entry.val + 1), 0 < j.val → j.val < entry.val →
    ∃ measured, t.PairCall o.dual (o.prefixRows j) measured ∧
      SignAt prefixPairs (j.val - 1) measured threshold
  phases : ∀ k (j : Fin period.val),
    ∃ measured, t.PairCall o.dual (o.trace k j.castSucc) measured ∧
      SignAt residuePairs (k.val * period.val + j.val) (measured * o.scale) (threshold * o.height k)
  primal_square : ℤ
  seed_square : ℤ
  primal_pair : t.PairCall o.primal o.primal primal_square
  seed_pair : t.PairCall (o.prefixRows 0) (o.prefixRows 0) seed_square
  rate_word : I128
  rate_sub : rate_word.val = primal_square - seed_square

theorem ReplayInput.valid {t : LawTape n} {o : OrbitTape n entry period generators}
    (input : ReplayInput t o) : o.wordOrbit.Valid t.law := by
  have signs := check_signs_accepted input.signs
  have threshold_eq := t.pair_exact input.threshold_fold
  refine {
    scale_pos := input.scale_pos
    coefficientScale_pos := input.coefficientScale_pos
    period_pos := signs.period_pos
    primal := fun i => t.forward_exact (input.primal i)
    residual := input.residual
    dual := fun i => t.adjoint_exact (input.dual i)
    prefixSteps := fun j i => t.forward_exact (input.prefixSteps j i)
    trace := fun k j i => t.forward_exact (input.trace k j i)
    entry_nonneg := input.entry_nonneg
    block_nonneg := input.block_nonneg
    entryEq := input.entryEq
    entry_height := input.entry_height
    block := input.block
    block_height := input.block_height
    early := ?_
    phases := ?_ }
  · intro j positive before
    obtain ⟨measured, fold, comparison⟩ := input.early j positive before
    change t.law.pair o.dual.read (o.prefixRows j).read ≤
      t.law.pair o.dual.read (o.prefixRows 0).read
    rw [t.pair_exact fold, threshold_eq]
    exact comparison.le signs.prefix_safe
  · intro k j
    obtain ⟨measured, fold, comparison⟩ := input.phases k j
    change t.law.pair o.dual.read (o.trace k j.castSucc).read * o.scale ≤
      t.law.pair o.dual.read (o.prefixRows 0).read * o.height k
    rw [t.pair_exact fold, threshold_eq]
    exact comparison.le signs.residue_safe

/-- The finite bound uses the actual stationary law, its actual residual,
and the exact rate returned by the adapter. -/
theorem ReplayInput.certified {t : LawTape n} {o : OrbitTape n entry period generators}
    (input : ReplayInput t o) :
    let K := t.law.kernel (t.admit input.admission)
    let rate : ℝ := (input.rate_word.val : ℝ) / ((t.massScale : ℝ) * o.scale * o.scale)
    K.varianceRate (decode o.scale o.primal.read) = rate ∧
      ∀ k, 0 < k → normalizedVariance K (decode o.scale o.residual.read) k ≤ rate := by
  have rate := OrbitWords.rate_eq (t.admit input.admission) input.valid
  change _ = ((t.law.pair o.primal.read o.primal.read -
    t.law.pair (o.prefixRows 0).read (o.prefixRows 0).read : ℤ) : ℝ) / _ at rate
  rw [t.pair_exact input.primal_pair, t.pair_exact input.seed_pair, ← input.rate_sub] at rate
  dsimp only
  refine ⟨rate, fun k positive => ?_⟩
  exact (OrbitWords.all_horizons (t.admit input.admission) input.valid k positive).trans_eq rate

end

end Navier.ObservationCertificates.StationaryReplay

/-- info: 'Navier.ObservationCertificates.StationaryReplay.ReplayInput.certified'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.ObservationCertificates.StationaryReplay.ReplayInput.certified

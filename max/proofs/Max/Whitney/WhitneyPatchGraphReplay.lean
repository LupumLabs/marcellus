import Max.Whitney.WhitneyPatchGraphData
import Max.Whitney.WhitneyPatchGraphRegressions
import Max.Whitney.WhitneyGraphKernelEval
import Max.Whitney.WhitneyGraphKernelSoundness

/-! Replay of the cyclic three-wedge ball through the captured seam-graph admission scans. The
generated data follow the Rust fixture's edge order and orientation; this module binds them to
the geometry, supports and probe of `WhitneyPatchGraphRegressions.Ball` by kernel evaluation.
The captured scans admit the face seams `01, 02, 12`, which glues the ball through
`admission_glued`, and refuse each two-seam list at its recorded first edge. A nonconforming
adjoint, the fixture's conforming adjoint plus the wedge-0 gradient at `c₀`, balances the
fixture's reactions against its covector and excludes both budgets of the Rust test through
`Balanced.excludes`, although it breaks seam `02`. Only the full-coordinate adjoint is replayed;
the Rust test's chart-coordinate path is not. -/

namespace Max.WhitneyPatchGraphReplay

open Aeneas Aeneas.Std
open MaxWhitneyGraphSource.patch_curl.graph.kernel (first_bad_seam earlier_neighbors)
open WhitneyGraphKernelEval (badRun earlierRun)
open WhitneyChainKernelSoundness (bitAt)
open WhitneyGraphKernelSoundness (wordAt admission_glued)
open WhitneyPatchGraphTopology (Ordered Glued)
open WhitneyPatchChainSoundness (Fields restrict chainForm chainWork)
open WhitneyPatchGraphSoundness
open WhitneyPatchGraphData
open WhitneyPatchGraphRegressions
open WhitneyPatchGraphRegressions.Ball (active curl work chart curl_posSemidef faceLeft
  faceRight)

set_option autoImplicit false
set_option maxRecDepth 32768

/-! The fixture's geometry is the ball's. -/

/-- The five ball vertices are the first five fixture ticks; the sixth is the source centre. -/
theorem point_eq : ∀ v : Fin 5, point v.castSucc = Ball.point v := by
  decide +kernel

theorem corners_eq : ∀ c k, targetCorners c k = (Ball.corners c k).castSucc := by
  decide +kernel

theorem owner_eq : ∀ c, owner c = Ball.owner c := by
  decide +kernel

/-- Rust edge `r` and ball edge `e` join the same two vertices. -/
def sameEdge (r : Fin targetEdgeCount) (e : Fin 10) : Bool :=
  let (a, b) := Ball.ends e
  targetEdges r == (a.castSucc, b.castSucc) || targetEdges r == (b.castSucc, a.castSucc)

/-- The ball edge of each Rust edge, and back, by search. -/
def ballEdge (r : Fin targetEdgeCount) : Fin 10 := ((List.finRange 10).find? (sameEdge r)).getD 0
def rustEdge (e : Fin 10) : Fin targetEdgeCount :=
  ((List.finRange 10).find? fun r => sameEdge r e).getD 0

/-- `+1` where the Rust edge runs from the lower to the higher vertex, as the ball's does. -/
def orientation (r : Fin targetEdgeCount) : ℚ :=
  let (a, b) := Ball.ends (ballEdge r)
  if targetEdges r = (a.castSucc, b.castSucc) then 1 else -1

theorem ballEdge_same : ∀ r, sameEdge r (ballEdge r) = true := by decide +kernel

theorem edge_bijection : (∀ r, rustEdge (ballEdge r) = r) ∧ ∀ e, ballEdge (rustEdge e) = e := by
  decide +kernel

/-- The occurrence table is the membership of the Rust patch edge lists. -/
theorem occurrence_iff : ∀ r p, occurrence r p = true ↔ ∃ k, patchEdges p k = r := by
  decide +kernel

/-- Patch `p` lists Rust edge `r` if and only if the ball's support of patch `p` contains its
ball edge. -/
theorem occurrence_active : ∀ r p, occurrence r p = true ↔ ballEdge r ∈ active p := by
  decide +kernel

/-- The fixture probe is the ball's test field, edge by edge, up to orientation. -/
theorem probe_eq : ∀ r, Ball.field (ballEdge r) = orientation r * probe r := by
  decide +kernel

theorem seams_eq : seamLeft = faceLeft ∧ seamRight = faceRight := by decide

/-! Both captured scans on the fixture. -/

/-- The occurrence word of Rust edge `r`, one entry per patch. `check_supports` in
`src/patch_curl/chain.rs` builds the same word from each patch's edge list, which the Rust test
compares with `PATCH_EDGES`; the correspondence is checked by inspection. -/
def occursWord (r : Fin targetEdgeCount) : Slice Bool :=
  ⟨List.ofFn (occurrence r), by
    have count : 3 ≤ UScalar.cMax .Usize := by decide
    simpa [UScalar.rMax, Usize.rMax, Usize.max, Usize.numBits] using
      count.trans (UScalar.cMax_le_rMax .Usize)⟩

private theorem occursWord_bit (r : Fin targetEdgeCount) (p : Fin 3) :
    bitAt (occursWord r) p.val = occurrence r p := by
  change ((List.ofFn (occurrence r))[p.val]?.getD false) = _
  rw [List.getElem?_ofFn, dif_pos p.isLt]
  rfl

private def admitsSeams : Result (Option Usize) → Bool
  | .ok none => true
  | _ => false

private theorem admitsSeams_iff (result : Result (Option Usize)) :
    admitsSeams result = true ↔ result = .ok none := by
  rcases result with (_ | _ | _) | _ <;> simp [admitsSeams]

private def agrees (expected : Bool) : Result Bool → Bool
  | .ok found => found == expected
  | _ => false

private theorem agrees_iff (expected : Bool) (result : Result Bool) :
    agrees expected result = true ↔ result = .ok expected := by
  cases result <;> simp [agrees]

theorem seams_replay : first_bad_seam leftWords rightWords patchWord = .ok none :=
  (badRun leftWords rightWords patchWord).property.symm.trans
    ((admitsSeams_iff _).mp (by decide +kernel))

theorem occurrences_replay :
    ∀ r, earlier_neighbors (occursWord r) leftWords rightWords = .ok true := by
  have all : ∀ r, agrees true (earlierRun (occursWord r) leftWords rightWords).val = true := by
    decide +kernel
  intro r
  exact (earlierRun _ _ _).property.symm.trans ((agrees_iff _ _).mp (all r))

/-- Each two-seam list passes the declaration scan. -/
theorem open_seams_declared :
    ∀ j, first_bad_seam (openLeftWords j) (openRightWords j) patchWord = .ok none := by
  have all : ∀ j, admitsSeams (badRun (openLeftWords j) (openRightWords j) patchWord).val = true :=
    by decide +kernel
  intro j
  exact (badRun _ _ _).property.symm.trans ((admitsSeams_iff _).mp (all j))

/-- Each two-seam list `[01, 02]`, `[01, 12]` and `[02, 12]` passes every edge before its
recorded refusal edge, `5`, `1` and `0` in the Rust order, and is refused there. The oracle
emits the lists and edges from its own scan; that they are the literals of
`rooted_pairs_and_two_seam_lists_fail_the_scan` is checked by inspection. -/
theorem open_seams_refused (j : Fin 3) :
    (∀ r < openRefusal j, earlier_neighbors (occursWord r) (openLeftWords j) (openRightWords j) =
        .ok true) ∧
      earlier_neighbors (occursWord (openRefusal j)) (openLeftWords j) (openRightWords j) =
        .ok false := by
  have before : ∀ j, ∀ r < openRefusal j,
      agrees true (earlierRun (occursWord r) (openLeftWords j) (openRightWords j)).val = true := by
    decide +kernel
  have at_ : ∀ j, agrees false
      (earlierRun (occursWord (openRefusal j)) (openLeftWords j) (openRightWords j)).val = true :=
    by decide +kernel
  exact ⟨fun r lt => (earlierRun _ _ _).property.symm.trans ((agrees_iff _ _).mp (before j r lt)),
    (earlierRun _ _ _).property.symm.trans ((agrees_iff _ _).mp (at_ j))⟩

/-- The two-seam lists and refusal edges, as literals to compare with the Rust test. -/
theorem open_lists :
    (∀ j (k : Fin 2), wordAt (openLeftWords j) k = (![![0, 0], ![0, 1], ![0, 1]] : Fin 3 → _) j k) ∧
      (∀ j (k : Fin 2),
        wordAt (openRightWords j) k = (![![1, 2], ![1, 2], ![2, 2]] : Fin 3 → _) j k) ∧
      openRefusal = ![5, 1, 0] := by
  decide +kernel

/-- Through `admission_glued`, the two passing captured scans make the face seams ordered and
every ball edge's occurrence graph preconnected. -/
theorem face_glued : Ordered faceLeft faceRight ∧ Glued faceLeft faceRight active :=
  admission_glued faceLeft faceRight leftWords rightWords active patchWord (by decide)
    (by decide) (by decide +kernel) (fun e => occursWord (rustEdge e))
    (fun _ => by simp [occursWord, Slice.length])
    (fun e i => by
      rw [occursWord_bit, occurrence_active, edge_bijection.2])
    seams_replay fun _ => occurrences_replay _

/-! The nonconforming adjoint of `nonconforming_adjoints_exclude_by_balance_alone`. -/

/-- The fixture's conforming adjoint field in the ball's edge order and orientation. -/
def adjointField (e : Fin 10) : ℚ := orientation (rustEdge e) * field (rustEdge e)

/-- The fixture's patch-0 broken coefficient at a ball edge, in the ball's orientation, or zero
if the edge is not on patch 0. -/
def brokenAt (e : Fin 10) : ℚ :=
  ((List.finRange 6).find? fun k => patchEdges 0 k == rustEdge e).elim 0
    fun k => orientation (rustEdge e) * brokenField k

/-- `BROKEN_FIELD`: `brokenAt` on patch 0 and zero on patches 1 and 2. -/
def broken : Fields active ℚ := fun i a => if i = 0 then brokenAt a.val else 0

/-- The transcribed broken field is the ball's `broken`, the unit-work gradient on wedge 0. -/
theorem broken_eq : broken = Ball.broken := by
  have table : ∀ i a, a ∈ active i → (if i = 0 then brokenAt a else 0) = Ball.brokenTable i a := by
    decide +kernel
  funext i a
  exact table i a.val a.property

/-- The Rust test's adjoint: the conforming one with the broken field added on patch 0. -/
def nonconforming : Fields active ℚ := restrict active adjointField + broken

private theorem seamEdge_mem :
    ∀ s m, ballEdge (seamEdges s m) ∈ seam active faceLeft faceRight s := by
  intro s m
  change _ ∈ active (faceLeft s) ∧ _ ∈ active (faceRight s)
  revert s m
  decide +kernel

/-- The fixture's seam reactions, converted to the ball's orientation. -/
def reactions (row : Fin 3 → Fin 3 → ℚ) : Reactions (F := ℚ) active faceLeft faceRight :=
  fun s => ∑ m, (orientation (seamEdges s m) * row s m) •
    LinearMap.proj ⟨ballEdge (seamEdges s m), seamEdge_mem s m⟩

/-- The fixture covector on the single original work row. -/
def multiplier : ℚ →ₗ[ℚ] ℚ := covector • LinearMap.id

/-- Balance against the fixture covector and reactions at every patch, checked on each of the
eighteen coordinate rows. No seam matching is used. -/
theorem nonconforming_balanced : Balanced active faceLeft faceRight (chart faceLeft faceRight)
    (reactions seamReaction) nonconforming multiplier := by
  refine Balanced.ofBasis active faceLeft faceRight (fun i => Pi.basisFun ℚ (active i))
    (fun i => (curl_posSemidef i).isSymm) ?_
  simp only [Pi.basisFun_apply]
  decide +kernel

theorem nonconforming_energy :
    reducedEnergy active faceLeft faceRight (chart faceLeft faceRight) nonconforming = minimum := by
  decide +kernel

/-- Seam `02` compares different coefficients on Rust edge `1`, `c₀a`, while seams `01` and
`12` agree. -/
theorem nonconforming_seams :
    nonconforming 0 ⟨ballEdge 1, (seamEdge_mem 1 1).1⟩ ≠
        nonconforming 2 ⟨ballEdge 1, (seamEdge_mem 1 1).2⟩ ∧
      leftSeam active faceLeft faceRight 0 (nonconforming (faceLeft 0)) =
        rightSeam active faceLeft faceRight 0 (nonconforming (faceRight 0)) ∧
      leftSeam active faceLeft faceRight 2 (nonconforming (faceLeft 2)) =
        rightSeam active faceLeft faceRight 2 (nonconforming (faceRight 2)) := by
  have agree : ∀ s : Fin 3, s ≠ 1 → ∀ (e : Fin 10) (hl : e ∈ active (faceLeft s))
      (hr : e ∈ active (faceRight s)),
      nonconforming (faceLeft s) ⟨e, hl⟩ = nonconforming (faceRight s) ⟨e, hr⟩ := by
    decide +kernel
  refine ⟨by decide +kernel, funext fun a => ?_, funext fun a => ?_⟩
  · exact agree 0 (by decide) a.1 a.2.1 a.2.2
  · exact agree 2 (by decide) a.1 a.2.1 a.2.2

theorem nonconforming_not_matched : ¬ Matched active faceLeft faceRight nonconforming :=
  fun h => nonconforming_seams.1 (congrFun (h 1) ⟨ballEdge 1, seamEdge_mem 1 1⟩)

/-- For every budget below `minimum`, `3/4`, the strict comparison of `Balanced.excludes` holds
at the original work `1`. -/
theorem strict {budget : ℚ} (low : budget < minimum) :
    budget * reducedEnergy active faceLeft faceRight (chart faceLeft faceRight) nonconforming <
      (multiplier originalWork)^2 := by
  rw [nonconforming_energy]
  norm_num [multiplier, covector, originalWork, minimum] at low ⊢
  linarith

/-- For every budget below `minimum`, no global coefficient vector reaches the original work
within that budget, by `Balanced.excludes` on the nonconforming adjoint. -/
theorem excludes_below {budget : ℚ} (low : budget < minimum) :
    ¬ ∃ g : Fin 10 → ℚ, let x := restrict active g
      chainWork active work x = originalWork ∧ chainForm active curl x x ≤ budget :=
  nonconforming_balanced.excludes active faceLeft faceRight curl_posSemidef originalWork budget
    (strict low)

/-- The two budgets of the Rust test, `2/4` and `3221225468/4294967292`, are excluded. -/
theorem nonconforming_excludes :
    (¬ ∃ g : Fin 10 → ℚ, let x := restrict active g
      chainWork active work x = originalWork ∧ chainForm active curl x x ≤ belowMinimum) ∧
    ¬ ∃ g : Fin 10 → ℚ, let x := restrict active g
      chainWork active work x = originalWork ∧ chainForm active curl x x ≤ tightBelowMinimum :=
  ⟨excludes_below (by norm_num [belowMinimum, minimum]),
    excludes_below (by norm_num [tightBelowMinimum, minimum])⟩

/-- At `minimum` the comparison fails, matching the Rust test's `AdjointDoesNotExclude` there. -/
theorem minimum_not_strict :
    ¬ minimum * reducedEnergy active faceLeft faceRight (chart faceLeft faceRight) nonconforming <
      (multiplier originalWork)^2 := by
  rw [nonconforming_energy]
  norm_num [multiplier, covector, originalWork, minimum]

/-- The fixture reactions with the entry of seam `02` on Rust edge `1` negated, as in the Rust
test. -/
def flipped : Fin 3 → Fin 3 → ℚ := fun s m => if s = 1 ∧ m = 1 then -seamReaction s m
  else seamReaction s m

/-- Balance fails for the flipped reactions. The proof evaluates the row of patch `0` on Rust
edge `1`, where the Rust test reports `PatchEquilibrium`. -/
theorem flipped_unbalanced : ¬ Balanced active faceLeft faceRight (chart faceLeft faceRight)
    (reactions flipped) nonconforming multiplier := by
  intro h
  have := h.station 0 (Pi.single ⟨ballEdge 1, (seamEdge_mem 1 1).1⟩ 1)
  revert this
  decide +kernel

end Max.WhitneyPatchGraphReplay

/-- info: 'Max.WhitneyPatchGraphReplay.occurrence_active' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.WhitneyPatchGraphReplay.occurrence_active

/-- info: 'Max.WhitneyPatchGraphReplay.probe_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.WhitneyPatchGraphReplay.probe_eq

/-- info: 'Max.WhitneyPatchGraphReplay.seams_replay' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.WhitneyPatchGraphReplay.seams_replay

/-- info: 'Max.WhitneyPatchGraphReplay.occurrences_replay' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.WhitneyPatchGraphReplay.occurrences_replay

/-- info: 'Max.WhitneyPatchGraphReplay.open_seams_refused' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.WhitneyPatchGraphReplay.open_seams_refused

/-- info: 'Max.WhitneyPatchGraphReplay.face_glued' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.WhitneyPatchGraphReplay.face_glued

/-- info: 'Max.WhitneyPatchGraphReplay.broken_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.WhitneyPatchGraphReplay.broken_eq

/-- info: 'Max.WhitneyPatchGraphReplay.nonconforming_balanced' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.WhitneyPatchGraphReplay.nonconforming_balanced

/-- info: 'Max.WhitneyPatchGraphReplay.nonconforming_not_matched' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.WhitneyPatchGraphReplay.nonconforming_not_matched

/-- info: 'Max.WhitneyPatchGraphReplay.nonconforming_excludes' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.WhitneyPatchGraphReplay.nonconforming_excludes

/-- info: 'Max.WhitneyPatchGraphReplay.minimum_not_strict' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.WhitneyPatchGraphReplay.minimum_not_strict

/-- info: 'Max.WhitneyPatchGraphReplay.flipped_unbalanced' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.WhitneyPatchGraphReplay.flipped_unbalanced

import Navier.Stokes3ArchivedRowMaximumCapture.HitCount
import Navier.Stokes3ArchivedRowMaximumCapture.ScreenSlots
import Navier.Stokes3ArchivedRowMaximumCapture.MaximumForward

/-! Forward success from the exact emitted prices on the checked finite catalogue. -/

open Aeneas Aeneas.Std Result
open Navier.Stokes3Analytic Navier.Stokes3Analytic.Observation
open NavierStokes3MixedCoreCapture

namespace NavierStokes3ArchivedRowMaximumCapture

open cartesian.stokes3.certificate.observation.row.mixed_core (input_at Maximum fixture_maximum)
open NavierStokes3MixedCoreCapture.cartesian.stokes3.certificate.observation.row.mixed_core
  (mixed_core_q40)

set_option autoImplicit false

private theorem nonzero_coordinates (j : Mode) :
    (j 0 ≠ 0 ∨ j 1 ≠ 0 ∨ j 2 ≠ 0) ↔ j ≠ 0 := by
  constructor
  · rintro (h | h | h) zero
    · exact h (congrFun zero 0)
    · exact h (congrFun zero 1)
    · exact h (congrFun zero 2)
  · intro nonzero
    by_contra! zeros
    apply nonzero
    funext i
    fin_cases i
    · exact zeros.1
    · exact zeros.2.1
    · exact zeros.2.2

/-- The count predicate agrees exactly with the analytic candidate list,
using the original adjugate and the outward cutoff equivalence. -/
theorem slotHit_iff (k : ℕ) :
    slotHit k = true ↔ slotMode (k : ℤ) ∈ SharpNormal.candidateInputs := by
  have cutoff := SharpNormal.near_iff_square_of_bracket
    EnergyBasis.fixture_scaled SharpNormal.pi_words_bracket.1 SharpNormal.pi_words_bracket.2
    (slotMode (k : ℤ))
  have formula : slotHit k = decide ((slotMode (k : ℤ) 0 ≠ 0 ∨
      slotMode (k : ℤ) 1 ≠ 0 ∨ slotMode (k : ℤ) 2 ≠ 0) ∧
      SharpNormal.adjTest (slotMode (k : ℤ)) ∧ SharpNormal.fixtureWaveSq (slotMode (k : ℤ)) ≤ 9118) := rfl
  simp only [formula, decide_eq_true_eq, nonzero_coordinates, SharpNormal.mem_candidateInputs,
    ← SharpNormal.adjTest_iff, cutoff]
  tauto

private def rankWord (i : Fin 7657) : I32 :=
  I32.ofIntCore (i.val : ℤ) (by
    have inside := i.isLt
    norm_num [IScalarTy.numBits]
    omega)

private theorem rankWord_val (i : Fin 7657) : (rankWord i).val = (i.val : ℤ) :=
  I32.ofInt_val_eq _

private theorem reply_at_rank (i : Fin 7657) :
    ∃ (reply : Option I128) (words : ModeWords),
      input_at (rankWord i) = ok words ∧ mixed_core_q40 words = ok (.Ok reply) ∧
      reply.isSome = slotHit i.val ∧
      ∀ cost, reply = some cost → modeOfWords words ∈ SharpNormal.candidateInputs ∧ 0 ≤ cost.val := by
  have inside := i.isLt
  obtain ⟨words, decoded, mode, missed, priced⟩ :=
    price_at_slot (rankWord i) (by rw [rankWord_val]; omega) (by rw [rankWord_val]; omega)
  have hit : slotHit i.val = true ↔ slotMode (rankWord i).val ∈ SharpNormal.candidateInputs := by
    rw [rankWord_val]
    exact slotHit_iff i.val
  by_cases kept : slotMode (rankWord i).val ∈ SharpNormal.candidateInputs
  · obtain ⟨cost, call, nonneg⟩ := priced kept
    refine ⟨some cost, words, decoded, call, (hit.mpr kept).symm, ?_⟩
    intro other same
    cases same
    exact ⟨mode ▸ kept, nonneg⟩
  · have bit : slotHit i.val = false := Bool.eq_false_iff.mpr (fun b => kept (hit.mp b))
    refine ⟨none, words, decoded, missed kept, bit.symm, ?_⟩
    intro cost impossible
    cases impossible

private theorem finRange_values (n : ℕ) :
    (List.finRange n).map Fin.val = List.range n := by
  apply List.ext_getElem
  · simp
  · intro i _ _
    simp

private theorem select_ofFn {α : Type} {n : Nat} (f : Fin n → α)
    (i : Fin (List.ofFn f).length) :
    (List.ofFn f)[i] = f (Fin.cast List.length_ofFn i) :=
  List.getElem_ofFn i.isLt

private theorem matched_ofFn {n : Nat} (reply : Fin n → Option I128)
    (calls : ∀ (j : Fin n) (i : I32), i.val = (j.val : ℤ) →
      ∃ a : ModeWords, input_at i = ok a ∧ mixed_core_q40 a = ok (.Ok (reply j))) :
    MatchesSlots 0 (List.ofFn reply) := by
  intro k i located
  let j : Fin n := Fin.cast List.length_ofFn k
  have position : i.val = (j.val : ℤ) := by
    change i.val = (k.val : ℤ)
    exact located.trans (zero_add _)
  obtain ⟨a, read, price⟩ := calls j i position
  have exactReply : (List.ofFn reply)[k] = reply j := select_ofFn reply k
  exact ⟨a, read, price.trans (congrArg (fun r => ok (core.result.Result.Ok r)) exactReply.symm)⟩

private theorem count_on_ranks (n : Nat) :
    (List.finRange n).countP (fun i => slotHit i.val) = (List.range n).countP slotHit := by
  calc
    _ = ((List.finRange n).map Fin.val).countP slotHit :=
      (List.countP_map (p := slotHit) (f := Fin.val)).symm
    _ = _ := congrArg (List.countP slotHit) (finRange_values n)

/-- The actual emitted maximum succeeds with count 584 if every actual retained price
satisfies the strict Q40 guard. The decoder, misses, nonnegative prices and hit count are
proved for the same ordered traversal. -/
theorem fixture_maximum_succeeds_of_price_upper
    (upper : ∀ (a : ModeWords) (cost : I128), modeOfWords a ∈ SharpNormal.candidateInputs →
      mixed_core_q40 a = ok (.Ok (some cost)) → 100 * cost.val < 46 * 2 ^ 40) :
    ∃ out : Maximum, fixture_maximum = ok (.Ok out) ∧ out.count = 584#u16 := by
  classical
  choose reply words decoded returned hit valid using reply_at_rank
  let slots := List.ofFn reply
  have length : slots.length = 7657 := List.length_ofFn
  have matching : MatchesSlots 0 slots := matched_ofFn reply (by
    intro j i position
    have index : i = rankWord j :=
      IScalar.eq_of_val_eq (position.trans (rankWord_val j).symm)
    exact ⟨words j, index.symm ▸ decoded j, returned j⟩)
  have count : slots.countP Option.isSome = 584 := by
    calc
      _ = (List.finRange 7657).countP (fun i => slotHit i.val) := by
        change (List.ofFn reply).countP Option.isSome = _
        rw [List.ofFn_eq_map, List.countP_map]
        apply List.countP_congr
        intro i _
        simp only [Function.comp_apply, hit i]
      _ = _ := (count_on_ranks 7657).trans slot_hit_count
  have prices (cost : I128) (present : some cost ∈ slots) :
      0 ≤ cost.val ∧ 100 * cost.val < 46 * 2 ^ 40 := by
    obtain ⟨i, selected⟩ := List.mem_ofFn.mp present
    obtain ⟨retained, nonneg⟩ := valid i cost selected
    exact ⟨nonneg, upper (words i) cost retained (selected ▸ returned i)⟩
  exact ⟨_, fixture_maximum_returns_of_slots slots length matching count prices, rfl⟩

end NavierStokes3ArchivedRowMaximumCapture

/-- info: 'NavierStokes3ArchivedRowMaximumCapture.slotHit_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms NavierStokes3ArchivedRowMaximumCapture.slotHit_iff

/-- info: 'NavierStokes3ArchivedRowMaximumCapture.fixture_maximum_succeeds_of_price_upper' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms NavierStokes3ArchivedRowMaximumCapture.fixture_maximum_succeeds_of_price_upper

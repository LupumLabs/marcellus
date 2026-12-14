import Navier.CompleteWork.Kernel

/-! Canonical bounded-register representatives used only in checked proofs.
Existence follows from the verified arithmetic; no evaluator or external
numeric output supplies a source-call equality. -/
namespace Navier.CompleteWork.Representation

open Aeneas Aeneas.Std Result WP
open NavierCompleteWorkSource
open Navier.SourceProofs.Inventory Navier.SourceProofs.Accumulation
open Kernel
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxRecDepth 16384
noncomputable section

private theorem equal_value_digits (first last : List Std.U64) (count : ℕ)
    (same : value first count=value last count) :
    ∀ index,index<count → first[index]!.val=last[index]!.val := by
  induction count with
  | zero => intro index inside; omega
  | succ count ih =>
    have digit : first[count]!.val=last[count]!.val := by
      rcases lt_trichotomy first[count]!.val last[count]!.val with smaller | equal | larger
      · have ordered := value_lt first last count smaller
        omega
      · exact equal
      · have ordered := value_lt last first count larger
        omega
    have before : value first count=value last count :=
      (value_equal_digit first last count digit .eq).mp same
    intro index inside
    by_cases current : index=count
    · simpa only [current] using digit
    · exact ih before index (by omega)

theorem natValue_injective (first last : Natural) (same : natValue first=natValue last) : first=last := by
  have digits := equal_value_digits first.limbs.val last.limbs.val 64 same
  have arrays : first.limbs=last.limbs := by
    apply Subtype.ext
    apply List.ext_getElem
    · rw [first.limbs.property,last.limbs.property]
    · intro index in_first in_last
      have inside : index<64 := by simpa only [first.limbs.property,show (64#usize : Usize).val=64 from rfl] using in_first
      have digit := digits index inside
      simp only [getElem!_pos first.limbs.val index in_first,
        getElem!_pos last.limbs.val index in_last] at digit
      scalar_tac
  cases first
  cases last
  cases arrays
  rfl

theorem exists_natural (n : ℕ) (small : n<Navier.FreeSurface.ResidualArithmetic.capacity) :
    ∃ out : Natural,natValue out=n := by
  induction n with
  | zero => exact ⟨NavierArithmeticSource.reference.Register.ZERO 64#usize,
      Navier.FreeSurface.ResidualArithmetic.zero_value⟩
  | succ n ih =>
    obtain ⟨previous,previous_value⟩ := ih (by omega)
    obtain ⟨one,_,one_value⟩ := spec_imp_exists
      (Navier.FreeSurface.ResidualArithmetic.natural_spec 1#u64)
    have one_eq : natValue one=1 := one_value
    obtain ⟨reply,_,meaning⟩ := spec_imp_exists
      (Navier.FreeSurface.ResidualArithmetic.add_spec previous one)
    cases reply with
    | Ok out =>
      refine ⟨out,?_⟩
      change natValue out=natValue previous+natValue one at meaning
      simpa only [previous_value,one_eq] using meaning
    | Err error =>
      change Navier.FreeSurface.ResidualArithmetic.capacity≤natValue previous+natValue one at meaning
      rw [previous_value,one_eq] at meaning
      omega

def encodeNat (n : ℕ) : Natural :=
  if small : n<Navier.FreeSurface.ResidualArithmetic.capacity then
    Classical.choose (exists_natural n small)
  else NavierArithmeticSource.reference.Register.ZERO 64#usize

theorem encodeNat_value (n : ℕ) (small : n<Navier.FreeSurface.ResidualArithmetic.capacity) :
    natValue (encodeNat n)=n := by
  simp only [encodeNat,dif_pos small]
  exact Classical.choose_spec (exists_natural n small)

theorem eq_encodeNat (out : Natural) : out=encodeNat (natValue out) :=
  natValue_injective out _ (encodeNat_value _
    (Navier.FreeSurface.ResidualArithmetic.natValue_bound out)).symm

def encodeSigned (n : ℤ) : Signed := ⟨decide (n<0),encodeNat n.natAbs⟩

theorem encodeSigned_value (n : ℤ) (small : n.natAbs<Navier.FreeSurface.ResidualArithmetic.capacity) :
    signedValue (encodeSigned n)=n := by
  cases n with
  | ofNat n =>
    have denotation := encodeNat_value n (show n<Navier.FreeSurface.ResidualArithmetic.capacity from small)
    change (if decide ((n:ℤ)<0) then -(natValue (encodeNat n):ℤ) else (natValue (encodeNat n):ℤ))=(n:ℤ)
    simp [denotation]
  | negSucc n =>
    have denotation := encodeNat_value (n+1) (show n+1<Navier.FreeSurface.ResidualArithmetic.capacity from small)
    change (if decide (Int.negSucc n<0) then -(natValue (encodeNat (n+1)):ℤ) else (natValue (encodeNat (n+1)):ℤ))=Int.negSucc n
    simp [denotation]
    omega

theorem encodeSigned_canonical (n : ℤ) (small : n.natAbs<Navier.FreeSurface.ResidualArithmetic.capacity) :
    Canonical (encodeSigned n) := by
  change natValue (encodeNat n.natAbs)=0 → decide (n<0)=false
  rw [encodeNat_value n.natAbs small]
  intro zero
  have equal_zero : n=0 := Int.natAbs_eq_zero.mp zero
  simp [equal_zero]

theorem signedValue_injective (first last : Signed) (first_canonical : Canonical first)
    (last_canonical : Canonical last) (same : signedValue first=signedValue last) : first=last := by
  have magnitudes : first.magnitude=last.magnitude := by
    apply natValue_injective
    simpa only [Navier.FreeSurface.ResidualArithmetic.signedValue_abs] using congrArg Int.natAbs same
  have signs : first.negative=last.negative := by
    cases hf : first.negative <;> cases hl : last.negative <;>
      simp_all [Canonical,signedValue,Navier.FreeSurface.ResidualArithmetic.Canonical,
        Navier.FreeSurface.ResidualArithmetic.signedValue]
  cases first
  cases last
  cases magnitudes
  cases signs
  rfl

theorem eq_encodeSigned (out : Signed) (canonical : Canonical out) : out=encodeSigned (signedValue out) := by
  have small : (signedValue out).natAbs<Navier.FreeSurface.ResidualArithmetic.capacity := by
    rw [Navier.FreeSurface.ResidualArithmetic.signedValue_abs]
    exact Navier.FreeSurface.ResidualArithmetic.natValue_bound _
  exact signedValue_injective out _ canonical (encodeSigned_canonical _ small)
    (encodeSigned_value _ small).symm

theorem natural_encoded (word : Std.U64) :
    free_surface.complete_work.natural word=ok (encodeNat word.val) := by
  obtain ⟨out,called,meaning⟩ := spec_imp_exists (Kernel.natural_spec word)
  have encoded : out=encodeNat word.val := by rw [←meaning]; exact eq_encodeNat out
  simpa only [encoded] using called

def naturalResult (n : ℕ) (stage : free_surface.complete_work.Stage) :
    core.result.Result Natural free_surface.complete_work.Refusal :=
  if n<Navier.FreeSurface.ResidualArithmetic.capacity then .Ok (encodeNat n)
  else .Err (.ArithmeticCapacity stage)

def signedResult (n : ℤ) (stage : free_surface.complete_work.Stage) :
    core.result.Result Signed free_surface.complete_work.Refusal :=
  if n.natAbs<Navier.FreeSurface.ResidualArithmetic.capacity then .Ok (encodeSigned n)
  else .Err (.ArithmeticCapacity stage)

theorem product_encoded (a b : ℕ)
    (ha : a<Navier.FreeSurface.ResidualArithmetic.capacity)
    (hb : b<Navier.FreeSurface.ResidualArithmetic.capacity)
    (stage : free_surface.complete_work.Stage) :
    free_surface.complete_work.product (encodeNat a) (encodeNat b) stage=
      ok (naturalResult (a*b) stage) := by
  obtain ⟨reply,called,meaning⟩ := spec_imp_exists
    (Navier.FreeSurface.ResidualArithmetic.multiply_spec (encodeNat a) (encodeNat b))
  unfold free_surface.complete_work.product
  rw [Arithmetic.multiply_eq,called,bind_tc_ok]
  cases reply with
  | Ok out =>
    change natValue out=natValue (encodeNat a)*natValue (encodeNat b) at meaning
    rw [encodeNat_value a ha,encodeNat_value b hb] at meaning
    have small : a*b<Navier.FreeSurface.ResidualArithmetic.capacity := by
      rw [←meaning]
      exact Navier.FreeSurface.ResidualArithmetic.natValue_bound out
    have encoded : out=encodeNat (a*b) := by rw [←meaning]; exact eq_encodeNat out
    simp only [free_surface.complete_work.checked,naturalResult,if_pos small,encoded]
  | Err error =>
    change Navier.FreeSurface.ResidualArithmetic.capacity≤natValue (encodeNat a)*natValue (encodeNat b) at meaning
    rw [encodeNat_value a ha,encodeNat_value b hb] at meaning
    simp only [free_surface.complete_work.checked,naturalResult,if_neg (by omega : ¬a*b<Navier.FreeSurface.ResidualArithmetic.capacity)]

theorem times_encoded (a : ℕ) (word : Std.U64)
    (ha : a<Navier.FreeSurface.ResidualArithmetic.capacity)
    (stage : free_surface.complete_work.Stage) :
    free_surface.complete_work.times (encodeNat a) word stage=
      ok (naturalResult (a*word.val) stage) := by
  obtain ⟨reply,called,meaning⟩ := spec_imp_exists
    (Navier.FreeSurface.ResidualArithmetic.mul_word_spec (encodeNat a) word)
  unfold free_surface.complete_work.times
  rw [Arithmetic.mul_word_eq,called,bind_tc_ok]
  cases reply with
  | Ok out =>
    change natValue out=natValue (encodeNat a)*word.val at meaning
    rw [encodeNat_value a ha] at meaning
    have small : a*word.val<Navier.FreeSurface.ResidualArithmetic.capacity := by
      rw [←meaning]
      exact Navier.FreeSurface.ResidualArithmetic.natValue_bound out
    have encoded : out=encodeNat (a*word.val) := by rw [←meaning]; exact eq_encodeNat out
    simp only [free_surface.complete_work.checked,naturalResult,if_pos small,encoded]
  | Err error =>
    change Navier.FreeSurface.ResidualArithmetic.capacity≤natValue (encodeNat a)*word.val at meaning
    rw [encodeNat_value a ha] at meaning
    simp only [free_surface.complete_work.checked,naturalResult,if_neg (by omega : ¬a*word.val<Navier.FreeSurface.ResidualArithmetic.capacity)]

theorem add_encoded (a b : ℤ)
    (ha : a.natAbs<Navier.FreeSurface.ResidualArithmetic.capacity)
    (hb : b.natAbs<Navier.FreeSurface.ResidualArithmetic.capacity)
    (stage : free_surface.complete_work.Stage) :
    free_surface.complete_work.add (encodeSigned a) (encodeSigned b) stage=
      ok (signedResult (a+b) stage) := by
  obtain ⟨reply,called,meaning⟩ := spec_imp_exists
    (Navier.FreeSurface.ResidualArithmetic.signed_add_spec (encodeSigned a) (encodeSigned b))
  unfold free_surface.complete_work.add
  rw [Arithmetic.signed_add_eq,called,bind_tc_ok]
  cases reply with
  | Ok out =>
    change Canonical out ∧ signedValue out=signedValue (encodeSigned a)+signedValue (encodeSigned b) at meaning
    rw [encodeSigned_value a ha,encodeSigned_value b hb] at meaning
    have small : (a+b).natAbs<Navier.FreeSurface.ResidualArithmetic.capacity := by
      rw [←meaning.2,Navier.FreeSurface.ResidualArithmetic.signedValue_abs]
      exact Navier.FreeSurface.ResidualArithmetic.natValue_bound out.magnitude
    have encoded : out=encodeSigned (a+b) := by rw [←meaning.2]; exact eq_encodeSigned out meaning.1
    simp only [free_surface.complete_work.checked,signedResult,if_pos small,encoded]
  | Err error =>
    change Navier.FreeSurface.ResidualArithmetic.capacity≤
      (signedValue (encodeSigned a)+signedValue (encodeSigned b)).natAbs at meaning
    rw [encodeSigned_value a ha,encodeSigned_value b hb] at meaning
    simp only [free_surface.complete_work.checked,signedResult,
      if_neg (by omega : ¬(a+b).natAbs<Navier.FreeSurface.ResidualArithmetic.capacity)]

theorem multiply_encoded (a b : ℤ)
    (ha : a.natAbs<Navier.FreeSurface.ResidualArithmetic.capacity)
    (hb : b.natAbs<Navier.FreeSurface.ResidualArithmetic.capacity)
    (stage : free_surface.complete_work.Stage) :
    free_surface.complete_work.multiply (encodeSigned a) (encodeSigned b) stage=
      ok (signedResult (a*b) stage) := by
  obtain ⟨reply,called,meaning⟩ := spec_imp_exists
    (Navier.FreeSurface.ResidualArithmetic.signed_multiply_spec (encodeSigned a) (encodeSigned b))
  unfold free_surface.complete_work.multiply
  rw [Arithmetic.signed_multiply_eq,called,bind_tc_ok]
  cases reply with
  | Ok out =>
    change Canonical out ∧ signedValue out=signedValue (encodeSigned a)*signedValue (encodeSigned b) at meaning
    rw [encodeSigned_value a ha,encodeSigned_value b hb] at meaning
    have small : (a*b).natAbs<Navier.FreeSurface.ResidualArithmetic.capacity := by
      rw [←meaning.2,Navier.FreeSurface.ResidualArithmetic.signedValue_abs]
      exact Navier.FreeSurface.ResidualArithmetic.natValue_bound out.magnitude
    have encoded : out=encodeSigned (a*b) := by rw [←meaning.2]; exact eq_encodeSigned out meaning.1
    simp only [free_surface.complete_work.checked,signedResult,if_pos small,encoded]
  | Err error =>
    change Navier.FreeSurface.ResidualArithmetic.capacity≤
      (signedValue (encodeSigned a)*signedValue (encodeSigned b)).natAbs at meaning
    rw [encodeSigned_value a ha,encodeSigned_value b hb] at meaning
    simp only [free_surface.complete_work.checked,signedResult,
      if_neg (by omega : ¬(a*b).natAbs<Navier.FreeSurface.ResidualArithmetic.capacity)]

end
end Navier.CompleteWork.Representation

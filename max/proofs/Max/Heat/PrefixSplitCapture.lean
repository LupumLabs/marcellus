import Max.Generated.PrefixSplitSource
import Max.Heat.PrefixHistorySplit

/-! # Refinement of the oriented prefix check on a mapped pair -/

namespace Max.PrefixSplitCapture

open Aeneas Aeneas.Std Result WP MaxPrefixSplitSource.prefix_split PrefixHistory

set_option autoImplicit false

private theorem unroll (p x : Slice Bool) (i : Usize) :
    accepts_loop p x i = (do
      let v ← accepts_loop.body p x i
      match v with
      | .done r => ok r
      | .cont j => accepts_loop p x j) := by
  rw [accepts_loop, loop.eq_1]
  cases accepts_loop.body p x i with
  | ok flow => cases flow <;> rfl
  | _ => rfl

private theorem scan (p x : Slice Bool) (i : Usize) (len : p.length ≤ x.length) :
    accepts_loop p x i = ok (decide (p.val.drop i.val <+: x.val.drop i.val)) := by
  rw [unroll]
  by_cases more : i.val < p.length
  · have room := more.trans_le len
    obtain ⟨a, readA, av⟩ := spec_imp_exists (Slice.index_usize_spec p i more)
    obtain ⟨b, readB, bv⟩ := spec_imp_exists (Slice.index_usize_spec x i room)
    rw [List.drop_eq_getElem_cons more, List.drop_eq_getElem_cons room, ← av, ← bv]
    simp only [accepts_loop.body, UScalar.lt_equiv, Slice.len_val, more, if_true,
      readA, readB, bind_tc_ok, List.cons_prefix_cons, bne_iff_ne]
    by_cases eq : a = b
    · have bound : i.val + (1#usize).val ≤ Usize.max := more.trans_le p.property
      obtain ⟨j, add, jv⟩ := spec_imp_exists (Usize.add_spec bound)
      simp only [eq, ne_eq, not_true_eq_false, if_false, add, bind_tc_ok, true_and]
      rw [scan p x j len, jv]
      rfl
    simp [eq]
  have endp : p.val.drop i.val = [] := List.drop_eq_nil_of_le (le_of_not_gt more)
  simp [accepts_loop.body, UScalar.lt_equiv, more, endp]
termination_by p.length - i.val
decreasing_by
  change j.val = i.val + 1 at jv
  omega

private theorem accepts_eq (p x : Slice Bool) (len : p.length ≤ x.length) :
    accepts p x = ok (decide (p.val <+: x.val)) := by
  simpa [accepts, show (0#usize).val = 0 from rfl] using scan p x 0#usize len

def flip : ReplyOrder → Bool
  | .Direct => false
  | .Reversed => true

theorem translate (order : ReplyOrder) (r : Bool) :
    order.translate r = ok (r ^^ flip order) := by
  cases order <;> cases r <;> rfl

def splitOf (s : PrefixSplit) : Split := ⟨s.physical.val, flip s.order⟩

/-- All inputs return normally. Acceptance decides exactly the row
obligation used in the fixed-map checker, including both length bounds. -/
theorem verify_pair (s : PrefixSplit) (x y : WeightedWord) :
    ∃ r, s.verify_pair x y = ok r ∧ (r = core.result.Result.Ok () ↔
      (splitOf s).valid s.reference.val x.bits.val y.bits.val x.weight.val y.weight.val) := by
  simp only [PrefixSplit.verify_pair, gt_iff_lt, UScalar.lt_equiv, Slice.len_val,
    UScalar.eq_equiv, show (0#u32).val = 0 from rfl, Split.valid, splitOf, Split.matches]
  split
  · next bad => exact ⟨_, rfl, by simp [not_le_of_gt (show x.bits.val.length < _ from bad)]⟩
  next hp =>
    split
    · next bad => exact ⟨_, rfl, by simp [not_le_of_gt (show y.bits.val.length < _ from bad)]⟩
    next hq =>
      split
      · next dead => exact ⟨_, rfl, by simp [dead]⟩
      next live =>
        split
        · next bad => exact ⟨_, rfl, by simp [not_le_of_gt bad]⟩
        next le =>
          simp only [accepts_eq _ _ (le_of_not_gt hp), accepts_eq _ _ (le_of_not_gt hq),
            bind_tc_ok, translate, bne_iff_ne]
          split
          · next bad => exact ⟨_, rfl, by simp; exact fun _ _ _ _ => bad⟩
          next same =>
            exact ⟨_, rfl, iff_of_true rfl ⟨le_of_not_gt hp, le_of_not_gt hq,
              Nat.pos_of_ne_zero live, le_of_not_gt le, not_not.mp same⟩⟩

end Max.PrefixSplitCapture

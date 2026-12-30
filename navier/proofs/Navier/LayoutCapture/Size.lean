import Navier.LayoutCapture.Funs

/-! Admission is an exact comparison against the allocation budget.
Overflow in either checked operation implies rejection at every budget. -/

namespace Navier.LayoutCapture

open Aeneas Aeneas.Std Result WP ControlFlow NavierLayoutCapture geometry

set_option autoImplicit false

def volume (xs : List Usize) := (xs.map fun n => n.val + 2).prod

theorem volume_pos (xs : List Usize) : 0 < volume xs := by
  apply List.prod_pos
  intro a mem
  obtain ⟨_, _, rfl⟩ := List.mem_map.mp mem
  omega

theorem room (x : Usize) : x.val ≤ Usize.max := by scalar_tac

theorem fits_spec (cells : Slice Usize) (limit : Usize) :
    fits cells limit ⦃ b => b = true ↔ volume cells.val ≤ limit.val ⦄ := by
  simp only [fits, SharedSlice.Insts.CoreIterTraitsCollectIntoIteratorSharedIter.into_iter,
    bind_tc_ok, fits_loop]
  apply loop.spec_decr_nat
    (measure := fun s : core.slice.iter.Iter Usize × Usize => cells.val.length - s.1.i)
    (inv := fun s => s.1.slice = cells ∧ 0 < s.2.val ∧
      volume cells.val = s.2.val * volume (cells.val.drop s.1.i))
  · rintro ⟨⟨slice, i⟩, acc⟩ ⟨same, positive, eq⟩
    dsimp only at same positive eq ⊢
    simp only [same]
    by_cases active : i < cells.val.length
    · have live : i < cells.len.val := active
      have step : volume cells.val =
          acc.val * (cells.val[i].val + 2) * volume (cells.val.drop (i+1)) := by
        rw [eq, List.drop_eq_getElem_cons active, volume, List.map_cons, List.prod_cons, mul_assoc]
        rfl
      have lower : acc.val * (cells.val[i].val + 2) ≤ volume cells.val :=
        step.symm ▸ Nat.le_mul_of_pos_right _ (volume_pos _)
      simp! only [fits_loop.body, core.slice.iter.IteratorSliceIter.next, dif_pos live,
        bind_tc_ok, lift]
      have add := Usize.checked_add_bv_spec cells.val[i] 2#usize
      cases ha : Usize.checked_add cells.val[i] 2#usize with
      | none =>
        rw [ha] at add
        have tooLarge : limit.val < volume cells.val :=
          (room limit).trans_lt (add.trans_le ((Nat.le_mul_of_pos_left _ positive).trans lower))
        simp [spec_ok, tooLarge.not_ge]
      | some width =>
        rw [ha] at add
        have hw : width.val = cells.val[i].val + 2 := add.2.1
        have mul := Usize.checked_mul_bv_spec acc width
        cases hm : Usize.checked_mul acc width with
        | none =>
          rw [hm] at mul
          have tooLarge : limit.val < volume cells.val :=
            (room limit).trans_lt (mul.trans_le (by rwa [hw]))
          simp [hm, spec_ok, tooLarge.not_ge]
        | some product =>
          rw [hm] at mul
          have hp : product.val = acc.val * width.val := mul.2.1
          simp only [hm, spec_ok, hp, hw]
          exact ⟨⟨trivial, Nat.mul_pos positive (by omega), step⟩, by omega⟩
    · have done : ¬i < cells.len.val := active
      have all : volume cells.val = acc.val := by
        simpa only [List.drop_eq_nil_of_le (not_lt.mp active), volume, List.map_nil,
          List.prod_nil, mul_one] using eq
      simp! only [fits_loop.body, core.slice.iter.IteratorSliceIter.next, dif_neg done,
        bind_tc_ok, spec_ok, all]
      simp
  · exact ⟨rfl, by change 0 < 1; decide, by simp⟩

/-- Rust passes the entry limit obtained from the signed byte limit. -/
theorem allocation (cells : Slice Usize) (limit : Usize) (bytes : ℕ)
    (budget : limit.val = bytes / 8) :
    fits cells limit ⦃ b => b = true ↔ volume cells.val * 8 ≤ bytes ⦄ := by
  obtain ⟨b, call, exactEq⟩ := spec_imp_exists (fits_spec cells limit)
  rw [call, spec_ok, exactEq, budget, Nat.le_div_iff_mul_le (by decide : 0 < 8)]

end Navier.LayoutCapture

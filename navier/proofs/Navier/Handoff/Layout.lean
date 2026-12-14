import Navier.Handoff.Capacity

/-! Shape and owner admission precede every indexed capacity read. -/

open Aeneas Aeneas.Std Result WP NavierArithmeticSource
open reference.handoff

namespace Navier.SourceProofs.Handoff

structure Layout (words : Words) : Prop where
  fine_positive : 0 < words.capacities.val.length
  fine_bounded : words.capacities.val.length ≤ 4096
  coarse_positive : 0 < words.amounts.val.length
  coarse_bounded : words.amounts.val.length ≤ 64
  reduced : words.amounts.val.length ≤ words.capacities.val.length
  shape : words.owners.val.length = words.capacities.val.length
  owners : ∀ cell, cell < words.capacities.val.length →
    words.owners.val[cell]!.val < words.amounts.val.length

theorem layout_loop_spec (owners : Slice Std.Usize) (fine coarse : Std.Usize)
    (shape : owners.val.length = fine.val) :
    check_layout_loop owners fine coarse 0#usize ⦃ returned =>
      match returned with
      | .Ok _ => ∀ cell, cell < fine.val → owners.val[cell]!.val < coarse.val
      | .Err _ => ¬∀ cell, cell < fine.val → owners.val[cell]!.val < coarse.val ⦄ := by
  unfold check_layout_loop
  apply loop.spec_decr_nat
    (measure := fun cell : Std.Usize => fine.val - cell.val)
    (inv := fun cell : Std.Usize => cell.val ≤ fine.val ∧
      ∀ i, i < cell.val → owners.val[i]!.val < coarse.val)
    (post := fun returned => match returned with
      | .Ok _ => ∀ cell, cell < fine.val → owners.val[cell]!.val < coarse.val
      | .Err _ => ¬∀ cell, cell < fine.val → owners.val[cell]!.val < coarse.val)
    (body := fun cell => check_layout_loop.body owners fine coarse cell)
    (x := 0#usize)
  · intro cell invariant
    obtain ⟨count, prior⟩ := invariant
    by_cases inside : cell < fine
    · obtain ⟨owner, read_owner, owner_at⟩ := spec_imp_exists
        (Slice.index_usize_spec owners cell (by scalar_tac))
      have digit : owners.val[cell.val]! = owner := by
        simpa [getElem!_pos owners.val cell.val (by scalar_tac)] using owner_at.symm
      by_cases outside : owner ≥ coarse
      · simp only [check_layout_loop.body, if_pos inside, read_owner, bind_tc_ok,
          if_pos outside, spec_ok]
        intro valid
        have admitted := valid cell.val (by scalar_tac)
        rw [digit] at admitted
        scalar_tac
      · obtain ⟨next, advanced, next_value⟩ := spec_imp_exists
          (Std.Usize.add_spec (x := cell) (y := 1#usize) (by scalar_tac))
        have next_count : next.val = cell.val + 1 := by scalar_tac
        simp only [check_layout_loop.body, if_pos inside, read_owner, bind_tc_ok,
          if_neg outside, advanced, spec_ok]
        refine ⟨⟨by scalar_tac, ?_⟩, by scalar_tac⟩
        intro i visited
        by_cases before : i < cell.val
        · exact prior i before
        · have last : i = cell.val := by omega
          rw [last, digit]
          scalar_tac
    · simp only [check_layout_loop.body, if_neg inside, spec_ok]
      have last : cell.val = fine.val := by scalar_tac
      simpa only [last] using prior
  · simp

theorem layout_spec (words : Words) :
    check_layout words ⦃ returned =>
      match returned with
      | .Ok _ => Layout words
      | .Err _ => ¬Layout words ⦄ := by
  unfold check_layout
  dsimp only
  split_ifs with fine_zero fine_large coarse_zero coarse_large expanded different
  · simp only [spec_ok]
    intro valid
    have := valid.fine_positive
    scalar_tac
  · simp only [spec_ok]
    intro valid
    have := valid.fine_bounded
    simp only [MAX_FINE] at fine_large
    scalar_tac
  · simp only [spec_ok]
    intro valid
    have := valid.coarse_positive
    scalar_tac
  · simp only [spec_ok]
    intro valid
    have := valid.coarse_bounded
    simp only [MAX_COARSE] at coarse_large
    scalar_tac
  · simp only [spec_ok]
    intro valid
    have := valid.reduced
    scalar_tac
  · simp only [spec_ok]
    intro valid
    have shape := valid.shape
    simp only [bne_iff_ne] at different
    apply different
    scalar_tac
  · simp only [MAX_FINE] at fine_large
    simp only [MAX_COARSE] at coarse_large
    simp only [bne_iff_ne, ne_eq, not_not] at different
    have shape : words.owners.val.length = words.capacities.val.length := congrArg UScalar.val different
    have bound : (Slice.len words.capacities).val ≤ 4096 := by scalar_tac
    obtain ⟨result, called, checked⟩ := spec_imp_exists
      (layout_loop_spec words.owners (Slice.len words.capacities) (Slice.len words.amounts) shape)
    rw [called]
    simp only [spec_ok]
    cases result with
    | Ok value =>
      exact ⟨by scalar_tac, bound, by scalar_tac, by scalar_tac, by scalar_tac, shape, checked⟩
    | Err error =>
      intro valid
      exact checked valid.owners

end Navier.SourceProofs.Handoff

/-- info: 'Navier.SourceProofs.Handoff.layout_loop_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.SourceProofs.Handoff.layout_loop_spec

/-- info: 'Navier.SourceProofs.Handoff.layout_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.SourceProofs.Handoff.layout_spec

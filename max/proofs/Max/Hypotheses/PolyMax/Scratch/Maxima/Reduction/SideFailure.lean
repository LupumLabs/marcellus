import Max.Hypotheses.PolyMax.Offplane.Split.Eleven
import Max.Hypotheses.PolyMax.Scratch.Maxima.Reduction.Clean
import Max.Hypotheses.PolyMax.Scratch.Maxima.Reduction.Refutation

/-! # Both premises of the side-count reduction fail

The eleven-site example has nine positive labels. Exactly one lies above
the marked line but the same side has at least three genuine maxima.
All seven axial positive labels can be moved below while retaining the
three maxima and keeping the negative marks fixed. Thus deleting the
axis case does not repair the proposed per-side inequality.

P7 remains a conditional implication. Neither example here establishes
that the combined number of maxima exceeds the total positive count.
-/

namespace Max.Hypotheses.PolyMax.Scratch.Maxima.Reduction.SideFailure

open Challenge Statement Offplane.Split Filter Topology
open scoped RealInnerProductSpace

set_option autoImplicit false
noncomputable section

section General

variable {n : ℕ} {p : Fin n → Space} {q : Fin n → ℝ} {k l j : Fin n} {v e : Space}

theorem frame (h : Triple.Witness p q k l j v e) : Frame p k l v 0 e :=
  ⟨h.unit,h.level,h.inj.ne h.distinct,h.tangent,h.wall,h.nonzero⟩

theorem signs (h : Triple.Witness p q k l j v e) : TwoNegative q k l :=
  ⟨h.distinct,h.left,h.right,h.pos⟩

theorem count (h : Triple.Witness p q k l j v e) :
    sources p q (p k) e = {j} ∧ 3 ≤ (above (maxima p q v 0) (p k) e).encard := by
  refine ⟨h.only,h.count.trans (Set.encard_mono ?_)⟩
  intro x hx
  exact ⟨Refutation.counted hx.2,hx.1⟩

/-- The contradiction uses the exact sets in the statement of S2. -/
theorem fails (h : Triple.Witness p q k l j v e) : ¬S2 := by
  intro claim
  have le := (count h).2.trans (claim h.inj (signs h) (frame h))
  rw [(count h).1,Set.encard_singleton] at le
  norm_num at le

theorem not_s2 : ¬S2 := fails Eleven.witness

theorem not_strict_side : ¬Clean.Side := mt Clean.s2_iff.mpr not_s2

theorem both : ¬S1 ∧ ¬S2 := ⟨Refutation.not_s1,not_s2⟩

/-- Move every axial source in the negative transverse direction. -/
theorem remove_axis (h : Triple.Witness p q k l j v e) :
    ∀ᶠ t in 𝓝[>] (0 : ℝ), let r := Move.step p q (p k) e ∅ t
      Function.Injective r ∧ Frame r k l v 0 e ∧ r k = p k ∧ r l = p l ∧
        axial r q (r k) e = ∅ ∧ sources r q (r k) e = {j} ∧
        3 ≤ (above (maxima r q v 0) (r k) e).encard := by
  filter_upwards [Move.eventually_result h.inj (signs h) (frame h) ∅] with t g
  exact ⟨g.inj,g.frame,g.left,g.right,g.clean,by simp [g.up,(count h).1],
    (count h).2.trans g.more⟩

end General

open Chart Eleven Triple in
/-- The same failure with one strictly upper and eight strictly lower positives. -/
theorem strict_example :
    ∃ p' : Fin 11 → Space, Function.Injective p' ∧ TwoNegative q 0 1 ∧
      Frame p' 0 1 normal 0 e ∧ axial p' q (p' 0) e = ∅ ∧
      sources p' q (p' 0) e = {4} ∧ (sources p' q (p' 0) (-e)).encard = 8 ∧
      3 ≤ (above (maxima p' q normal 0) (p' 0) e).encard := by
  obtain ⟨t,inj,f,_,_,clean,eq,big⟩ := (remove_axis witness).exists
  refine ⟨_,inj,signs witness,f,clean,eq,?_,big⟩
  have total : (positive Eleven.q).encard = 9 := Count.positive_count_eq (m := 9) (signs witness)
  let r := Move.step p q (p 0) e ∅ t
  have size := (Count.source_count r q (r 0) e).symm.trans total
  rw [eq,clean,Set.encard_singleton,Set.encard_empty,add_zero] at size
  rw [← (Set.toFinite _).cast_ncard_eq] at size ⊢
  have h : 1 + (sources r q (r 0) (-e)).ncard = 9 := by exact_mod_cast size
  exact_mod_cast (by omega : (sources r q (r 0) (-e)).ncard = 8)

end
end Max.Hypotheses.PolyMax.Scratch.Maxima.Reduction.SideFailure

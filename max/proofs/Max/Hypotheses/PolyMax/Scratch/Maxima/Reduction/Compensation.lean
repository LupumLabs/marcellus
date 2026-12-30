import Max.Hypotheses.PolyMax.Scratch.Maxima.Reduction.Assembly

/-! # A replacement for the excluded-pair step in P7

If a side reaches one more maximum than its own positive count, it has
spent the extra unit in S2. The opposite side then needs to leave one
positive label unused, counting the axial labels in that budget. Requiring
this only for configurations with maxima on both sides is sufficient.

The compensation condition is necessary for M even without S2. Under S2
it is equivalent to M. No hypothesis forbids a pair of opposite maxima.
-/

namespace Max.Hypotheses.PolyMax.Scratch.Maxima.Reduction.Compensation

open Statement Geometry Count Assembly
open scoped RealInnerProductSpace

set_option autoImplicit false
noncomputable section

variable {n : ℕ} {p : Fin n → Space} {q : Fin n → ℝ} {v e : Space} {b : ℝ} {k l : Fin n}

/-- If one side has excess at least one, the remaining positive labels
must outnumber the opposite maxima. Tested only on split configurations. -/
def Pays (p : Fin n → Space) (q : Fin n → ℝ) (o v : Space) (b : ℝ) (e : Space) : Prop :=
  ¬NoOpposite (maxima p q v b) o e →
  (sources p q o e).encard + 1 ≤ (above (maxima p q v b) o e).encard →
    (above (maxima p q v b) o (-e)).encard + 1 ≤
      (sources p q o (-e)).encard + (axial p q o e).encard

/-- Open compensation problem. The two orientations are both tested. -/
def Balance : Prop :=
  ∀ {n : ℕ} {p : Fin n → Space} {q : Fin n → ℝ} {k l : Fin n}
    {v e : Space} {b : ℝ}, Function.Injective p → TwoNegative q k l →
      Frame p k l v b e → Pays p q (p k) v b e

theorem necessary_at (f : Frame p k l v b e) (hq : TwoNegative q k l)
    (le : (maxima p q v b).encard ≤ (positive q).encard) :
    Pays p q (p k) v b e := by
  intro _ sat
  rw [maxima_count f hq.pos, source_count p q (p k) e] at le
  refine (ENat.addLECancellable_of_ne_top (Set.toFinite (sources p q (p k) e)).encard_lt_top.ne) ?_
  rw [← add_assoc, add_right_comm, ← add_assoc]
  exact (add_le_add_left sat _).trans le

theorem necessary (h : M) : Balance := by
  intro n p q k l v e b inj hq f
  exact necessary_at f hq (h inj hq f.unit f.level)

private theorem saturated (f : Frame p k l v b e) (hq : TwoNegative q k l)
    (split : ¬NoOpposite (maxima p q v b) (p k) e)
    (bound : (above (maxima p q v b) (p k) e).encard ≤ (sources p q (p k) e).encard + 1)
    (pay : Pays p q (p k) v b e)
    (sat : (sources p q (p k) e).encard < (above (maxima p q v b) (p k) e).encard) :
    (maxima p q v b).encard ≤ (positive q).encard := by
  have one := pay split (Order.add_one_le_of_lt sat)
  rw [maxima_count f hq.pos, source_count p q (p k) e]
  refine (add_le_add_left bound _).trans ?_
  rw [add_right_comm, add_assoc, add_assoc]
  exact add_le_add_right one _

theorem assemble (h₂ : S2) (pay : Balance) : M := by
  intro n p q k l v b inj hq hv level
  obtain ⟨e,f⟩ := exists_frame hv level (inj.ne hq.ne)
  have up := h₂ inj hq f
  have dn := h₂ inj hq (reverse f)
  by_cases base : NoOpposite (maxima p q v b) (p k) e
  · exact le_self_add.trans (p7_at f hq.pos base up dn)
  by_cases le : (above (maxima p q v b) (p k) e).encard ≤ (sources p q (p k) e).encard
  · by_cases lt :
        (above (maxima p q v b) (p k) (-e)).encard ≤ (sources p q (p k) (-e)).encard
    · rw [maxima_count f hq.pos]
      exact (add_le_add le lt).trans (source_le ..)
    have rev : ¬NoOpposite (maxima p q v b) (p k) (-e) := by
      rw [noOpposite_iff,neg_neg,or_comm,← noOpposite_iff]
      exact base
    exact saturated (reverse f) hq rev dn (pay inj hq (reverse f)) (lt_of_not_ge lt)
  exact saturated f hq base up (pay inj hq f) (lt_of_not_ge le)

/-- Conditional assembly with the exact residual obligation after S2. -/
theorem iff_balance (h₂ : S2) : M ↔ Balance := ⟨necessary,assemble h₂⟩

end
end Max.Hypotheses.PolyMax.Scratch.Maxima.Reduction.Compensation

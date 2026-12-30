import Max.Hypotheses.PolyMax.Scratch.Maxima.Reduction.Move
import Max.Hypotheses.PolyMax.Scratch.Maxima.Reduction.Deficit

/-! # Only strict-side configurations are needed

Perturb every positive axial site to the other side from the one being
tested. This retains its exact positive labels and cannot reduce its
maximum count. Consequently both open problems admit a restriction to
configurations without axial positive sites.

Under S2 only two counts remain to exclude. After choosing the orientation,
one side reaches its full allowance a+1, while the other side reaches b or
b+1. Both a and b are positive. With either count, failure of M is immediate.
-/

namespace Max.Hypotheses.PolyMax.Scratch.Maxima.Reduction.Clean

open Statement Geometry Count Assembly
open scoped RealInnerProductSpace

set_option autoImplicit false
noncomputable section

variable {n : ℕ} {p : Fin n → Space} {q : Fin n → ℝ} {v e : Space} {b : ℝ} {k l : Fin n}

/-- Side estimate restricted to systems with no axial positives. -/
def Side : Prop :=
  ∀ {n : ℕ} {p : Fin n → Space} {q : Fin n → ℝ} {k l : Fin n} {v e : Space} {b : ℝ},
    Function.Injective p → TwoNegative q k l → Frame p k l v b e → axial p q (p k) e = ∅ →
      (above (maxima p q v b) (p k) e).encard ≤ (sources p q (p k) e).encard + 1

/-- Total estimate restricted to systems with no axial positives. -/
def Total : Prop :=
  ∀ {n : ℕ} {p : Fin n → Space} {q : Fin n → ℝ} {k l : Fin n} {v e : Space} {b : ℝ},
    Function.Injective p → TwoNegative q k l → Frame p k l v b e → axial p q (p k) e = ∅ →
      (maxima p q v b).encard ≤ (positive q).encard

theorem replace (inj : Function.Injective p) (hq : TwoNegative q k l) (f : Frame p k l v b e) :
    ∃ r, Move.Result p r q k l v e b ∅ ∧ sources r q (r k) e = sources p q (p k) e := by
  obtain ⟨t,h⟩ := (Move.eventually_result inj hq f ∅).exists
  exact ⟨_, h, by simp [h.up]⟩

theorem s2_iff : S2 ↔ Side := by
  refine ⟨fun h _ _ _ _ _ _ _ _ inj hq f _ => h inj hq f, ?_⟩
  intro h n p q k l v b e inj hq f
  obtain ⟨r,m,eq⟩ := replace inj hq f
  exact m.more.trans (by rw [← eq]; exact h m.inj hq m.frame m.clean)

theorem m_iff : M ↔ Total := by
  refine ⟨fun h _ _ _ _ _ _ _ _ inj hq f _ => h inj hq f.unit f.level, ?_⟩
  intro h n p q k l v b inj hq hv level
  obtain ⟨e,f⟩ := exists_frame hv level (inj.ne hq.ne)
  obtain ⟨r,m,_⟩ := replace inj hq f
  exact m.total.trans (h m.inj hq m.frame m.clean)

/-- The two threshold counts. In particular, b maxima on the opposite
side suffice for a contradiction, even when its upper bound is b+1. -/
def Threshold (p : Fin n → Space) (q : Fin n → ℝ) (o v : Space) (b : ℝ) (e : Space) : Prop :=
  (sources p q o e).Nonempty ∧ (sources p q o (-e)).Nonempty ∧
    (sources p q o e).encard + 1 ≤ (above (maxima p q v b) o e).encard ∧
    (sources p q o (-e)).encard ≤ (above (maxima p q v b) o (-e)).encard

theorem failure (hq : TwoNegative q k l) (f : Frame p k l v b e)
    (clean : axial p q (p k) e = ∅) (h : Threshold p q (p k) v b e) :
    (positive q).encard < (maxima p q v b).encard := by
  have le := add_le_add h.2.2.1 h.2.2.2
  rw [add_right_comm, ← maxima_count f hq.pos] at le
  have eq : (positive q).encard =
      (sources p q (p k) e).encard + (sources p q (p k) (-e)).encard := by
    rw [source_count p q (p k) e, clean, Set.encard_empty, add_zero]
  rw [← eq] at le
  refine lt_of_lt_of_le ?_ le
  rw [← (Set.toFinite _).cast_ncard_eq]
  exact_mod_cast Nat.lt_succ_self _

theorem threshold (h : Deficit.Bad p q (p k) v b e) :
    Threshold p q (p k) v b e := by
  obtain ⟨ha,hb,hu,hw⟩ := h
  refine ⟨Set.one_le_encard_iff_nonempty.mp ha, Set.one_le_encard_iff_nonempty.mp hb,hu.ge,?_⟩
  rcases hw with ⟨_, he⟩ | ⟨_, he⟩ | ⟨_, he⟩
  · exact he.ge
  · exact le_self_add.trans_eq he.symm
  · exact le_self_add.trans_eq he.symm

/-- Open split-side obstruction. It concerns only systems with strictly
off-axis positives. The signs and counts refer to a single physical field. -/
def Exclusion : Prop :=
  ∀ {n : ℕ} {p : Fin n → Space} {q : Fin n → ℝ} {k l : Fin n} {v e : Space} {b : ℝ},
    Function.Injective p → TwoNegative q k l → Frame p k l v b e → axial p q (p k) e = ∅ →
      ¬Threshold p q (p k) v b e

theorem necessary (h : M) : Exclusion :=
  fun inj hq f clean bad => (failure hq f clean bad).not_ge (h inj hq f.unit f.level)

theorem iff_exclusion (side : Side) : M ↔ Exclusion := by
  refine ⟨necessary, fun h => m_iff.mpr ?_⟩
  intro n p q k l v e b inj hq f clean
  apply le_of_not_gt
  intro bad
  rcases Deficit.classify (s2_iff.mpr side) inj hq f bad with a | a
  · exact h inj hq f clean (threshold a)
  have eq : axial p q (p k) (-e) = axial p q (p k) e := by
    ext
    simp [axial, inner_neg_left]
  exact h inj hq (reverse f) (eq.trans clean) (threshold a)

end
end Max.Hypotheses.PolyMax.Scratch.Maxima.Reduction.Clean

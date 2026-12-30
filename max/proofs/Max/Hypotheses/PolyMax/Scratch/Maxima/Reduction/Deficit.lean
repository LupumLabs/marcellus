import Max.Hypotheses.PolyMax.Scratch.Maxima.Reduction.Compensation
import Mathlib.Tactic.ENatToNat

/-! # Exact residual counts after the side conjecture

Write a,b for the positive site counts on the two open sides, c for
the axial count, and u,w for the maximum counts. Suppose S2 holds in
both orientations. A failure of M then requires a,b ≥ 1. After choosing
the saturated side as the first one, there are exactly three patterns

* c = 0, (u,w) = (a+1,b)
* c = 0, (u,w) = (a+1,b+1)
* c = 1, (u,w) = (a+1,b+1)

The converse for these patterns is unconditional. In particular one
side must have two distinct maxima while the other has at least one.
-/

namespace Max.Hypotheses.PolyMax.Scratch.Maxima.Reduction.Deficit

open Statement Geometry Count Assembly
open scoped RealInnerProductSpace

set_option autoImplicit false
noncomputable section

variable {n : ℕ} {p : Fin n → Space} {q : Fin n → ℝ} {v e : Space} {b : ℝ} {k l : Fin n}

/-- The side with excess is placed first. -/
def Pattern (a b c u w : ℕ∞) : Prop :=
  1 ≤ a ∧ 1 ≤ b ∧ u = a + 1 ∧
    ((c = 0 ∧ w = b) ∨ (c = 0 ∧ w = b + 1) ∨ (c = 1 ∧ w = b + 1))

theorem table {a b c u w : ℕ∞} (up : u ≤ a + 1) (dn : w ≤ b + 1)
    (rise : 1 ≤ a) (fall : 1 ≤ b) (bad : a + b + c < u + w) :
    Pattern a b c u w ∨ Pattern b a c w u := by
  obtain ⟨hab,hc⟩ := ENat.add_lt_top.mp (bad.trans_le le_top)
  obtain ⟨ha,hb⟩ := ENat.add_lt_top.mp hab
  have hu := up.trans_lt (ENat.add_lt_top.mpr ⟨ha, by simp⟩)
  have hw := dn.trans_lt (ENat.add_lt_top.mpr ⟨hb, by simp⟩)
  lift a to ℕ using ha.ne
  lift b to ℕ using hb.ne
  lift c to ℕ using hc.ne
  lift u to ℕ using hu.ne
  lift w to ℕ using hw.ne
  unfold Pattern
  enat_to_nat
  omega

theorem exceeds {a b c u w : ℕ∞} (ha : a ≠ ⊤) (hb : b ≠ ⊤) (h : Pattern a b c u w) :
    a + b + c < u + w := by
  lift a to ℕ using ha
  lift b to ℕ using hb
  rcases h with ⟨_, _, rfl, ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩⟩ <;>
    enat_to_nat <;> omega

theorem minimum {a b c u w : ℕ∞} (h : Pattern a b c u w) :
    2 ≤ u ∧ 1 ≤ w := by
  obtain ⟨ha,hb,rfl,cases⟩ := h
  constructor
  · exact (by norm_num : (2 : ℕ∞) = 1+1).le.trans (add_le_add_left ha _)
  rcases cases with ⟨_,rfl⟩ | ⟨_,rfl⟩ | ⟨_,rfl⟩
  · exact hb
  · exact hb.trans le_self_add
  · exact hb.trans le_self_add

def Bad (p : Fin n → Space) (q : Fin n → ℝ) (o v : Space) (b : ℝ) (e : Space) : Prop :=
  Pattern (sources p q o e).encard (sources p q o (-e)).encard (axial p q o e).encard
    (above (maxima p q v b) o e).encard (above (maxima p q v b) o (-e)).encard

theorem failure (f : Frame p k l v b e) (hq : TwoNegative q k l)
    (h : Bad p q (p k) v b e) : (positive q).encard < (maxima p q v b).encard := by
  rw [maxima_count f hq.pos, source_count p q (p k) e]
  exact exceeds (Set.toFinite _).encard_lt_top.ne (Set.toFinite _).encard_lt_top.ne h

theorem classify (h₂ : S2) (inj : Function.Injective p) (hq : TwoNegative q k l)
    (f : Frame p k l v b e) (bad : (positive q).encard < (maxima p q v b).encard) :
    Bad p q (p k) v b e ∨ Bad p q (p k) v b (-e) := by
  have up := h₂ inj hq f
  have dn := h₂ inj hq (reverse f)
  have apart : ¬NoOpposite (maxima p q v b) (p k) e :=
    fun h => bad.not_ge (le_self_add.trans (p7_at f hq.pos h up dn))
  rw [noOpposite_iff, not_or] at apart
  have ha := opposite_source (reverse f) hq.pos (Set.nonempty_iff_ne_empty.mpr apart.2)
  rw [neg_neg] at ha
  have hb := opposite_source f hq.pos (Set.nonempty_iff_ne_empty.mpr apart.1)
  have eq : axial p q (p k) (-e) = axial p q (p k) e := by
    ext
    simp [axial, inner_neg_left]
  rw [source_count p q (p k) e, maxima_count f hq.pos] at bad
  unfold Bad
  rw [neg_neg, eq]
  exact table up dn (Set.one_le_encard_iff_nonempty.mpr ha)
    (Set.one_le_encard_iff_nonempty.mpr hb) bad

/-- Open residual exclusion in the class of actual distinct-site configurations. -/
def Exclusion : Prop :=
  ∀ {n : ℕ} {p : Fin n → Space} {q : Fin n → ℝ} {k l : Fin n}
    {v e : Space} {b : ℝ}, Function.Injective p → TwoNegative q k l →
      Frame p k l v b e → ¬Bad p q (p k) v b e

theorem necessary (h : M) : Exclusion :=
  fun inj hq f test => (failure f hq test).not_ge (h inj hq f.unit f.level)

theorem iff_exclusion (h₂ : S2) : M ↔ Exclusion := by
  refine ⟨necessary, ?_⟩
  intro no n p q k l v b inj hq hv level
  obtain ⟨e,f⟩ := exists_frame hv level (inj.ne hq.ne)
  exact le_of_not_gt fun bad =>
    (classify h₂ inj hq f bad).elim (no inj hq f) (no inj hq (reverse f))

/-- The smallest simultaneous observation task left by S2. -/
theorem triple (h : Bad p q (p k) v b e) :
    ∃ x ∈ above (maxima p q v b) (p k) e, ∃ y ∈ above (maxima p q v b) (p k) e,
      x ≠ y ∧ (above (maxima p q v b) (p k) (-e)).Nonempty := by
  obtain ⟨up, dn⟩ := minimum h
  have h' : ¬(above (maxima p q v b) (p k) e).Subsingleton :=
    fun hs => (by norm_num : ¬(2 : ℕ∞) ≤ 1) (up.trans (Set.encard_le_one_iff_subsingleton.mpr hs))
  obtain ⟨x,hx,y,hy,ne⟩ := Set.not_subsingleton_iff.mp h'
  exact ⟨x,hx,y,hy,ne,Set.one_le_encard_iff_nonempty.mp dn⟩

end
end Max.Hypotheses.PolyMax.Scratch.Maxima.Reduction.Deficit

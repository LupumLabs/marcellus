import Max.Hypotheses.PolyMax.Offplane.Twin.Form
import Max.Hypotheses.PolyMax.Scratch.Maxima.Pole.RidgeAxis

/-! # Global count for equal marks and bisected positive sites

The only input to the side count beyond the configuration is exclusion of
opposite maxima equidistant from the marks. This is the conclusion of
`Duality.Bisector.no_opposite_crest`, stated below with the physical parameters
fixed. Keeping it as an argument respects the independence of the two inquiries.
All other steps, including the axial case and the spare positive label, are local.
-/

namespace Max.Hypotheses.PolyMax.Scratch.Maxima.Pole.RidgeAxisGlobal

open Challenge Electrostatics DefectBasic Ridge RidgeFar RidgeAxis Set
open scoped RealInnerProductSpace

set_option autoImplicit false
noncomputable section

variable {n : ℕ} {p : Fin n → Space} {q : Fin n → ℝ} {i l : Fin n}
  {v e X : Space} {b : ℝ}

/-- The exact opposite-side exclusion used in the count, after fixing the frame
and the signs of all unmarked charges. -/
def Excludes (p : Fin n → Space) (q : Fin n → ℝ) (i l : Fin n) (v e : Space) (b : ℝ) : Prop :=
  ∀ {x y : Space}, ⟪v, x⟫ = b → ⟪v, y⟫ = b →
    0 < ⟪e, x - p i⟫ → ⟪e, y - p i⟫ < 0 →
    dist x (p i) = dist x (p l) → dist y (p i) = dist y (p l) →
    x ∈ equilibria q p → y ∈ equilibria q p →
    (∀ u : Space, ⟪v, u⟫ = 0 → u ≠ 0 → iteratedFDeriv ℝ 2 (potential q p) x ![u, u] < 0) →
    (∀ u : Space, ⟪v, u⟫ = 0 → u ≠ 0 → iteratedFDeriv ℝ 2 (potential q p) y ![u, u] < 0) →
    False

private theorem reverse (f : Frame p i l v e b) : Frame p i l v (-e) b :=
  ⟨f.unit, f.level, f.distinct, by rw [inner_neg_right, f.tangent, neg_zero],
    by rw [inner_neg_left, f.perp, neg_zero], neg_ne_zero.mpr f.nonzero⟩

private theorem mass (f : Frame p i l v e b) (h : Maximum p q v b X) :
    ∑ j, weight p q X j < 0 :=
  ((Offplane.crest_iff f.unit f.level h.2.1 (mem_iff.mp h.1).1).mp h.2.2).1

private theorem off (f : Frame p i l v e b) (pos : ∀ j, j ≠ i → j ≠ l → 0 < q j)
    (h : Maximum p q v b X) : X ∈ side p i e ∨ X ∈ side p i (-e) := by
  rcases lt_trichotomy 0 ⟪e, X - p i⟫ with up | zero | dn
  · exact Or.inl up
  · have nonneg (j) (hj : j ∉ ({i, l} : Finset (Fin n))) : 0 ≤ q j := by
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hj
      exact (pos j hj.1 hj.2).le
    exfalso
    apply (h.2.2 e f.tangent f.nonzero).not_ge
    apply Offplane.Twin.transverse nonneg ⟨h.1, (mass f h).le⟩
    intro j hj
    rw [real_inner_comm]
    rcases Finset.mem_insert.mp hj with rfl | hj
    · exact zero.symm
    rw [Finset.mem_singleton.mp hj, ← sub_sub_sub_cancel_right X (p l) (p i),
      inner_sub_right, ← zero, f.perp, sub_self]
  exact Or.inr (by change 0 < ⟪-e, X - p i⟫; rw [inner_neg_left, neg_pos]; exact dn)

/-- A maximum on the strict side requires a positive label outside that side. -/
private theorem spare (f : Frame p i l v e b) (pos : ∀ j, j ≠ i → j ≠ l → 0 < q j)
    (h : Maximum p q v b X) (up : X ∈ side p i e) :
    ∃ j, 0 < q j ∧ p j ∉ side p i e := by
  have proj := congrArg (fun Y => ⟪e, Y⟫) (mem_iff.mp h.1).2
  simp only [field, inner_sum, real_inner_smul_right, inner_zero_right] at proj
  have eq : (∑ j, weight p q X j) * ⟪e, X - p i⟫ =
      ∑ j, weight p q X j * ⟪e, p j - p i⟫ := by
    rw [← sub_eq_zero, Finset.sum_mul, ← Finset.sum_sub_distrib, ← proj]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [← mul_sub, ← inner_sub_right, sub_sub_sub_cancel_right]
  have neg := mul_neg_of_neg_of_pos (mass f h) (show 0 < ⟪e, X - p i⟫ from up)
  rw [eq] at neg
  by_contra empty
  apply neg.not_ge
  refine Finset.sum_nonneg fun j _ => ?_
  by_cases hi : j = i
  · rw [hi, sub_self, inner_zero_right, mul_zero]
  by_cases hl : j = l
  · rw [hl, f.perp, mul_zero]
  have hq := pos j hi hl
  have hj : p j ∈ side p i e := by_contra fun no => empty ⟨j, hq, no⟩
  exact mul_nonneg (div_nonneg hq.le (pow_nonneg dist_nonneg _))
    (show 0 < ⟪e, p j - p i⟫ from hj).le

private theorem all_above (f : Frame p i l v e b) (same : q l = q i) (neg : q i ≤ 0)
    (pos : ∀ j, j ≠ i → j ≠ l → 0 < q j) (sites : Bisected p i l)
    (up : ∀ X, Maximum p q v b X → X ∈ side p i e) :
    {X | Maximum p q v b X}.encard ≤ {j | 0 < q j}.encard := by
  rcases eq_empty_or_nonempty {X | Maximum p q v b X} with empty | ⟨X, hx⟩
  · rw [empty, encard_empty]
    exact bot_le
  obtain ⟨j, hj, out⟩ := spare f pos hx (up X hx)
  let J := {j | 0 < q j ∧ p j ∈ side p i e}
  have ne : j ∉ J := fun hm => out hm.2
  have sub : insert j J ⊆ {j | 0 < q j} := by
    intro k hk
    rcases mem_insert_iff.mp hk with rfl | hk
    · exact hj
    exact hk.1
  have le := encard_mono sub
  rw [encard_insert_of_notMem ne] at le
  have incl : {x | Maximum p q v b x} ⊆ {x ∈ side p i e | Maximum p q v b x} :=
    fun x h => ⟨up x h, h⟩
  exact (encard_mono incl).trans ((budget f same neg pos sites).trans le)

/-- The global bound follows from the opposite-bisector exclusion. It counts
all nondegenerate in-plane maxima, including the case with no positive sites. -/
theorem count (f : Frame p i l v e b) (same : q l = q i) (neg : q i ≤ 0)
    (pos : ∀ j, j ≠ i → j ≠ l → 0 < q j) (sites : Bisected p i l)
    (exclude : Excludes p q i l v e b) :
    {X | Maximum p q v b X}.encard ≤ {j | 0 < q j}.encard := by
  by_cases all : ∀ X, Maximum p q v b X → X ∈ side p i e
  · exact all_above f same neg pos sites all
  push Not at all
  obtain ⟨Y, hy, no⟩ := all
  have below := (off f pos hy).resolve_left no
  have dn : ⟪e, Y - p i⟫ < 0 := by
    change 0 < ⟪-e, Y - p i⟫ at below
    rwa [inner_neg_left, neg_pos] at below
  apply all_above (reverse f) same neg pos sites
  intro X hx
  refine (off f pos hx).resolve_left fun up => ?_
  exact exclude hx.2.1 hy.2.1 up dn (equidistant f same neg pos sites up hx)
    (equidistant (reverse f) same neg pos sites below hy) hx.1 hy.1 hx.2.2 hy.2.2

end
end Max.Hypotheses.PolyMax.Scratch.Maxima.Pole.RidgeAxisGlobal

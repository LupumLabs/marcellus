import Max.Hypotheses.PolyMax.Packing.Coulomb.Gap
import Max.Hypotheses.PolyMax.Packing.Net

/-! # Grouping disjoint balls at Coulomb equilibria

The input `LocalBound` is a local estimate for sums of squares of radii.
Its constant absorbs any dependence on the configuration or site count.
The groups in this file require neither isolation nor nondegeneracy.
-/

namespace Max.Hypotheses.PolyMax.Packing

open Electrostatics Finset Metric

set_option autoImplicit false
noncomputable section

variable {n : ℕ} {p : Fin n → Space} {q : Fin n → ℝ}
  {Z : Finset Space} {r : Space → ℝ} {C : ℝ}

/-- Pairwise disjoint open balls about equilibria, with each radius at most
half of the distance to every site. -/
structure Selection (p : Fin n → Space) (q : Fin n → ℝ)
    (Z : Finset Space) (r : Space → ℝ) : Prop where
  root : ∀ x ∈ Z, Equilibrium p q x
  pos : ∀ x ∈ Z, 0 < r x
  size : ∀ x ∈ Z, ∀ i, 2 * r x ≤ dist x (p i)
  disjoint : (Z : Set Space).PairwiseDisjoint (fun x => ball x (r x))

theorem Selection.mono (sel : Selection p q Z r) {W : Finset Space} (sub : W ⊆ Z) :
    Selection p q W r :=
  ⟨fun x hx => sel.root x (sub hx), fun x hx => sel.pos x (sub hx),
    fun x hx => sel.size x (sub hx), fun _ hx _ hy ne => sel.disjoint (sub hx) (sub hy) ne⟩

/-- Local radius-squared packing input. The nodal area argument would give
this hypothesis with C equal to an absolute constant times the number of sites. -/
def LocalBound (p : Fin n → Space) (q : Fin n → ℝ) (C : ℝ) : Prop :=
  ∀ (Z : Finset Space) (r : Space → ℝ), Selection p q Z r →
    ∀ (c : Space) (R : ℝ), 0 < R → (∀ x ∈ Z, ball x (r x) ⊆ ball c R) →
      ∑ x ∈ Z, r x ^ 2 ≤ C * R ^ 2

theorem LocalBound.nonneg (b : LocalBound p q C) : 0 ≤ C := by
  have empty : Selection p q ∅ (fun _ => 0) := by
    constructor <;> simp
  simpa using b _ _ empty 0 1 one_pos (by simp)

open scoped Classical in
def sites (p : Fin n → Space) : Finset Space := univ.image p

theorem mem_sites {y : Space} : y ∈ sites p ↔ ∃ i, p i = y := by
  classical
  simp [sites]

theorem sites_card (p : Fin n → Space) : (sites p).card ≤ n := by
  classical
  simpa [sites] using (card_image_le (s := univ) (f := p))

/-- A root assigned to the net point c at scale s has nearest site
distance in [2s,4s) and is within 6s of c. -/
structure Assigned (p : Fin n → Space) (x : Space) (a : ℤ × Space) : Prop where
  low : ∀ i, 2 * scale a.1 ≤ dist x (p i)
  high : ∃ i, dist x (p i) < 4 * scale a.1
  close : dist x a.2 < 6 * scale a.1

variable [NeZero n] {S : ℤ → Finset Space} {a : ℤ × Space} {x : Space}

theorem sites_nonempty (p : Fin n → Space) : (sites p).Nonempty :=
  ⟨p 0, mem_sites.mpr ⟨0, rfl⟩⟩

theorem Net.assign (h : Net (sites p) S) (off : ∀ i, x ≠ p i) :
    ∃ a : ℤ × Space, a.2 ∈ S a.1 ∧ Assigned p x a := by
  obtain ⟨i, _, least⟩ := univ.exists_min_image (fun i => dist x (p i)) univ_nonempty
  obtain ⟨j, lo, hi⟩ := exists_mem_Ico_zpow (dist_pos.mpr (off i)) (by norm_num : (1:ℝ) < 2)
  have e : scale j = 2 * scale (j-1) := by rw [← scale_succ, sub_add_cancel]
  change scale j ≤ dist x (p i) at lo
  change dist x (p i) < scale (j+1) at hi
  rw [scale_succ, e] at hi
  obtain ⟨c, hc, near⟩ := h.cover (j-1) (p i) (mem_sites.mpr ⟨i, rfl⟩)
  refine ⟨(j-1, c), hc, ?_, ⟨i, ?_⟩, ?_⟩
  · exact fun l => e.ge.trans (lo.trans (least l (mem_univ l)))
  · change dist x (p i) < 4 * scale (j-1)
    linarith
  · change dist x c < 6 * scale (j-1)
    linarith [dist_triangle x (p i) c]

theorem Assigned.gap (g : Assigned p x a) (hc : a.2 ∈ sites p)
    (pos : ∀ i, 0 < q i) (eq : Equilibrium p q x) :
    scale a.1 < nearest (sites p) a.1 a.2 ∧
      scale a.1 ^ 2 ≤ lengthSq p q x * (2 * scale a.1 / nearest (sites p) a.1 a.2) := by
  obtain ⟨i, hi⟩ := mem_sites.mp hc
  have lo : 2 * scale a.1 ≤ dist x a.2 := hi ▸ g.low i
  have hs := scale_pos a.1
  obtain ⟨j, hj⟩ := exists_far pos eq (show scale a.1 < dist x a.2 by linarith)
  obtain ⟨⟨y, _, lt, e⟩, least⟩ := nearest_spec
    (P := sites p) ⟨p j, mem_sites.mpr ⟨j, rfl⟩, hj⟩
  have hL := lt.trans_eq e
  have bound := distance_gap pos eq hs hL g.low lo g.close.le
    (fun l => least (p l) (mem_sites.mpr ⟨l, rfl⟩))
  refine ⟨hL, ?_⟩
  rw [← mul_div_assoc, le_div_iff₀ (hs.trans hL)]
  linarith only [mul_le_mul_of_nonneg_left bound hs.le]

/-- Apply the local input in the ball of radius 8s and an upper bound w
for the ratio s²/D² throughout this group. -/
theorem Selection.group_le (sel : Selection p q Z r) (pos : ∀ i, 0 < q i)
    (b : LocalBound p q C) (group : ∀ x ∈ Z, Assigned p x a)
    {w : ℝ} (hw : 0 ≤ w) (cost : ∀ x ∈ Z, scale a.1 ^ 2 ≤ lengthSq p q x * w) :
    ∑ x ∈ Z, r x ^ 2 / lengthSq p q x ≤ 64 * C * w := by
  have hs := scale_pos a.1
  have local_sum := b Z r sel a.2 (8 * scale a.1) (by positivity) (by
    intro x hx y hy
    obtain ⟨i, hi⟩ := (group x hx).high
    exact mem_ball.mpr (by
      linarith [mem_ball.mp hy, (group x hx).close, sel.size x hx i, dist_triangle y x a.2]))
  calc
    _ ≤ ∑ x ∈ Z, r x ^ 2 * (w / scale a.1 ^ 2) := by
      refine sum_le_sum fun x hx => ?_
      have lo := lengthSq_lower pos (sel.root x hx).1 (by positivity) (group x hx).low
      have d : 0 < lengthSq p q x := lt_of_lt_of_le (by positivity) lo
      rw [div_eq_mul_one_div]
      apply mul_le_mul_of_nonneg_left _ (sq_nonneg _)
      rw [div_le_div_iff₀ d (by positivity), one_mul, mul_comm w]
      exact cost x hx
    _ ≤ C * (8 * scale a.1) ^ 2 * (w / scale a.1 ^ 2) := by
      rw [← sum_mul]
      exact mul_le_mul_of_nonneg_right local_sum (by positivity)
    _ = _ := by field_simp; ring

end
end Max.Hypotheses.PolyMax.Packing

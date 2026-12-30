import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Tactic.Choose
import Mathlib.Tactic.Linarith

/-! # Preserving a sharp bound under two opposite perturbations

Each isolated zero gives two half-intervals. A perturbation negative
at the zero and positive at positive samples detects one half-interval
for each positive outer endpoint. Apply the same construction to the
negative function. All half-intervals are detected by these two tests,
including when the original function does not change sign at its zero.
-/

namespace Max.Hypotheses.PolyMax.Meridian.Dual

open Filter Topology Finset

set_option autoImplicit false

/-- On every finite sample in the domain, strict positivity persists and
zeros move below zero under some continuous perturbation with at most K roots. -/
def Perturb (D : ℝ → Prop) (f : ℝ → ℝ) (K : ℕ) : Prop :=
  ∀ W : Finset ℝ, (∀ t ∈ W, D t) →
    ∃ g : ℝ → ℝ, Continuous g ∧
      (∀ t ∈ W, (f t = 0 → g t < 0) ∧ (0 < f t → 0 < g t)) ∧
      ∀ U : Finset ℝ, (∀ t ∈ U, g t = 0) → U.card ≤ K

variable {D : ℝ → Prop} {f : ℝ → ℝ} {K : ℕ}

private theorem spacing (T : Finset ℝ)
    (isolated : ∀ t ∈ T, ∀ᶠ u in 𝓝[≠] t, D u ∧ f u ≠ 0) :
    ∃ r : ℝ, 0 < r ∧
      (∀ t ∈ T, D (t-r) ∧ f (t-r) ≠ 0 ∧ D (t+r) ∧ f (t+r) ≠ 0) ∧
      ∀ t ∈ T, ∀ u ∈ T, t ≠ u → 2*r < |t-u| := by
  have near : ∀ᶠ r : ℝ in 𝓝[>] 0, ∀ t ∈ T,
      D (t-r) ∧ f (t-r) ≠ 0 ∧ D (t+r) ∧ f (t+r) ≠ 0 := by
    apply (eventually_all_finset T).mpr
    intro t ht
    obtain ⟨d, hd, h⟩ := Metric.mem_nhds_iff.mp
      (eventually_nhdsWithin_iff.mp (isolated t ht))
    filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (gt_mem_nhds hd)] with r hr rd
    change 0 < r at hr
    change r < d at rd
    have l := h (a := t-r) (by rw [Metric.mem_ball, Real.dist_eq, abs_lt]; constructor <;> linarith)
      (by change t-r ≠ t; linarith)
    have u := h (a := t+r) (by rw [Metric.mem_ball, Real.dist_eq, abs_lt]; constructor <;> linarith)
      (by change t+r ≠ t; linarith)
    exact ⟨l.1, l.2, u⟩
  have sep : ∀ᶠ r : ℝ in 𝓝[>] 0, ∀ t ∈ T, ∀ u ∈ T, t ≠ u → 2*r < |t-u| := by
    refine (eventually_all_finset T).mpr fun t _ => (eventually_all_finset T).mpr fun u _ => ?_
    by_cases e : t = u
    · simp [e]
    have hp := abs_pos.mpr (sub_ne_zero.mpr e)
    filter_upwards [mem_nhdsWithin_of_mem_nhds
      (gt_mem_nhds (show (0:ℝ) < |t-u|/2 by linarith))] with r hr _
    change r < |t-u|/2 at hr
    linarith
  exact ((show ∀ᶠ r : ℝ in 𝓝[>] 0, 0 < r from self_mem_nhdsWithin).and
    (near.and sep)).exists

theorem transfer (plus : Perturb D f K) (minus : Perturb D (fun x => -f x) K)
    (T : Finset ℝ) (zero : ∀ t ∈ T, D t ∧ f t = 0)
    (isolated : ∀ t ∈ T, ∀ᶠ u in 𝓝[≠] t, D u ∧ f u ≠ 0) : T.card ≤ K := by
  classical
  obtain ⟨r, pos, test, sep⟩ := spacing T isolated
  let W := T ∪ T.image (fun t => t-r) ∪ T.image (fun t => t+r)
  have valid (x) (hx : x ∈ W) : D x := by
    rcases mem_union.mp hx with h|h
    · rcases mem_union.mp h with m|m
      · exact (zero x m).1
      obtain ⟨t, ht, rfl⟩ := mem_image.mp m
      exact (test t ht).1
    obtain ⟨t, ht, rfl⟩ := mem_image.mp h
    exact (test t ht).2.2.1
  obtain ⟨g, cg, good, bg⟩ := plus W valid
  obtain ⟨h, ch, best, bh⟩ := minus W valid
  let hit (u : ℝ) := g u = 0 ∨ h u = 0
  have neg (t) (ht : t ∈ T) : g t < 0 ∧ h t < 0 := by
    have m : t ∈ W := mem_union_left _ (mem_union_left _ ht)
    exact ⟨(good t m).1 (zero t ht).2, (best t m).1 (by simp [(zero t ht).2])⟩
  have high (u) (hu : u ∈ W) (nz : f u ≠ 0) : 0 < g u ∨ 0 < h u :=
    (lt_or_gt_of_ne nz).symm.imp (good u hu).2 (fun e => (best u hu).2 (neg_pos.mpr e))
  have left (t) (ht : t ∈ T) : ∃ u ∈ Set.Ioo (t-r) t, hit u := by
    have le : t-r ≤ t := sub_le_self _ pos.le
    have m : t-r ∈ W := mem_union_left _ (mem_union_right _ (mem_image_of_mem _ ht))
    rcases high _ m (test t ht).2.1 with e|e
    · obtain ⟨u, hu, z⟩ := intermediate_value_Ioo' le cg.continuousOn ⟨(neg t ht).1, e⟩
      exact ⟨u, hu, Or.inl z⟩
    obtain ⟨u, hu, z⟩ := intermediate_value_Ioo' le ch.continuousOn ⟨(neg t ht).2, e⟩
    exact ⟨u, hu, Or.inr z⟩
  have right (t) (ht : t ∈ T) : ∃ u ∈ Set.Ioo t (t+r), hit u := by
    have le : t ≤ t+r := le_add_of_nonneg_right pos.le
    have m : t+r ∈ W := mem_union_right _ (mem_image_of_mem _ ht)
    rcases high _ m (test t ht).2.2.2 with e|e
    · obtain ⟨u, hu, z⟩ := intermediate_value_Ioo le cg.continuousOn ⟨(neg t ht).1, e⟩
      exact ⟨u, hu, Or.inl z⟩
    obtain ⟨u, hu, z⟩ := intermediate_value_Ioo le ch.continuousOn ⟨(neg t ht).2, e⟩
    exact ⟨u, hu, Or.inr z⟩
  choose! a ha za using left
  choose! b hb zb using right
  have unique (t) (ht : t ∈ T) (u) (hu : u ∈ T) (x : ℝ)
      (lt : |x-t| < r) (lu : |x-u| < r) : t = u := by
    by_contra ne
    rw [abs_sub_comm] at lt
    linarith [sep t ht u hu ne, abs_sub_le t x u]
  have al (t) (ht : t ∈ T) : |a t - t| < r := by
    obtain ⟨l,d⟩ := ha t ht
    exact abs_lt.mpr (by constructor <;> linarith)
  have bl (t) (ht : t ∈ T) : |b t - t| < r := by
    obtain ⟨l,d⟩ := hb t ht
    exact abs_lt.mpr (by constructor <;> linarith)
  have ia : Set.InjOn a T := fun t ht u hu e =>
    unique t ht u hu _ (al t ht) (by rw [e]; exact al u hu)
  have ib : Set.InjOn b T := fun t ht u hu e =>
    unique t ht u hu _ (bl t ht) (by rw [e]; exact bl u hu)
  have disj : Disjoint (T.image a) (T.image b) := by
    refine disjoint_left.mpr ?_
    intro x hx hy
    obtain ⟨t, ht, rfl⟩ := mem_image.mp hx
    obtain ⟨u, hu, e⟩ := mem_image.mp hy
    have tu := unique t ht u hu _ (al t ht) (by rw [← e]; exact bl u hu)
    linarith [(ha t ht).2, (hb u hu).1]
  let U := T.image a ∪ T.image b
  have every (x) (hx : x ∈ U) : hit x := by
    rcases mem_union.mp hx with m|m
    · obtain ⟨t, ht, rfl⟩ := mem_image.mp m
      exact za t ht
    obtain ⟨t, ht, rfl⟩ := mem_image.mp m
    exact zb t ht
  have card : U.card = T.card + T.card := by
    unfold U
    rw [card_union_of_disjoint disj, card_image_of_injOn ia,
      card_image_of_injOn ib]
  have sum := U.card_filter_add_card_filter_not (fun x => g x = 0)
  have up := bg (U.filter fun x => g x = 0) (fun _ m => (mem_filter.mp m).2)
  have down := bh (U.filter fun x => ¬ g x = 0) (fun x m =>
    (every x (mem_filter.mp m).1).resolve_left (mem_filter.mp m).2)
  omega

end Max.Hypotheses.PolyMax.Meridian.Dual

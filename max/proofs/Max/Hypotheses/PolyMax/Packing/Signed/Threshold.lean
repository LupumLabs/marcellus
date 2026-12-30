import Max.Hypotheses.PolyMax.Packing.Coulomb.Group
import Max.Hypotheses.PolyMax.Packing.Net.Bins
import Max.Hypotheses.PolyMax.Packing.Signed.Gap

/-! # Packing above a cancellation threshold

Assign roots at the usual nearest-site scale. Nesting retains the same
representatives at m levels finer, where the signed distance gap applies.
The local bound still acts at the original scale. Splitting the costs at
bin 2m+5 gives a bound linear in m.
-/

namespace Max.Hypotheses.PolyMax.Packing

open Finset Metric

set_option autoImplicit false
noncomputable section

variable {n : ℕ} {p : Fin n → Space} {q : Fin n → ℝ}
  {Z : Finset Space} {r : Space → ℝ} {C : ℝ}

private theorem sum_cover {ι : Type*} [Nonempty ι] (sel : Selection p q Z r)
    (b : LocalBound p q C) (d : Space → ℝ) (c : ι → Space) (R cost : ι → ℝ)
    (valid : ι → Prop) (hit : ∀ x ∈ Z, ∃ a, valid a ∧ 0 < R a ∧
      ball x (r x) ⊆ ball (c a) (R a) ∧ 0 < d x ∧ R a ^ 2 ≤ d x * cost a) :
    ∃ A : Finset ι, (∀ a ∈ A, valid a) ∧
      (∑ x ∈ Z, r x ^ 2 / d x) ≤ C * ∑ a ∈ A, cost a := by
  classical
  let f (x : Space) := if h : x ∈ Z then (hit x h).choose else Classical.arbitrary ι
  have ok (x) (hx : x ∈ Z) :
      valid (f x) ∧ 0 < R (f x) ∧ ball x (r x) ⊆ ball (c (f x)) (R (f x)) ∧
      0 < d x ∧ R (f x) ^ 2 ≤ d x * cost (f x) := by
    rw [show f x = _ from dif_pos hx]
    exact (hit x hx).choose_spec
  refine ⟨Z.image f, ?_, ?_⟩
  · intro a ha
    obtain ⟨x, hx, rfl⟩ := mem_image.mp ha
    exact (ok x hx).1
  rw [← sum_fiberwise_of_maps_to (g := f) (t := Z.image f)
    (fun _ hx => mem_image_of_mem _ hx), mul_sum]
  refine sum_le_sum fun a ha => ?_
  let W := Z.filter fun x => f x = a
  have group (x) (hx : x ∈ W) :
      ball x (r x) ⊆ ball (c a) (R a) ∧ 0 < d x ∧ R a ^ 2 ≤ d x * cost a :=
    (mem_filter.mp hx).2 ▸ (ok x (mem_filter.mp hx).1).2.2
  obtain ⟨x, hx, eq⟩ := mem_image.mp ha
  have pos : 0 < R a := eq ▸ (ok x hx).2.1
  have gx := group x (mem_filter.mpr ⟨hx, eq⟩)
  have nn : 0 ≤ cost a := nonneg_of_mul_nonneg_right
    ((sq_nonneg _).trans gx.2.2) gx.2.1
  have area := b W r (sel.mono (filter_subset _ _)) (c a) (R a) pos (fun y hy => (group y hy).1)
  calc
    _ ≤ ∑ y ∈ W, r y ^ 2 * (cost a / R a ^ 2) := by
      refine sum_le_sum fun y hy => ?_
      obtain ⟨_, hd, h⟩ := group y hy
      rw [div_eq_mul_one_div]
      apply mul_le_mul_of_nonneg_left _ (sq_nonneg _)
      rwa [div_le_div_iff₀ hd (by positivity), one_mul, mul_comm (cost a)]
    _ ≤ C * R a ^ 2 * (cost a / R a ^ 2) := by
      rw [← sum_mul]
      exact mul_le_mul_of_nonneg_right area (by positivity)
    _ = _ := by field_simp

variable [NeZero n]

private theorem representative (sel : Selection p q Z r) (act : ∃ i, q i ≠ 0)
    {S : ℤ → Finset Space} (net : Net (sites p) S) (m : ℕ) {x : Space} (hx : x ∈ Z)
    (threshold : ((2:ℝ)^m)⁻¹ ≤ cancellation p q x) :
    ∃ a : ℤ × Space, (a.2 ∈ S a.1 ∧ scale a.1 < nearest (sites p) a.1 a.2) ∧
      0 < 8 * scale (a.1 + m) ∧ ball x (r x) ⊆ ball a.2 (8 * scale (a.1 + m)) ∧
      0 < lengthSq p |q| x ∧
      (8 * scale (a.1 + m)) ^ 2 ≤ lengthSq p |q| x *
        (128 * ((2:ℝ)^m)^2 * min (1 / (8 * ((2:ℝ)^m)^2))
          (2 * scale a.1 / nearest (sites p) a.1 a.2)) := by
  have eq := sel.root x hx
  obtain ⟨⟨j,c⟩, hc, g⟩ := net.assign eq.1
  let k := j - (m:ℤ)
  have coarse : scale j = scale k * (2:ℝ)^m := by
    rw [← zpow_natCast, scale, scale, ← zpow_add₀ (by norm_num : (2:ℝ) ≠ 0)]
    simp [k]
  have hs := scale_pos k
  have ht := scale_pos j
  have small : scale k ≤ cancellation p q x * scale j := by
    rw [coarse]
    have h := (inv_le_iff_one_le_mul₀ (by positivity : 0 < (2:ℝ)^m)).mp threshold
    linarith only [mul_le_mul_of_nonneg_left h hs.le]
  obtain ⟨i, hi⟩ := mem_sites.mp (net.sub j hc)
  change p i = c at hi
  have lo : 2 * scale j ≤ dist x c := hi ▸ g.low i
  obtain ⟨⟨l, hl⟩, gap⟩ := signed_gap act eq hs ht small g.low lo g.close.le
  obtain ⟨⟨y, _, lt, e⟩, least⟩ := nearest_spec (P := sites p)
    (k := k) (x := c) ⟨p l, mem_sites.mpr ⟨l, rfl⟩, hl⟩
  have far := lt.trans_eq e
  have bound := gap _ far (fun i => least (p i) (mem_sites.mpr ⟨i, rfl⟩))
  have D : (2 * scale j)^2 ≤ lengthSq p |q| x :=
    lengthSq_abs_lower act eq.1 (by positivity) g.low
  have pos : 0 < lengthSq p |q| x := lt_of_lt_of_le (by positivity) D
  refine ⟨(k,c), ⟨net.nested (show k ≤ j by unfold k; omega) hc, far⟩, ?_⟩
  dsimp only
  rw [show k + (m:ℤ) = j by unfold k; omega]
  refine ⟨by positivity, ?_, pos, ?_⟩
  · intro z hz
    obtain ⟨i, high⟩ := g.high
    have close : dist x c < 6 * scale j := g.close
    change dist x (p i) < 4 * scale j at high
    exact mem_ball.mpr (by linarith [mem_ball.mp hz, sel.size x hx i, dist_triangle z x c])
  rw [← mul_assoc, mul_min_of_nonneg _ _ (by positivity)]
  refine le_min ?_ ?_
  · field_simp
    linarith only [D]
  have := hs.trans far
  rw [coarse, ← mul_div_assoc, le_div_iff₀ this]
  linarith only [mul_le_mul_of_nonneg_left bound
    (show 0 ≤ scale k * ((2:ℝ)^m)^2 by positivity)]

/-- Universal local-to-global transfer at the threshold κ ≥ 2⁻ᵐ. -/
theorem Selection.threshold_of_local (sel : Selection p q Z r) (act : ∃ i, q i ≠ 0)
    (b : LocalBound p q C) (m : ℕ) (h : ∀ x ∈ Z, ((2:ℝ)^m)⁻¹ ≤ cancellation p q x) :
    ∑ x ∈ Z, r x ^ 2 / lengthSq p |q| x ≤
      320 * C * ((n : ℝ) - 1) * (m + 3 : ℝ) := by
  obtain ⟨S, net⟩ := exists_net (sites p)
  let u := 1 / (8 * ((2:ℝ)^m)^2)
  have hu : 0 ≤ u := by unfold u; positivity
  obtain ⟨A, good, cost⟩ := sum_cover sel b (lengthSq p |q|) (Prod.snd (α := ℤ))
    (fun a => 8 * scale (a.1 + m))
    (fun a => 128 * ((2:ℝ)^m)^2 * min u (2 * scale a.1 / nearest (sites p) a.1 a.2))
    (fun a => a.2 ∈ S a.1 ∧ scale a.1 < nearest (sites p) a.1 a.2)
    (fun x hx => representative sel act net m hx (h x hx))
  have bins := net.sum_capped_le (sites_nonempty p) A (fun a ha => (good a ha).1)
    (fun a ha => (good a ha).2) hu (2*m+5)
  have nn := b.nonneg
  rw [← mul_sum] at cost
  refine cost.trans ((mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left bins
    (by positivity : 0 ≤ 128 * ((2:ℝ)^m)^2)) nn).trans ?_)
  calc
    _ = 320 * C * (((sites p).card : ℝ) - 1) * (m + 3 : ℝ) := by
      rw [scale, zpow_natCast, pow_add, mul_comm 2 m, pow_mul]
      unfold u
      push_cast
      field_simp
      ring
    _ ≤ _ := by
      gcongr
      exact sites_card p

end
end Max.Hypotheses.PolyMax.Packing

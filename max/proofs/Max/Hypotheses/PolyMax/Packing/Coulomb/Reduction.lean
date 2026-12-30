import Max.Hypotheses.PolyMax.Packing.Coulomb.Group
import Max.Hypotheses.PolyMax.Packing.Net.Bins

/-! # From the local packing law to a global weight bound

Group roots by their nearest-site scale and a representative net point.
Any uniform bound on the ratio of scale squared to D² may be combined
with the distance-gap estimate by taking the smaller of the two bounds.
-/

namespace Max.Hypotheses.PolyMax.Packing

open Finset

set_option autoImplicit false
noncomputable section

variable {n : ℕ} [NeZero n] {p : Fin n → Space} {q : Fin n → ℝ}
  {Z : Finset Space} {r : Space → ℝ} {C : ℝ}

/-- Reduce any selection to a finite collection of marked scales and centers.
A cap on s²/D² is carried through to the sum over the net. -/
theorem Selection.reduce (sel : Selection p q Z r) (pos : ∀ i, 0 < q i)
    (b : LocalBound p q C) {S : ℤ → Finset Space} (net : Net (sites p) S)
    {u : ℝ} (hu : 0 ≤ u)
    (cap : ∀ x ∈ Z, ∀ a, Assigned p x a → scale a.1 ^ 2 ≤ lengthSq p q x * u) :
    ∃ A : Finset (ℤ × Space), (∀ a ∈ A, a.2 ∈ S a.1) ∧
      (∀ a ∈ A, scale a.1 < nearest (sites p) a.1 a.2) ∧
      (∑ x ∈ Z, r x ^ 2 / lengthSq p q x) ≤
        64 * C * ∑ a ∈ A, min u (2 * scale a.1 / nearest (sites p) a.1 a.2) := by
  classical
  have pick (x) (hx : x ∈ Z) := net.assign (sel.root x hx).1
  let f (x : Space) := if e : x ∈ Z then (pick x e).choose else (0, x)
  have ok (x) (hx : x ∈ Z) : (f x).2 ∈ S (f x).1 ∧ Assigned p x (f x) := by
    rw [show f x = _ from dif_pos hx]
    exact (pick x hx).choose_spec
  let A := Z.image f
  have center (a) (ha : a ∈ A) : a.2 ∈ S a.1 := by
    obtain ⟨x, hx, rfl⟩ := mem_image.mp ha
    exact (ok x hx).1
  have far (a) (ha : a ∈ A) : scale a.1 < nearest (sites p) a.1 a.2 := by
    have hc := net.sub _ (center a ha)
    obtain ⟨x, hx, rfl⟩ := mem_image.mp ha
    exact ((ok x hx).2.gap hc pos (sel.root x hx)).1
  refine ⟨A, center, far, ?_⟩
  rw [← sum_fiberwise_of_maps_to (g := f) (t := A) (fun _ hx => mem_image_of_mem _ hx),
    mul_sum]
  refine sum_le_sum fun a ha => ?_
  let W := Z.filter (fun x => f x = a)
  have sub : W ⊆ Z := filter_subset _ _
  have group (x) (hx : x ∈ W) : Assigned p x a :=
    (mem_filter.mp hx).2 ▸ (ok x (sub hx)).2
  have hs := scale_pos a.1
  have hL := hs.trans (far a ha)
  refine (sel.mono sub).group_le pos b group (le_min hu (by positivity)) ?_
  intro x hx
  have eq := sel.root x (sub hx)
  have g := group x hx
  have nn := (sq_nonneg _).trans (lengthSq_lower pos eq.1 (by positivity) g.low)
  rw [mul_min_of_nonneg _ _ nn]
  exact le_min (cap x (sub hx) a g) (g.gap (net.sub _ (center a ha)) pos eq).2

/-- The cap s²/D² ≤ 1/4 and a split after four dyadic bins give the
global estimate 800 C (m − 1), where m is the number of distinct sites. -/
theorem Selection.weighted_le (sel : Selection p q Z r) (pos : ∀ i, 0 < q i)
    (b : LocalBound p q C) :
    ∑ x ∈ Z, r x ^ 2 / lengthSq p q x ≤ 800 * C * (((sites p).card : ℝ) - 1) := by
  obtain ⟨S, net⟩ := exists_net (sites p)
  have hu : (0:ℝ) ≤ 1/4 := by norm_num
  obtain ⟨A, center, far, cost⟩ := sel.reduce pos b net hu (by
    intro x hx a g
    have hs := scale_pos a.1
    linarith only [lengthSq_lower pos (sel.root x hx).1 (by positivity) g.low])
  have bound := net.sum_capped_le (sites_nonempty p) A center far hu 4
  have hc := b.nonneg
  refine cost.trans ((mul_le_mul_of_nonneg_left bound (by positivity : 0 ≤ 64 * C)).trans_eq ?_)
  norm_num [scale]
  ring

/-- In particular, a local law with linear site dependence yields a quadratic
weighted bound, including arbitrarily degenerate equilibria. -/
theorem Selection.quadratic (sel : Selection p q Z r) (pos : ∀ i, 0 < q i)
    (b : LocalBound p q (C * n)) :
    ∑ x ∈ Z, r x ^ 2 / lengthSq p q x ≤ 800 * C * n * ((n : ℝ) - 1) := by
  rw [mul_assoc (800:ℝ) C (n:ℝ)]
  refine (sel.weighted_le pos b).trans (mul_le_mul_of_nonneg_left ?_ (mul_nonneg
    (by norm_num) b.nonneg))
  exact sub_le_sub (by exact_mod_cast sites_card p) (le_refl _)

end
end Max.Hypotheses.PolyMax.Packing

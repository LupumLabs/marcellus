import Max.Hypotheses.PolyMax.Sheet.Packing.Direction
import Max.Hypotheses.PolyMax.Sheet.Packing.Distribution

/-! # A uniform packing bound including the neighbor's distance

At a fixed threshold s, split at softened distance r/(2s) from the
observation point, with r the least softened distance. At smaller radii
use compression. At larger radii every contributing label has a neighbor
within r/(6s), so the directions alone give a packing bound.
-/

namespace Max.Hypotheses.PolyMax.Sheet.Packing

open Finset

set_option autoImplicit false
noncomputable section

private def score (ρ r u v : ℝ) :=
  ρ / u * (r / u + r / v + r ^ 2 / (u * v)) / 36

private theorem score_bounds {ρ r u v : ℝ} (pr : 0 < r) (ru : r ≤ u) (rv : r ≤ v)
    (pos : 0 < ρ) (bd : ρ ≤ 2 * u) (near : u ≤ v + ρ) :
    (0 < score ρ r u v ∧ score ρ r u v ≤ 1) ∧
    ∀ s : ℝ, 0 < s → s ≤ score ρ r u v →
      (2 * s * u ≤ r → s ≤ ρ / u * (r / u)) ∧ (r < 2 * s * u → 6 * s * v ≤ r) := by
  have pu := pr.trans_le ru
  have pv := pr.trans_le rv
  have a := (div_le_one pu).mpr ru
  have b := (div_le_one pv).mpr rv
  have c : ρ / u ≤ 2 := (div_le_iff₀ pu).mpr bd
  have fourth : r ^ 2 / (u * v) ≤ r / v := by
    rw [sq, mul_div_mul_comm]
    exact mul_le_of_le_one_left (by positivity) a
  have high : score ρ r u v ≤ 1 := by
    have terms : r / u + r / v + r ^ 2 / (u * v) ≤ 3 := by linarith
    unfold score
    linarith only [mul_le_mul c terms (by positivity) (by norm_num)]
  refine ⟨⟨by unfold score; positivity, high⟩, ?_⟩
  intro s hs hit
  by_cases ge : u ≤ 4 * v
  · have h : r / v ≤ 4 * (r / u) := by
      field_simp
      linarith
    have sum : r / u + r / v + r ^ 2 / (u * v) ≤ 9 * (r / u) := by linarith
    have h₁ := mul_le_mul_of_nonneg_left sum (div_pos pos pu).le
    have h₂ := mul_le_mul_of_nonneg_right c (div_pos pr pu).le
    unfold score at hit
    have main : 2 * s ≤ r / u := by linarith only [hit, h₁, h₂]
    exact ⟨fun _ => by linarith only [hit, h₁, hs], fun gt =>
      (gt.not_ge ((le_div_iff₀ pu).mp main)).elim⟩
  have h : r / u ≤ r / v := div_le_div_of_nonneg_left pr.le pv (by linarith)
  have sum : r / u + r / v + r ^ 2 / (u * v) ≤ 3 * (r / v) := by linarith
  have h₁ := mul_le_mul c sum (by positivity) (by norm_num)
  unfold score at hit
  refine ⟨fun close => ?_, fun _ => (le_div_iff₀ pv).mp (by linarith only [hit, h₁])⟩
  have h₂ : 1 / 2 ≤ ρ / u := (le_div_iff₀ pu).mpr (by linarith)
  have h₃ := mul_le_mul_of_nonneg_right h₂ (div_pos pr pu).le
  linarith only [h₃, (le_div_iff₀ pu).mpr close]

variable {n : ℕ} {p : Fin n → Space} {x : Space} {t : ℝ}

def budget : ℝ := 36 ^ 6 * (16 * (2 * capacity))

theorem budget_pos : 0 < budget := by norm_num [budget, capacity]

/-- The neighbor can be much closer to x than the tested site is. The
bound does not require any lower bound on the spacing of the sites. -/
theorem score_total (inj : Function.Injective p) {h : Fin n → Fin n} (near : Nearest p h)
    (ht : 0 < t) {k : Fin n} (least : ∀ i, d p t x k ≤ d p t x i) :
    ∑ i ∈ univ.erase k, (‖p i - p (h i)‖ / d p t x i) ^ 6 *
      (d p t x k / d p t x i + d p t x k / d p t x (h i) +
        d p t x k ^ 2 / (d p t x i * d p t x (h i))) ^ 6 ≤ budget := by
  let A := univ.erase k
  let r := d p t x k
  let a := d p t x
  let ρ i := dist (p i) (p (h i))
  let z i := score (ρ i) r (a i) (a (h i))
  have pa (i) : 0 < a i := d_pos ht i
  have hr : 0 < r := pa k
  have pr (i) : 0 < ρ i := dist_pos.mpr (inj.ne (near.1 i).symm)
  have small (i) (hi : i ∈ A) : ρ i ≤ 2 * a i := by
    have h₁ : ρ i ≤ dist (p i) (p k) := near.2 i k (mem_erase.mp hi).1
    have h₂ : dist (p i) (p k) ≤ a i + a k :=
      (dist_triangle_left _ _ _).trans (add_le_add (d_dist ht i) (d_dist ht k))
    linarith [show a k ≤ a i from least i]
  have bounds (i) (hi : i ∈ A) := score_bounds hr (least i) (least (h i)) (pr i) (small i hi)
    (d_triangle (p := p) (x := x) ht i (h i))
  have moments : ∑ i ∈ A, z i ^ 4 ≤ 16 * (2 * capacity) := by
    refine fourth z (by have := capacity_pos; positivity) A (fun i hi => (bounds i hi).1) ?_
    intro S sub s hs us high
    let R := S.filter fun i => 2 * s * a i ≤ r
    let F := S.filter fun i => ¬ 2 * s * a i ≤ r
    have close : (R.card : ℝ) * s ^ 3 ≤ capacity := by
      refine packed R (shrink p t x r) hs us (fun i _ => shrink_le_one ht hr i) ?_
      intro i hi l _ ne
      obtain ⟨mem, le⟩ := mem_filter.mp hi
      have bd := ((bounds i (sub mem)).2 s hs (high i mem)).1 le
      have sep := shrink_sep ht hr least i l (pr i).le (near.2 i l ne) (small i (sub mem))
      linarith only [sep, bd]
    have far (i) (hi : i ∈ F) : 6 * s * a (h i) ≤ r ∧ r < 2 * s * a i := by
      obtain ⟨mem, gt⟩ := mem_filter.mp hi
      exact ⟨((bounds i (sub mem)).2 s hs (high i mem)).2 (lt_of_not_ge gt), lt_of_not_ge gt⟩
    have sep (i) (hi : i ∈ F) (l) (hl : l ∈ F) (ne : i ≠ l) (ord : a l ≤ a i) :
        s / 8 ≤ dist (direction p t x i) (direction p t x l) := by
      have tiny : 3 * a (h i) ≤ a l := by
        apply le_of_mul_le_mul_left _ hs
        linarith only [(far i hi).1, (far l hl).2]
      exact le_trans (by linarith only [us]) (direction_sep ht i l (h i) (near.2 i l ne) tiny ord)
    have outside : (F.card : ℝ) * s ^ 3 ≤ capacity := by
      refine packed F (direction p t x) hs us (fun i _ => direction_unit ht i) ?_
      intro i hi l hl ne
      rcases le_total (a l) (a i) with hle | hle
      · exact sep i hi l hl ne hle
      rw [dist_comm]
      exact sep l hl i hi ne.symm hle
    have size : R.card + F.card = S.card := card_filter_add_card_filter_not _
    rw [← size, Nat.cast_add, add_mul]
    linarith only [close, outside]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left moments (show (0 : ℝ) ≤ 36 ^ 6 by norm_num))
  rw [Finset.mul_sum]
  refine sum_le_sum fun i hi => ?_
  rw [← dist_eq_norm, ← mul_pow]
  have eq : ρ i / a i * (r / a i + r / a (h i) + r ^ 2 / (a i * a (h i))) = 36 * z i := by
    unfold z score
    ring
  change (ρ i / a i * (r / a i + r / a (h i) + r ^ 2 / (a i * a (h i)))) ^ 6 ≤ _
  rw [eq, mul_pow]
  obtain ⟨pos, unit⟩ := (bounds i hi).1
  exact mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one pos.le unit (by decide)) (by norm_num)

end
end Max.Hypotheses.PolyMax.Sheet.Packing

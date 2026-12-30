import Max.Hypotheses.PolyMax.Scratch.Diagonal.RayPairLoss

/-! # A physical counterexample to a uniform multiscale debit for small samples

With six distinct active sites and a single regular start, every level
through an arbitrary prescribed cutoff has unpaid angular mass and
weighted residual at least 1−η. The same parameters and sites work on
all levels. The array need not maximize any count and the sample is
small. The result leaves the large-sample estimate open.
-/

namespace Max.Hypotheses.PolyMax.Scratch.Diagonal.RayPairRefusal

open Electrostatics (field)
open RayPairSplit RayPairSample RayPairReach RayAtlas RayReached RayFoldLoss
open RayBiasReach RayAngle RayDirection RayPairLoss
open Set Filter Topology MeasureTheory
open scoped ENNReal

set_option autoImplicit false
noncomputable section

variable {A t u B δ η : ℝ} {K k : ℕ}

theorem precision (K : ℕ) (high : 0 < η) :
    ∃ k ≥ K, ENNReal.ofReal (1-η) ≤
      (1 - (ENNReal.ofReal ((2:ℝ)^k) ^ 2)⁻¹) * ENNReal.ofReal (1-η/2) := by
  obtain ⟨l,le⟩ := pow_unbounded_of_one_lt (2/η) (by norm_num : (1:ℝ) < 2)
  let k := max l K
  let B : ℝ := 2^k
  have one : 1 ≤ B := one_le_pow₀ (by norm_num)
  have bp : 0 < B := zero_lt_one.trans_le one
  have small : (B^2)⁻¹ ≤ η/2 := by
    rw [inv_eq_one_div,div_le_iff₀ (by positivity)]
    have bound : 2/η ≤ B^2 := (le.le.trans (pow_le_pow_right₀ (by norm_num)
      (le_max_left l K))).trans (by change B ≤ B^2; nlinarith only [one])
    linarith only [(div_le_iff₀ high).mp bound]
  have pos : 0 ≤ 1 - (B^2)⁻¹ := sub_nonneg.mpr
    (inv_le_one_of_one_le₀ (one_le_pow₀ one))
  have h : 1-η ≤ (1-(B^2)⁻¹)*(1-η/2) := by
    nlinarith only [small,mul_nonneg (inv_nonneg.mpr (sq_nonneg B)) high.le]
  refine ⟨k,le_max_right ..,?_⟩
  apply (ENNReal.ofReal_le_ofReal h).trans_eq
  rw [ENNReal.ofReal_mul pos,ENNReal.ofReal_sub _ (by positivity),ENNReal.ofReal_one,
    ENNReal.ofReal_inv_of_pos (by positivity),ENNReal.ofReal_pow bp.le]

structure Failure (A t u : ℝ) (K : ℕ) (δ η : ℝ) : Prop where
  valid : Valid A t u
  charts : Nonempty (Atlas (ends valid.sample))
  hit : ∀ a ∈ strip (η/2), ∃ x, Accessible (dir a) valid.sample x ∧
    ‖x‖ < δ ∧ ‖field (P u) (Q A t u) x‖ < δ ∧
    ∀ k ≤ K, ∀ b D, RayFoldHard.Hard (P u) (Q A t u) k b D x
  raw : ∀ k ≤ K, ∀ b D (M : Atlas (ends valid.sample)),
    ENNReal.ofReal (1-η) ≤ RaySpatial.mass (P u) (Q A t u) M (paid (P u) (Q A t u) k b D)ᶜ
  loss : ∀ k ≤ K, ∀ b D (M : Atlas (ends valid.sample)),
    ENNReal.ofReal (1-η) ≤ rest valid.sample M k b D

theorem actual (K : ℕ) (small : 0 < δ) (high : 0 < η) :
    ∀ᶠ A in atTop, ∀ᶠ t in 𝓝[>] (0:ℝ), ∀ᶠ u in 𝓝[>] (0:ℝ), Failure A t u K δ η := by
  obtain ⟨l,le,fee⟩ := precision K high
  filter_upwards [RayPairReach.actual l (2^l) small (half_pos high)] with A ha
  filter_upwards [ha] with t ht
  filter_upwards [ht] with u h
  refine ⟨h.valid,charts h.valid.inj h.valid.active 0 h.valid.sample,?_,?_,?_⟩
  · intro a ha
    obtain ⟨x,reach,tiny⟩ := h.hit a ha
    exact ⟨x,reach,tiny.2.1,tiny.2.2.1,fun _ hk b D =>
      hard h (hk.trans le) b D x tiny⟩
  · intro k hk b D M
    exact (ENNReal.ofReal_le_ofReal (by linarith only [high] : 1-η ≤ 1-η/2)).trans
      (RayPairLoss.raw (half_pos high) h (hk.trans le) b D M)
  exact fun _ hk b D M => fee.trans (weighted (half_pos high) h (hk.trans le) b D M)

theorem violation (j : ℕ) (small : 0 < δ) :
    ∀ᶠ A in atTop, ∀ᶠ t in 𝓝[>] (0:ℝ), ∀ᶠ u in 𝓝[>] (0:ℝ),
      ∃ v : Valid A t u, Nonempty (Atlas (ends v.sample)) ∧
        ∀ b D (M : Atlas (ends v.sample)), (j : ℝ≥0∞) <
          ∑ k ∈ Finset.range (4*j+1), rest v.sample M k b D := by
  filter_upwards [actual (4*j) small (show (0:ℝ) < 1/2 by norm_num)] with A ha
  filter_upwards [ha] with t ht
  filter_upwards [ht] with u h
  refine ⟨h.valid,h.charts,fun b D M => ?_⟩
  apply lt_of_lt_of_le _ (Finset.sum_le_sum (fun k hk =>
    h.loss k (Nat.le_of_lt_succ (Finset.mem_range.mp hk)) b D M))
  rw [Finset.sum_const,Finset.card_range,nsmul_eq_mul,← ENNReal.ofReal_natCast j,
    ← ENNReal.ofReal_natCast (4*j+1),← ENNReal.ofReal_mul (by positivity)]
  apply (ENNReal.ofReal_lt_ofReal_iff (by push_cast; positivity)).mpr
  push_cast
  linarith

end
end Max.Hypotheses.PolyMax.Scratch.Diagonal.RayPairRefusal

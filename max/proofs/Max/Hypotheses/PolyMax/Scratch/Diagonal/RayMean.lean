import Max.Hypotheses.PolyMax.Scratch.Diagonal.RayFoldRich

/-! # Finite multiscale comparison for a single regular sample

Fix the same reached set and the same physical array throughout.
A total residual at most K times the sample size over levels 0 through
4K leaves a level where four times the residual is at most the sample
size. Neither monotonicity of the residual nor inclusion between the
tested neighborhoods is needed.
-/

namespace Max.Hypotheses.PolyMax.Scratch.Diagonal.RayMean

open Level RayAtlas RayReached RayFoldLoss
open scoped ENNReal

set_option autoImplicit false
noncomputable section

variable {n m b K k L : ℕ} {C D : ℝ}

theorem select (R : ℕ → ℝ≥0∞)
    (h : ∑ k ∈ Finset.range (4*K+1), R k ≤ (K:ℝ≥0∞) * m) :
    ∃ k ≤ 4*K, 4 * R k ≤ m := by
  by_cases empty : m = 0
  · subst m
    have a : R 0 ≤ ∑ k ∈ Finset.range (4*K+1), R k :=
      Finset.single_le_sum (fun _ _ => bot_le) (Finset.mem_range.mpr (by omega))
    have z : R 0 = 0 := nonpos_iff_eq_zero.mp (by simpa using a.trans h)
    exact ⟨0,by omega,by simp [z]⟩
  by_contra! all
  have le : ∑ _k ∈ Finset.range (4*K+1), (m:ℝ≥0∞) ≤
      ∑ k ∈ Finset.range (4*K+1), 4 * R k :=
    Finset.sum_le_sum fun k hk => (all k (Nat.le_of_lt_succ (Finset.mem_range.mp hk))).le
  rw [Finset.sum_const,Finset.card_range,nsmul_eq_mul,← Finset.mul_sum] at le
  have bad := le.trans (mul_le_mul_right h 4)
  have nat : (4*K+1)*m ≤ 4*(K*m) := by exact_mod_cast bad
  rw [add_mul,one_mul,mul_assoc] at nat
  omega

theorem charge {r : ℝ≥0∞} (h : (m:ℝ≥0∞) ≤ n + 2 * (↑L + r))
    (low : 4*r ≤ m) : m ≤ 2*n + 4*L := by
  have hi : (2:ℝ≥0∞)*m ≤ 2*n + 4*L + m := by
    apply (mul_le_mul_right h 2).trans
    rw [show (2:ℝ≥0∞)*(n+2*((L:ℝ≥0∞)+r)) = 2*n+4*L+4*r by ring]
    exact add_le_add le_rfl low
  have nat : 2*m ≤ 2*n+4*L+m := by exact_mod_cast hi
  omega

theorem grids (le : k ≤ L) (n : ℕ) :
    RayClusterGrid.cost n k ≤ RayClusterGrid.cost n L := by
  rw [RayClusterGrid.cost,RayClusterGrid.cost]
  exact Nat.mul_le_mul (Nat.mul_le_mul_left _ (by omega))
    (Nat.pow_le_pow_right (by decide) (by omega))

theorem larger (le : k ≤ L) (n b : ℕ) : cost n k b ≤ RayFoldBuy.price n L b := by
  have g : RayClusterLine.price n k ≤ RayClusterLine.price n L :=
    Nat.mul_le_mul_right 2 (grids le n)
  have f : RayFoldZone.price n k b ≤ RayFoldZone.price n L b :=
    Nat.mul_le_mul_right 24576 (grids (by omega : k+b+1 ≤ L+b+1) n)
  have a : RayFoldBuy.base n ≤ (2^L)^2 * RayFoldBuy.base n :=
    Nat.le_mul_of_pos_left _ (by positivity)
  change RayFoldBuy.base n + RayClusterLine.price n k + RayFoldZone.price n k b ≤ _
  rw [add_comm,add_comm (RayFoldBuy.base n),← add_assoc]
  exact Nat.add_le_add (Nat.add_le_add f g) a

variable [NeZero n] {p : Fin n → Space} {q : Fin n → ℝ} {z : Fin m → Space}

def Pass (s : Sample p q 0 z) (A : Atlas (ends s)) (K b : ℕ) (D : ℝ) :=
  ∑ k ∈ Finset.range (4*K+1), rest s A k b D ≤ (K:ℝ≥0∞)*m

theorem count (hc : RayFoldPhysical.Constants C b) (hd : RayClusterModel.Constants D)
    (hp : Function.Injective p) (hq : ∀ i, q i ≠ 0) (live : (∑ i, q i) ≠ 0)
    (s : Sample p q 0 z) (A : Atlas (ends s)) (ok : Pass s A K b D)
    (le : 4*K ≤ L) : m ≤ 2*n + 4*RayFoldBuy.price n L b := by
  obtain ⟨k,hk,low⟩ := select (fun k => rest s A k b D) ok
  have h := charge (actual hc hd k hp hq live s A).2 low
  exact h.trans (Nat.add_le_add_left (Nat.mul_le_mul_left 4 (larger (hk.trans le) n b)) _)

end
end Max.Hypotheses.PolyMax.Scratch.Diagonal.RayMean

import Max.Hypotheses.PolyMax.Scratch.Diagonal.LevelEmbed

/-! # Cubic mean at one prescribed nonzero bias

All 2^n choices of signs for a single array share one remote site, one
parameter and one antipodal decomposition. The resulting mean bound is
n(9n(n−1)+16)/8 on regular inverse images, with no global regularity or
nonzero original strengths required. Zeros of the charge vector still
contribute two labels in the signing cube, as in the degree theorem.
-/

namespace Max.Hypotheses.PolyMax.Scratch.Diagonal.LevelMean

open Electrostatics Level LevelEmbed Sheet Filter Topology
set_option autoImplicit false
noncomputable section

variable {n : ℕ} {p : Fin n → Space} {q : Fin n → ℝ} {c : Space}

def count (p : Fin n → Space) (q : Fin n → ℝ) (c : Space) (s : Signs n) :=
  {x | Regular p (charges q s) c x}.ncard

theorem embed (hp : Function.Injective p) (q : Fin n → ℝ) (hc : c ≠ 0) :
    ∀ᶠ t in 𝓝[>] (0 : ℝ), Function.Injective (P p c t) ∧ 0 < Q q c t 0 ∧
      ∀ s : Signs n, count p q c s ≤
        (isolatedLocus (P p c t) (charges (Q q c t) (extend n s))).ncard := by
  have joint : ∀ᶠ t in 𝓝[>] (0 : ℝ), ∀ s : Signs n, count p q c s ≤
      (isolatedLocus (P p c t) (charges (Q q c t) (extend n s))).ncard := by
    refine eventually_all.mpr fun s => ?_
    let T := {x | Regular p (charges q s) c x}
    letI : Fintype T := (LevelEmbed.finite hp (charges q s) hc).fintype
    have array : Sample p (charges q s) c (Subtype.val : T → Space) :=
      ⟨Subtype.val_injective,fun j => j.property⟩
    filter_upwards [cost hc array] with t ht
    rw [signed,count,← Set.fintypeCard_eq_ncard]
    exact ht
  filter_upwards [parameters hp q hc,joint] with t ht all
  exact ⟨ht.1,ht.2,all⟩

theorem mean (hp : Function.Injective p) (q : Fin n → ℝ) (hc : c ≠ 0) :
    8 * (∑ s, count p q c s) ≤ 2^n * n * (9*n*(n-1)+16) := by
  obtain ⟨t,inj,live,sub⟩ := (embed hp q hc).exists
  have cap := ComplexDegree.mean inj 0 live.ne'
  rw [anchored_sum _ _ 0,← Equiv.sum_comp (extend n),pow_succ,Nat.add_sub_cancel,
    show n+1-2 = n-1 by omega] at cap
  have le := Finset.sum_le_sum (s := Finset.univ) (fun i _ => sub i)
  apply Nat.le_of_mul_le_mul_right _ (by decide : 0 < 2)
  calc
    _ ≤ 8 * ((∑ s, (isolatedLocus (P p c t)
          (charges (Q q c t) (extend n s))).ncard) * 2) := by
      rw [mul_assoc]
      exact Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ le)
    _ ≤ _ := cap.trans_eq (by ring)

theorem cubic (hp : Function.Injective p) (q : Fin n → ℝ) (hc : c ≠ 0) :
    ∑ s, count p q c s ≤ 2^n * (2*n^3) := by
  apply Nat.le_of_mul_le_mul_left _ (by decide : 0 < 8)
  apply (mean hp q hc).trans
  rw [mul_assoc (2^n),mul_left_comm 8 (2^n)]
  apply Nat.mul_le_mul_left
  cases n with
  | zero => simp
  | succ k =>
    rw [Nat.add_sub_cancel]
    nlinarith [Nat.zero_le (k^3)]

end
end Max.Hypotheses.PolyMax.Scratch.Diagonal.LevelMean

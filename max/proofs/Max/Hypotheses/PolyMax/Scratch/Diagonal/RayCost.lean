import Max.Hypotheses.PolyMax.Scratch.Diagonal.RayBad
import Max.Hypotheses.PolyMax.Scratch.Diagonal.RayRate

/-! # A necessary and sufficient residual estimate

On each integer certificate the atlas may be chosen after the sample.
Both the unpaid count and the threshold in its defining inequality may
use the same exponential allowance. The counted positions are reachable,
and each must exceed that threshold on the chart normal itself.
The remaining problem is to bound this residual.
-/

namespace Max.Hypotheses.PolyMax.Scratch.Diagonal.RayCost

open Electrostatics Level LevelRecord Challenge RayAtlas RayIntegral RayReached
open RayBad RayEstimate Filter
open scoped ENNReal
set_option autoImplicit false
noncomputable section

variable {n k h d : ℕ}

def Residual (n h k : ℕ) : Prop :=
  ∀ {m : ℕ} (C : Certificate n m), C.Valid → RegularPosition (sites C) (charges C) →
    DistinctSums h (charges C) → (∑ j, charges C j) ≠ 0 →
      ∀ {z : Fin m → Space} (s : Sample (sites C) (charges C) 0 z),
        ∃ A : Atlas (ends s),
          RayApart.charge (sites C) (charges C) (failure (sites C) (charges C) k A) ≤ k

theorem necessary (hn : 0 < n) (cap : maxCount n ≤ k) : Residual n h k := by
  intro m C _ pos _ _ z s
  obtain ⟨A⟩ := charts pos.injective pos.active ⟨0,hn⟩ s
  refine ⟨A,(RayApart.mono _ _ (subset _ _ _ A)).trans ?_⟩
  rw [RayApart.charge,angular A (sub s) RayBudget.measurable]
  exact RayRate.necessity hn cap pos.injective pos.active s A _ RayBudget.measurable
    RayBudget.unit

theorem sufficient (r : Residual n h k) : RayRate.Integer n h (k*(price n+1)) := by
  intro m C valid pos sums net z s
  obtain ⟨A,small⟩ := r C valid pos sums net s
  refine ⟨A,RayBudget.window,RayBudget.measurable,RayBudget.unit,?_⟩
  have hs := subset (sites C) (charges C) (k : ℝ) A
  have paid := RayApart.outside pos.injective pos.active (sub s) (Nat.cast_nonneg k)
    A hs (RayBad.measurable (sub s) k A) (fun j _ hx no inside =>
      by_contra fun bad => no ⟨inside,j,hx,bad⟩)
  apply paid.trans
  rw [ENNReal.ofReal_natCast,Nat.cast_mul,Nat.cast_add,Nat.cast_one,mul_add,mul_one]
  exact add_le_add le_rfl small

theorem polynomial (hn : 361 ≤ n) : price n + 1 ≤ n^11 := by
  have mono (a : ℕ) (h : a ≤ 9) := Nat.pow_le_pow_right (show 0 < n by omega) h
  have cost : RayLines.cost n ≤ 15*n^9 := by
    unfold RayLines.cost
    have h3 := mono 3 (by decide)
    have h4 := mono 4 (by decide)
    have h6 := mono 6 (by decide)
    omega
  have pay : price n ≤ 360*n^10 := by
    apply le_trans (Nat.mul_le_mul_left _ cost)
    exact le_of_eq (by ring)
  have pos : 1 ≤ n^10 := Nat.one_le_pow _ n (by omega)
  rw [show n^11 = n*n^10 by ring]
  have aux := Nat.mul_le_mul_right (n^10) hn
  omega

theorem absorb (hd : 0 < d) :
    ∀ᶠ n : ℕ in atTop, 2^(n/(2*d)) * (price n+1) ≤ 2^(n/d) := by
  filter_upwards [LevelRate.absorb (show 0 < 22*d by omega),eventually_ge_atTop 361]
    with n big hn
  have cheap : n ≤ 2^(n/(22*d)) := by omega
  have fit : n/(22*d) * 11 ≤ n/(2*d) := (Nat.le_div_iff_mul_le (by omega)).mpr (by
    rw [mul_assoc,show 11*(2*d) = 22*d by ring]
    exact Nat.div_mul_le_self _ _)
  have bound := (polynomial hn).trans (Nat.pow_le_pow_left cheap 11)
  rw [← pow_mul] at bound
  have half := bound.trans (Nat.pow_le_pow_right (by decide : 0 < 2) fit)
  apply le_trans (Nat.mul_le_mul_left _ half)
  rw [← pow_add]
  exact Nat.pow_le_pow_right (by decide) ((Nat.le_div_iff_mul_le hd).mpr (by
    rw [← mul_two,mul_assoc]
    exact Nat.div_mul_le_self _ _))

theorem equivalent (h : ℕ → ℕ) :
    Subexp maxCount ↔ RayRate.Small (fun n => Residual n (h n)) := by
  constructor
  · intro rate k hk
    filter_upwards [rate k hk,eventually_gt_atTop 0] with n cap hn
    exact necessary hn cap
  intro rate
  apply (RayRate.integer_iff h).mpr
  intro d hd
  filter_upwards [rate (2*d) (by omega),absorb hd] with n cost budget
  intro m C valid pos sums net z s
  obtain ⟨A,w,hw,unit,paid⟩ := sufficient cost C valid pos sums net s
  exact ⟨A,w,hw,unit,paid.trans (Nat.cast_le.mpr budget)⟩

end
end Max.Hypotheses.PolyMax.Scratch.Diagonal.RayCost

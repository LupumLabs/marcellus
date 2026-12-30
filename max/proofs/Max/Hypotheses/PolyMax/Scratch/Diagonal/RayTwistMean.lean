import Max.Hypotheses.PolyMax.Scratch.Diagonal.RayTwistPrice
import Max.Hypotheses.PolyMax.Scratch.Diagonal.RayTwistSample
import Max.Hypotheses.PolyMax.Scratch.Diagonal.RayMean

/-! # Finite simultaneous mean threshold at each site count

For a generic array, the inclusive window 0 through 4K passes on
every sample, atlas and support constant once K is at least twice
the one-eighth tail cutoff plus one. A nonneutral maximizing array
with this property exists for each n at least four. The growth of
the cutoff as n increases is open.
-/

namespace Max.Hypotheses.PolyMax.Scratch.Diagonal.RayTwistMean

open Level RayReached RayAtlas RayTwistTail RayTwistGlobal RayTwistPrice
open Filter Topology MeasureTheory
open scoped ENNReal

set_option autoImplicit false
noncomputable section

variable {n m L K b : ℕ}

theorem window (R : ℕ → ℝ≥0∞) (high : 2*L+1 ≤ K) (all : ∀ k, R k ≤ m)
    (low : ∀ k ≥ L, R k < 1/8) :
    ∑ k ∈ Finset.range (4*K+1), R k ≤ (K:ℝ≥0∞)*m := by
  by_cases hm : m = 0
  · have gone (k) := nonpos_iff_eq_zero.mp (by simpa [hm] using all k : R k ≤ 0)
    simp [gone]
  have early : ∑ k ∈ Finset.range L, R k ≤ (L:ℝ≥0∞)*m := by
    simpa only [Finset.sum_const,Finset.card_range,nsmul_eq_mul] using
      Finset.sum_le_sum (fun k (_ : k ∈ Finset.range L) => all k)
  have late : 8 * ∑ k ∈ Finset.Ico L (4*K+1), R k ≤ ((4*K+1:ℕ):ℝ≥0∞)*m := by
    rw [Finset.mul_sum]
    have small (k) (h : k ∈ Finset.Ico L (4*K+1)) : 8*R k ≤ m :=
      (ENNReal.mul_lt_of_lt_div' (low k (Finset.mem_Ico.mp h).1)).le.trans
        (by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hm)
    apply (Finset.sum_le_sum small).trans
    rw [Finset.sum_const,Nat.card_Ico,nsmul_eq_mul]
    exact mul_le_mul_left (Nat.cast_le.mpr (Nat.sub_le ..)) _
  rw [← Finset.sum_range_add_sum_Ico R (by omega : L ≤ 4*K+1)]
  apply (ENNReal.mul_le_mul_iff_right (by norm_num : (8:ℝ≥0∞) ≠ 0) (by norm_num)).mp
  rw [mul_add]
  apply (add_le_add (mul_le_mul_right early 8) late).trans
  rw [← mul_assoc,← add_mul,← mul_assoc]
  exact mul_le_mul_left (by exact_mod_cast (by omega : 8*L+(4*K+1) ≤ 8*K)) _

variable [NeZero n] {p : Fin n → Space} {q : Fin n → ℝ} {z : Fin m → Space}

theorem pass (hp : Function.Injective p) (hq : ∀ i, q i ≠ 0)
    (low : remainder p q b L (1/8)) (high : 2*L+1 ≤ K)
    (s : Sample p q 0 z) (A : Atlas (ends s)) (D : ℝ) : RayMean.Pass s A K b D := by
  have total : RaySpatial.mass p q A Set.univ ≤ m := by
    rw [RaySpatial.apply A (sub s) MeasurableSet.univ,Set.inter_univ,RayApart.charge,
      RayIntegral.angular A (sub s) RayBudget.measurable]
    exact (RayFinite.actual hp hq 0 s A).1
  exact window _ high
    (fun k => (outside s A k b D).trans ((measure_mono (Set.subset_univ _)).trans total))
    fun k le => lt_of_le_of_lt
      ((outside s A k b D).trans (measure_mono (contains le))) (low _ _ s A)

theorem maximum (hn : 4 ≤ n) (b : ℕ) :
    ∃ a : Challenge.Path.P n, ∃ z : Fin (Challenge.maxCount n) → Space,
      RayTwistDense.Ready a ∧ (∑ i, a.2 i) ≠ 0 ∧
        ∃ s : Sample a.1 a.2 0 z, ∀ᶠ K in atTop, ∀ A : Atlas (ends s),
          ∀ D, RayMean.Pass s A K b D := by
  obtain ⟨a,z,h,nz,s⟩ := RayTwistSample.maximum hn
  obtain ⟨L,good⟩ := (small h.regular h.data.inj h.data.active b
    (show (0:ℝ≥0∞) < 1/8 by norm_num)).exists
  exact ⟨a,z,h,nz,s,(eventually_ge_atTop (2*L+1)).mono fun _ high =>
    pass h.data.inj h.data.active good high s⟩

end
end Max.Hypotheses.PolyMax.Scratch.Diagonal.RayTwistMean

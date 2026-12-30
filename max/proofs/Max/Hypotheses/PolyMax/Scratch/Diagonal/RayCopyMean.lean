import Max.Hypotheses.PolyMax.Scratch.Diagonal.RayCopyRecord
import Max.Hypotheses.PolyMax.Scratch.Diagonal.RayMean

/-! # An obstruction to extending the mean estimate to strict records

For each prescribed finite scale window the old maximum plus one is
attained on a prepared strict record. Every atlas on the whole new
unbiased fiber sees the same obstruction. Above an explicit polynomial
threshold, the multiscale estimate fails on that record for any choice
of constants. The threshold is conditional and these records need not
realize the maximum at their own number of sites.
-/

namespace Max.Hypotheses.PolyMax.Scratch.Diagonal.RayCopyMean

open Level LevelPeak Challenge RayCopyCover RayCopyArea RayCopyRecord RayFoldLoss
open RayReached RayAtlas RayClusterLoss RayMean Set MeasureTheory
open scoped ENNReal

set_option autoImplicit false
noncomputable section

variable {n m r L K : ℕ} {p : Fin (n+1) → Space} {q : Fin (n+1) → ℝ}
  {w : Fin r → Space} {j : Fin n} {δ τ : ℝ}

def threshold (n : ℕ) := 2*n + 4*RayFoldBuy.base (n+1) + 1

theorem each (hp : Function.Injective p) (hq : ∀ i, q i ≠ 0) (net : (∑ i, q i) ≠ 0)
    (h : Loaded m L p q directions) (e : Exact p q 0 w) (A : Atlas (ends e.toSample))
    {k : ℕ} (le : k ≤ L) (b : ℕ) (D : ℝ) :
    (m : ℝ≥0∞) ≤ n + 2 * (RayFoldBuy.base (n+1) + rest e.toSample A k b D) := by
  have sub : common p q L ⊆ (paid p q k b D)ᶜ := fun _ hx => hx k le b D
  exact (weighted hp hq net h e A).trans (add_le_add le_rfl (mul_le_mul_right
    (add_le_add le_rfl (lintegral_mono_set sub)) 2))

theorem cost_of_pass (hp : Function.Injective p) (hq : ∀ i, q i ≠ 0) (net : (∑ i, q i) ≠ 0)
    (h : Loaded m L p q directions) (e : Exact p q 0 w) (A : Atlas (ends e.toSample))
    (le : 4*K ≤ L) {b : ℕ} {D : ℝ} (pay : Pass e.toSample A K b D) :
    2*m ≤ 2*n + 4*RayFoldBuy.base (n+1) + r := by
  obtain ⟨k,hk,low⟩ := select (fun k => rest e.toSample A k b D) pay
  have cmp := each hp hq net h e A (hk.trans le) b D
  have hi : (2:ℝ≥0∞)*m ≤ 2*n + 4*RayFoldBuy.base (n+1) + r := by
    apply (mul_le_mul_right cmp 2).trans
    rw [show (2:ℝ≥0∞)*(n+2*((RayFoldBuy.base (n+1):ℝ≥0∞)+rest e.toSample A k b D)) =
      2*n+4*RayFoldBuy.base (n+1)+4*rest e.toSample A k b D by ring]
    exact add_le_add le_rfl low
  exact_mod_cast hi

theorem obstruction (h : Stock m L δ τ j p q) (high : threshold n < m)
    {w : Fin (m+1) → Space} (e : Exact p q 0 w) (A : Atlas (ends e.toSample))
    (le : 4*K ≤ L) (b : ℕ) (D : ℝ) : ¬ Pass e.toSample A K b D := by
  intro pay
  have small := cost_of_pass h.data.inj h.data.active h.net h.cover e A le pay
  unfold threshold at high
  omega

theorem record (hn : 3 ≤ n) (j : Fin n) (K : ℕ) (ang : 0 < δ) (low : 0 < τ) :
    ∃ (a : Fin (n+1) → Space) (r : Fin (n+1) → ℝ),
      Stock (maxCount n) (4*K) δ τ j a r ∧
      ∃ w : Fin (maxCount n + 1) → Space, ∃ e : Exact a r 0 w,
        Nonempty (Atlas (ends e.toSample)) ∧
        ∀ A : Atlas (ends e.toSample), ∀ b D, Pass e.toSample A K b D →
          maxCount n ≤ threshold n := by
  obtain ⟨a,r,h⟩ := RayCopyRecord.record hn j (4*K) ang low
  obtain ⟨w,all⟩ := h.inventory
  have e := RayCopyHook.of_inventory all
  exact ⟨a,r,h,w,e,charts h.data.inj h.data.active 0 e.toSample,
    fun A b D pay => le_of_not_gt fun gt => obstruction h gt e A le_rfl b D pay⟩

end
end Max.Hypotheses.PolyMax.Scratch.Diagonal.RayCopyMean

import Max.Hypotheses.PolyMax.Scratch.Diagonal.RayShiftWeak
import Max.Hypotheses.PolyMax.Scratch.Diagonal.JointWeak

/-! # The same refusal at the rational normalizer

The comparison price 250 is uniform across nearest-site ties.
Every fitted cone satisfies all the weakness inequalities at every initial
equilibrium. Any valid floor for the same array must be smaller.
This leaves the array-dependent choice of a positive floor intact.
-/

namespace Max.Hypotheses.PolyMax.Scratch.Diagonal.RayShiftWeakThreshold

open Electrostatics RayRationalFrame RayShiftWeakRows RayShiftWeak
open JointWeak JointWeakFloor Resolution.SplitScale
open Conditioned (slope)
set_option autoImplicit false
noncomputable section

variable {n : ℕ} [NeZero n] {p : Fin n → Space} {q : Fin n → ℝ} {x : Space}
  {ε τ : ℝ}

def All (p : Fin n → Space) (q : Fin n → ℝ) (ε : ℝ) (x : Space) :=
  ∀ f, Fits p f x →
    (∀ k, |RaySeriesFrame.moment p q f k x| < ε * RayRationalField.normalizer p q f x) ∧
    (∀ β, RayShiftFrame.Small β → ∀ r,
      |RayShiftPivot.entry p q f β r x| < ε * RayRationalField.normalizer p q f x)

theorem every (he : 0 < ε) (small : Tiny p q x (ε/250 * (gap p x * slope p q x))) :
    All p q ε x := by
  intro f fit
  have h := mul_le_mul_of_nonneg_left (lower q fit) (div_nonneg he.le (by norm_num : (0:ℝ) ≤ 250))
  rw [← mul_assoc _ (250:ℝ),div_mul_cancel₀ _ (by norm_num : (250:ℝ) ≠ 0)] at h
  exact ⟨fun k => (small.plain f fit k).trans_le h,
    fun β sm k => (small.shifted f fit β sm k).trans_le h⟩

omit [NeZero n] in
theorem dim (h : All p q ε x) (root : Equilibrium p q x) (d : ℕ)
    {f : Chart n} (fit : Fits p f x) : Dim p q ε d f x := by
  refine ⟨fit,fun j k => ?_⟩
  rw [threshold,root.2,PiLp.zero_apply,mul_zero,add_zero]
  exact ((h f fit).2 _ (RayShiftGrid.small j) k).le

theorem initial (h : All p q ε x) (root : Equilibrium p q x) (d : ℕ) :
    x ∈ weak p q ε d := by
  obtain ⟨f,fit⟩ := RayRationalFrame.select root.1
  exact ⟨f,dim h root d fit⟩

theorem smaller (h : All p q ε x) (root : Equilibrium p q x) (floor : Floor p q τ) :
    2 * τ < ε := by
  obtain ⟨f,fit⟩ := RayRationalFrame.select root.1
  obtain ⟨a,ready,rfl,_,lo⟩ := JointWeakFloor.select floor fit
  rw [RayShiftPivot.max_eq ready] at lo
  have hi := (h _ fit).2 _ (RayShiftGrid.small a.2.1) a.2.2.1
  have nn : 0 ≤ RayRationalField.normalizer p q a.1 x :=
    Finset.sum_nonneg fun i _ => RayRationalField.nn q fit.pos i
  exact lt_of_mul_lt_mul_right (lo.trans_lt hi) nn

end
end Max.Hypotheses.PolyMax.Scratch.Diagonal.RayShiftWeakThreshold

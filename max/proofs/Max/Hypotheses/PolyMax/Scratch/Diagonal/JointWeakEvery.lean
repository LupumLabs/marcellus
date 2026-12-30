import Max.Hypotheses.PolyMax.Scratch.Diagonal.JointWeakDebit
import Max.Hypotheses.PolyMax.Scratch.Diagonal.RayShiftCross

/-! # A crossing obstruction at every positive tolerance

A floor can always be reduced before testing a well-conditioned row.
The reached weak set only grows with the tolerance. Thus if the
precision requirement is too high relative to the starting derivative,
the same row must be lost either before or after leaving the start.
-/
namespace Max.Hypotheses.PolyMax.Scratch.Diagonal.JointWeakEvery

open Electrostatics RaySurface RayTrace RayAngle Resolution.SplitScale JointWeak JointWeakFloor
open JointWeakDebit JointWeakEntry Set MeasureTheory
open scoped ENNReal Classical

set_option autoImplicit false
noncomputable section

variable {n d L J : ℕ} [NeZero n] {p : Fin n → Space} {q : Fin n → ℝ}
  {τ σ : ℝ} {x : Space} {T : Finset Space} {a : Plane}

theorem smaller (h : Floor p q τ) (pos : 0 < σ) (le : σ ≤ τ) : Floor p q σ := by
  refine ⟨pos,h.live,fun k y hk choice => ?_⟩
  have gp := (RayShiftTransport.nearest_eq hk.cone).trans_gt
    (RayShiftNodes.rpos hk.cone k.1.1)
  have nn : 0 ≤ Conditioned.slope p q y := Finset.sum_nonneg fun _ _ => by positivity
  exact le_trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left le (by norm_num : (0:ℝ) ≤ 2)) (mul_nonneg gp.le nn))
    (h.bound _ _ hk choice)

omit [NeZero n] in
theorem mono (p : Fin n → Space) (q : Fin n → ℝ) (d : ℕ) (le : τ ≤ σ) :
    weak p q τ d ⊆ weak p q σ d := by
  rintro y ⟨f,fit,h⟩
  have nn : 0 ≤ RayRationalField.normalizer p q f y :=
    Finset.sum_nonneg fun j _ => RayRationalField.nn q fit.pos j
  exact ⟨f,fit,fun j r => (h j r).trans
    (add_le_add_left (mul_le_mul_of_nonneg_right le nn) _)⟩

omit [NeZero n] in
theorem bigger (p : Fin n → Space) (q : Fin n → ℝ) (d : ℕ) (x : Space) (le : τ ≤ σ) :
    exposed p q τ d x ⊆ exposed p q σ d x := by
  rintro a ⟨sq,c,cp,ea,u,y,hit,loss⟩
  exact ⟨sq,c,cp,ea,u,y,hit,mono p q d le loss⟩

theorem entire (floor : Floor p q τ) (sp : 0 < σ) (root : Nondegenerate p q x)
    (g : Gain p q x J) (hd : 2*J+32 ≤ d) : exposed p q σ d x = RayBudget.square := by
  have h := RayShiftCross.entire (smaller floor (lt_min floor.pos sp) (min_le_left ..))
    root g hd
  exact Subset.antisymm (fun _ ha => ha.1) (h ▸ bigger p q d x (min_le_right τ σ))

theorem first (start : x ∉ weak p q σ d) (ha : a ∈ exposed p q σ d x) :
    ∃ c : Space, 0 < c 0 ∧ angle c = a ∧
      ∃ v y, 0 < v ∧ (v,y) ∈ route p q x c ∧ y ∈ weak p q σ d ∧
        Level.Regular p q (field p q y) y ∧ 0 < field p q y 0 ∧
        (∀ t < v, ∀ w, (t,w) ∈ route p q x c → w ∉ weak p q σ d) ∧
        ∀ f, Dim p q σ d f y → ∃ i,
          JointWallArea.Live p q (JointWeakWall.wall p q σ d f i) ∧
          JointWall.value p q (JointWeakWall.wall p q σ d f i) y = 0 := by
  obtain ⟨_,c,cp,ea,u,z,path,dim⟩ := ha
  obtain ⟨v,y,vp,_,hit,bad,early,test⟩ := JointWeakFirst.first start path dim
  have reg := FlowCrossing.regular hit
  refine ⟨c,cp,ea,v,y,vp,hit,bad,⟨reg.off,rfl,reg.bij⟩,?_,early,test⟩
  rw [FlowLift.signed hit,PiLp.smul_apply,smul_eq_mul]
  exact mul_pos (show 0 < (v:ℝ) from vp) cp

theorem unit : volume RayBudget.square = 1 := by
  simpa only [RayBudget.window,lintegral_indicator_one
    (show MeasurableSet RayBudget.square from measurableSet_Ioo.prod measurableSet_Ioo)]
    using RayBudget.unit

theorem removed (floor : Floor p q τ) (sp : 0 < σ) (root : Nondegenerate p q x)
    (g : Gain p q x J) (hd : 2*J+32 ≤ d) (hl : 0 < L) :
    ¬safe p q σ d L x := by
  unfold safe
  rw [entire floor sp root g hd,unit,mul_one]
  exact (one_lt_pow₀ (by norm_num : (1:ℝ≥0∞) < 2) hl.ne').not_ge

end
end Max.Hypotheses.PolyMax.Scratch.Diagonal.JointWeakEvery

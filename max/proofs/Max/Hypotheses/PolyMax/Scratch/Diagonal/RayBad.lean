import Max.Hypotheses.PolyMax.Scratch.Diagonal.RayApart
import Max.Hypotheses.PolyMax.Scratch.Diagonal.RayFinite

/-! # Borel residual for the actual tangent covectors

Keep only points in the angular window at which payment fails for the
chosen sheet normal. The direction count on this residual set gives
a two-sided estimate for every finite sample of regular equilibria.
-/

namespace Max.Hypotheses.PolyMax.Scratch.Diagonal.RayBad

open Electrostatics Level RaySurface RayAtlas RayIntegral RayVolume RayAngle RayControl
open RayEstimate RayBudget RayApart RayReached
open Set MeasureTheory
open scoped ENNReal
set_option autoImplicit false
noncomputable section

variable {n m : ℕ} {p : Fin n → Space} {q : Fin n → ℝ} {z : Fin m → Space}
  {B : ℝ} {S : Set Space} {x : Space}

def failure (p : Fin n → Space) (q : Fin n → ℝ) (B : ℝ) (A : Atlas S) :=
  {x | bearing p q x ∈ square ∧ ∃ j, x ∈ A.piece j ∧
    ¬ Pays p q x B (tangent (A.param j) (A.proj j x))}

theorem subset (p : Fin n → Space) (q : Fin n → ℝ) (B : ℝ) (A : Atlas S) :
    failure p q B A ⊆ S := by
  rintro y ⟨_,j,hj,_⟩
  exact A.sub j hj

def bill (p : Fin n → Space) (B : ℝ) (A : Atlas S) (j : ℕ) (x : Space) :=
  B * ∑ i, |tangent (A.param j) (A.proj j x) (x-p i) / dist x (p i)^3|

def due (p : Fin n → Space) (q : Fin n → ℝ) (A : Atlas S) (j : ℕ) (x : Space) :=
  |(fderiv ℝ (bearing p q ∘ A.param j) (A.proj j x)).det|

theorem bill_measurable (p : Fin n → Space) (B : ℝ) (A : Atlas S) (j : ℕ) :
    Measurable (bill p B A j) := by
  have d (v : Plane) : Measurable (fun x => fderiv ℝ (A.param j) (A.proj j x) v) :=
    (ContinuousLinearMap.apply ℝ Space v).continuous.measurable.comp
      ((measurable_fderiv ℝ _).comp (A.proj j).continuous.measurable)
  change Measurable (fun x => B * ∑ i, |triple (x-p i)
    (fderiv ℝ (A.param j) (A.proj j x) fst) (fderiv ℝ (A.param j) (A.proj j x) snd) /
      dist x (p i)^3|)
  unfold triple
  fun_prop

theorem due_measurable (p : Fin n → Space) (q : Fin n → ℝ) (A : Atlas S) (j : ℕ) :
    Measurable (due p q A j) := by
  have h : Measurable (fun y => (fderiv ℝ (bearing p q ∘ A.param j) y).det) :=
    ContinuousLinearMap.continuous_det.measurable.comp (measurable_fderiv ℝ _)
  unfold due
  simpa only [Real.norm_eq_abs,Function.comp_apply] using
    (h.comp (A.proj j).continuous.measurable).norm

theorem measurable (sub : S ⊆ Domain p q) (B : ℝ) (A : Atlas S) :
    MeasurableSet (failure p q B A) := by
  have hb : Measurable (bearing p q) := by
    have hf := field_measurable p q
    unfold bearing angle
    fun_prop
  have eq : failure p q B A = bearing p q ⁻¹' square ∩
      ⋃ j, A.piece j ∩ {x | bill p B A j x < due p q A j x} := by
    ext x
    simp only [failure,mem_setOf_eq,mem_inter_iff,mem_preimage,mem_iUnion]
    refine and_congr Iff.rfl (exists_congr fun j => and_congr_right fun hx => ?_)
    have h : A.param j (A.proj j x) ∈ Domain p q := by
      rw [(A.charts j).inverse x hx]
      exact sub (A.sub j hx)
    rw [due,determinant h ((A.charts j).smooth x hx),(A.charts j).inverse x hx,
      ← not_le,bill,Pays]
  rw [eq]
  exact ((measurableSet_Ioo.prod measurableSet_Ioo).preimage hb).inter
    (MeasurableSet.iUnion fun j => (A.measurable j).inter
      (measurableSet_lt (bill_measurable ..) (due_measurable ..)))

theorem actual (hp : Function.Injective p) (hq : ∀ i, q i ≠ 0) (i : Fin n) (b : 0 ≤ B)
    (s : Sample p q 0 z) (A : Atlas (ends s)) :
    RayApart.charge p q (failure p q B A) ≤ m ∧
      (m : ℝ≥0∞) ≤ n + 2 * (ENNReal.ofReal B * price n +
        RayApart.charge p q (failure p q B A)) := by
  obtain ⟨upper,lower⟩ := RayFinite.actual hp hq i s A
  have hs := subset p q B A
  constructor
  · apply le_trans (RayApart.mono p q hs)
    rwa [RayApart.charge,angular A (sub s) RayBudget.measurable]
  apply lower.trans
  exact add_le_add le_rfl (mul_le_mul_right
    (outside hp hq (sub s) b A hs (measurable (sub s) B A) fun j _ hx no inside =>
      by_contra fun bad => no ⟨inside,j,hx,bad⟩) 2)

end
end Max.Hypotheses.PolyMax.Scratch.Diagonal.RayBad

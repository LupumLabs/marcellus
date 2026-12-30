import Max.Hypotheses.PolyMax.Scratch.Diagonal.RayControl

/-! # Absolute directional area on controlled chart normals

The normal inequality is required almost everywhere on each parameter
set and only over the open unit square of directions. The cost sums
over sources and the three projections. It has no chart-count factor.
-/

namespace Max.Hypotheses.PolyMax.Scratch.Diagonal.RayEstimate

open RaySurface RayAtlas RayIntegral RayPanels RayArea RayBudget RayControl
open Set MeasureTheory
open scoped ENNReal
set_option autoImplicit false
noncomputable section

variable {n : ℕ} {p : Fin n → Space} {q : Fin n → ℝ} {B : ℝ} {S : Set Space}

theorem measurable_density (F : Plane → Plane) : Measurable (density F) := by
  have h : Measurable (fun y => (fderiv ℝ F y).det) :=
    ContinuousLinearMap.continuous_det.measurable.comp (measurable_fderiv ℝ F)
  unfold density
  simpa only [Real.norm_eq_abs] using h.norm.ennreal_ofReal

def projected (p : Fin n → Space) (B : ℝ) (f : Plane → Space) (a : Plane) :=
  ENNReal.ofReal B * ∑ i, density (eye p i ∘ f) a

theorem measurable_projected (p : Fin n → Space) (B : ℝ) (f : Plane → Space) :
    Measurable (projected p B f) :=
  measurable_const.mul (Finset.measurable_fun_sum _ fun _ _ => measurable_density _)

theorem exchange {ι : Type} [Fintype ι] (F : ℕ → ι → ℝ≥0∞) :
    ∑' j, ∑ i, F j i = ∑ i, ∑' j, F j i := by
  have e := ENNReal.tsum_comm (f := F)
  simpa only [tsum_fintype] using e

theorem account (p : Fin n → Space) (B : ℝ) (A : Atlas S) :
    ∑' j, ∫⁻ y in params A j, projected p B (A.param j) y =
      ENNReal.ofReal B * ∑ i, area A (eye p i) 1 := by
  simp only [projected,area,Pi.one_apply,mul_one]
  simp_rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
    lintegral_finsetSum _ (fun _ _ => measurable_density _)]
  rw [ENNReal.tsum_mul_left,exchange]

def price (n : ℕ) := 24*n*RayLines.cost n

theorem pay (hp : Function.Injective p) (hq : ∀ i, q i ≠ 0) (sub : S ⊆ Domain p q)
    (B : ℝ) (A : Atlas S) :
    ∑' j, ∫⁻ y in params A j, projected p B (A.param j) y ≤
      ENNReal.ofReal B * price n := by
  rw [account]
  apply mul_le_mul_right
  apply le_trans (Finset.sum_le_sum fun i _ =>
    RayLines.radial hp hq i.1 (fun _ hx => (sub hx).1) A i.2)
  simp only [Finset.sum_const,Finset.card_univ,Index,Fintype.card_prod,Fintype.card_fin,
    nsmul_eq_mul,price]
  push_cast
  exact le_of_eq (by ring)

def Controlled (p : Fin n → Space) (q : Fin n → ℝ) (B : ℝ) (A : Atlas S) :=
  ∀ j, ∀ᵐ y ∂volume.restrict (params A j), bearing p q (A.param j y) ∈ square →
    Pays p q (A.param j y) B (tangent (A.param j) y)

theorem area_le (hp : Function.Injective p) (hq : ∀ i, q i ≠ 0) (sub : S ⊆ Domain p q)
    (b : 0 ≤ B) (A : Atlas S) (h : Controlled p q B A) :
    area A (bearing p q) window ≤ ENNReal.ofReal B * price n := by
  apply le_trans _ (pay hp hq sub B A)
  apply ENNReal.tsum_le_tsum
  intro j
  apply lintegral_mono_ae
  filter_upwards [ae_restrict_mem (A.image j),h j] with y hy good
  have r := represented A j y hy
  exact estimate (sub (A.sub j r.1)) r.2.2 b good

end
end Max.Hypotheses.PolyMax.Scratch.Diagonal.RayEstimate

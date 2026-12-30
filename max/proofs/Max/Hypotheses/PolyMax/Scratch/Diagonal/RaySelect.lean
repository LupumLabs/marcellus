import Max.Hypotheses.PolyMax.Scratch.Diagonal.RayPencil

/-! # Paying for the directional Jacobian by one ratio pair per point

The paying pair may depend on the point, with no continuity or
measurability requirement on the choice. Each probe is integrated
only where both denominators are nonzero and both readings are in
the closed unit interval around zero.
-/

namespace Max.Hypotheses.PolyMax.Scratch.Diagonal.RaySelect

open RaySurface RayAtlas RayIntegral RayPanels RayArea RayBudget RayRatio
open Set MeasureTheory
open scoped ENNReal
set_option autoImplicit false
noncomputable section

variable {ι : Type} [Fintype ι] {n : ℕ} {p : Fin n → Space} {q : Fin n → ℝ}
  {S : Set Space} {B : ℝ} {A : Atlas S} {f : Plane → Space} {y : Plane} {j : ℕ}

def restrict (A : Atlas S) (R : Test) : Atlas (S ∩ {x | Legal R x}) :=
  trim A inter_subset_left ((show MeasurableSet S from
    A.cover ▸ MeasurableSet.iUnion A.measurable).inter (measurable_legal R))

def fee (A : Atlas S) (R : Test) (j : ℕ) : Plane → ℝ≥0∞ :=
  (params (restrict A R) j).indicator (density (probe R ∘ A.param j))

theorem measurable_fee (A : Atlas S) (R : Test) (j : ℕ) : Measurable (fee A R j) :=
  (RayEstimate.measurable_density _).indicator ((restrict A R).image j)

theorem account (A : Atlas S) (R : Test) :
    ∑' j, ∫⁻ y in params A j, fee A R j y = area (restrict A R) (probe R) 1 := by
  apply tsum_congr
  intro j
  have sub : params (restrict A R) j ⊆ params A j := image_mono inter_subset_left
  have md : MeasurableSet (params (restrict A R) j) := (restrict A R).image j
  rw [fee,setLIntegral_indicator md,inter_eq_left.mpr sub]
  simp only [Pi.one_apply,mul_one]
  rfl

def Pays (T : ι → Test) (B : ℝ) (p : Fin n → Space) (q : Fin n → ℝ)
    (f : Plane → Space) (y : Plane) :=
  ∃ i, Legal (T i) (f y) ∧ |(fderiv ℝ (bearing p q ∘ f) y).det| ≤
    B * |(fderiv ℝ (probe (T i) ∘ f) y).det|

theorem bound (T : ι → Test) (b : 0 ≤ B) (hy : y ∈ params A j)
    (pay : bearing p q (A.param j y) ∈ square → Pays T B p q (A.param j) y) :
    density (bearing p q ∘ A.param j) y * window (bearing p q (A.param j y)) ≤
      ENNReal.ofReal B * ∑ i, fee A (T i) j y := by
  unfold window
  by_cases inside : bearing p q (A.param j y) ∈ square
  · obtain ⟨i,ok,h⟩ := pay inside
    have data := represented A j y hy
    have mem : y ∈ params (restrict A (T i)) j :=
      ⟨_,⟨data.1,A.sub j data.1,ok⟩,data.2.1⟩
    rw [indicator_of_mem inside,Pi.one_apply,mul_one]
    apply le_trans _ (mul_le_mul_right (Finset.single_le_sum (f := fun i => fee A (T i) j y)
      (fun _ _ => bot_le) (Finset.mem_univ i)) _)
    rw [fee,indicator_of_mem mem,density,density,← ENNReal.ofReal_mul b]
    exact ENNReal.ofReal_le_ofReal h
  simp [inside]

theorem area_le (hp : Function.Injective p) (hq : ∀ i, q i ≠ 0) (mass : (∑ i, q i) ≠ 0)
    (sub : S ⊆ Domain p q) (T : ι → Test) (b : 0 ≤ B) (A : Atlas S)
    (pay : ∀ j, ∀ y ∈ params A j, bearing p q (A.param j y) ∈ square →
      Pays T B p q (A.param j) y) :
    area A (bearing p q) window ≤ ENNReal.ofReal B * (Fintype.card ι * (4 * RayLines.cost n)) := by
  apply le_trans (b := ∑' j, ∫⁻ y in params A j, ENNReal.ofReal B * ∑ i, fee A (T i) j y)
  · exact ENNReal.tsum_le_tsum fun j =>
      setLIntegral_mono' (A.image j) fun y hy => bound T b hy (pay j y hy)
  simp_rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
    lintegral_finsetSum _ (fun _ _ => measurable_fee ..)]
  rw [ENNReal.tsum_mul_left,RayEstimate.exchange]
  apply mul_le_mul_right
  simp_rw [account]
  apply le_trans (Finset.sum_le_sum fun i _ => RayPencil.estimate hp hq mass
    (fun _ hx => (sub hx.1).1) (fun _ hx => hx.2) (restrict A (T i)))
  simp

end
end Max.Hypotheses.PolyMax.Scratch.Diagonal.RaySelect

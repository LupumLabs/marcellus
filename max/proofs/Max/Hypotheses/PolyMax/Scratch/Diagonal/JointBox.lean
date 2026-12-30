import Max.Hypotheses.PolyMax.Scratch.Diagonal.JointLimited
import Max.Hypotheses.PolyMax.Scratch.Diagonal.RayApart

/-! # Integrating many tests on different parts of the critical locus

Each reading is charged only where both denominators are legal and
its image lies in the bounded square. An observer may use any subset
of the fixed menu at each point. Only the menu has a cost.
-/
namespace Max.Hypotheses.PolyMax.Scratch.Diagonal.JointBox

open RaySurface RayAtlas RayIntegral RayPanels RayArea RayBudget JointProbe JointProbeRank
open Set MeasureTheory JointLimited
open scoped ENNReal

set_option autoImplicit false
noncomputable section

variable {ι : Type} [Fintype ι] {n N d : ℕ} {p : Fin n → Space} {q : Fin n → ℝ}
  {S : Set Space} {B : ℝ} {A : Atlas S} {f : Plane → Space} {y : Plane} {j : ℕ}
  {R : JointProbeRank.Pair}

def box : Set Plane := Icc (-2:ℝ) 2 ×ˢ Icc (-2:ℝ) 2

theorem closed : IsClosed box := isClosed_Icc.prod isClosed_Icc

def Visible (R : JointProbeRank.Pair) (x : Space) := Legal R x ∧ probe R x ∈ box

theorem measured (R : JointProbeRank.Pair) : MeasurableSet {x | Visible R x} := by
  have c : Measurable (probe R) := by
    have m (P : JointProbe.Quotient) := (JointProbe.continuous P.num).measurable.div
      (JointProbe.continuous P.den).measurable
    exact (m R.1).prodMk (m R.2)
  exact (legal_open R).measurableSet.inter (c closed.measurableSet)

def restrict (A : Atlas S) (R : JointProbeRank.Pair) : Atlas (S ∩ {x | Visible R x}) :=
  trim A inter_subset_left ((show MeasurableSet S from
    A.cover ▸ MeasurableSet.iUnion A.measurable).inter (measured R))

def fee (A : Atlas S) (R : JointProbeRank.Pair) (j : ℕ) : Plane → ℝ≥0∞ :=
  (params (restrict A R) j).indicator (density (probe R ∘ A.param j))

theorem measurable_fee (A : Atlas S) (R : JointProbeRank.Pair) (j : ℕ) :
    Measurable (fee A R j) :=
  (RayEstimate.measurable_density _).indicator ((restrict A R).image j)

theorem exact_fee (hy : y ∈ params A j) (h : Visible R (A.param j y)) :
    fee A R j y = density (probe R ∘ A.param j) y := by
  have z := represented A j y hy
  have mem : y ∈ params (restrict A R) j := ⟨_,⟨z.1,A.sub j z.1,h⟩,z.2.1⟩
  exact indicator_of_mem mem _

theorem account (A : Atlas S) (R : JointProbeRank.Pair) :
    ∑' j, ∫⁻ y in params A j, fee A R j y =
      area (restrict A R) (probe R) (box.indicator 1) := by
  apply tsum_congr
  intro j
  let C := restrict A R
  have sub : params C j ⊆ params A j := image_mono inter_subset_left
  have md : MeasurableSet (params C j) := C.image j
  rw [fee,setLIntegral_indicator md,inter_eq_left.mpr sub]
  refine setLIntegral_congr_fun md fun y hy => ?_
  have h := C.sub j (represented C j y hy).1
  rw [indicator_of_mem h.2.2,Pi.one_apply,mul_one]
  rfl

theorem price (h : Limited S N d)
    (A : Atlas S) (low : Budget R d) :
    ∑' j, ∫⁻ y in params A j, fee A R j y ≤ JointCritical.price N d * 16 := by
  rw [account]
  have cap : volume box = 16 := by
    rw [box,Measure.volume_eq_prod,Measure.prod_prod,Real.volume_Icc]
    norm_num
  rw [← cap]
  exact JointLimited.window h low (fun _ h => ⟨h.1,h.2.1⟩) (restrict A R)
    closed.measurableSet

theorem menu (h : Limited S N d) (sub : S ⊆ Above p q)
    (A : Atlas S) (T : ι → JointProbeRank.Pair)
    (low : ∀ i, Budget (T i) d)
    (pay : ∀ j, ∀ y ∈ params A j, bearing p q (A.param j y) ∈ square →
      density (bearing p q ∘ A.param j) y ≤ ENNReal.ofReal B * ∑ i, fee A (T i) j y) :
    RayApart.charge p q S ≤
      ENNReal.ofReal B * (Fintype.card ι * (JointCritical.price N d * 16)) := by
  rw [RayApart.charge,formula A (fun _ e => positive (sub e)) RayBudget.measurable]
  apply le_trans (b := ∑' j, ∫⁻ y in params A j, ENNReal.ofReal B * ∑ i, fee A (T i) j y)
  · refine ENNReal.tsum_le_tsum fun j => setLIntegral_mono' (A.image j) fun y hy => ?_
    by_cases h : bearing p q (A.param j y) ∈ square
    · rw [RayBudget.window,indicator_of_mem h,Pi.one_apply,mul_one]
      exact pay j y hy h
    simp [RayBudget.window,h]
  simp_rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
    lintegral_finsetSum _ (fun _ _ => measurable_fee ..)]
  rw [ENNReal.tsum_mul_left,RayEstimate.exchange]
  apply mul_le_mul_right
  apply le_trans (Finset.sum_le_sum fun k _ => price h A (low k))
  simp

end
end Max.Hypotheses.PolyMax.Scratch.Diagonal.JointBox

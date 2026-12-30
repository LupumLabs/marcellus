import Max.Hypotheses.PolyMax.Scratch.Diagonal.JointProbeRank
import Max.Hypotheses.PolyMax.Scratch.Diagonal.JointCritical

/-! # Multiplicity of a bounded-degree rational observation

For almost every reading, the entire physical fiber has polynomial
cardinality in the site count and degree. Apply the result to any
measurable restriction with any nonnegative weight on the readings.
Repeated values at different spatial positions carry multiplicity.
The array may be neutral and the levels may use independent denominators.
-/
namespace Max.Hypotheses.PolyMax.Scratch.Diagonal.JointProbeMass

open Electrostatics RaySurface RayAtlas RayIntegral RayPartition JointProbe JointProbeRank
open Set MeasureTheory Filter Topology
open scoped ENNReal

set_option autoImplicit false
noncomputable section

variable {n d : ℕ} {p : Fin n → Space} {q : Fin n → ℝ} {S : Set Space}
  {R : JointProbeRank.Pair} {a : Plane} {w : Plane → ℝ≥0∞}

def domain (p : Fin n → Space) (q : Fin n → ℝ) (R : JointProbeRank.Pair) :=
  Domain p q ∩ {x | Legal R x}

theorem measured (hp : Function.Injective p) (hq : ∀ i, q i ≠ 0) (R : JointProbeRank.Pair) :
    MeasurableSet (domain p q R) := (domain_measurable hp hq).inter (legal_open R).measurableSet

theorem full (thin : (domain p q R ∩ probe R ⁻¹' {a}).Countable)
    (onto : ∀ x ∈ domain p q R, probe R x = a → Function.Surjective (fderiv ℝ (probe R) x)) :
    JointFace.Full p q (level R.1 a.1) (level R.2 a.2) (domain p q R ∩ probe R ⁻¹' {a}) := by
  refine ⟨thin,fun _ h => h.1.1.1,fun _ h => (levels h.1.2 a).mpr h.2,?_,?_⟩
  · intro x h
    have tr := transverse h.1.2 (onto x h.1 h.2)
    rwa [show probe R x = a from h.2] at tr
  intro x h
  have ct : ContinuousAt (fun z => field p q z 0) x :=
    (EuclideanSpace.proj 0 : Space →L[ℝ] ℝ).continuous.continuousAt.comp
      (analyticAt_field h.1.1.1.1 q).continuousAt
  filter_upwards [(legal_open R).eventually_mem h.1.2,
    ct.eventually (lt_mem_nhds h.1.1.2)] with y hy pos eq crit
  exact ⟨⟨⟨crit,pos⟩,hy⟩,(levels hy a).mp eq⟩

theorem count (hp : Function.Injective p) (hq : ∀ i, q i ≠ 0) (i : Fin n)
    (low : Budget R d) (sub : S ⊆ domain p q R) :
    ∀ᵐ a : Plane ∂volume, number S (probe R) a ≤ (JointCritical.price n d : ℝ≥0∞) := by
  obtain ⟨B⟩ := exists_atlas hp hq i
  let A := trim B inter_subset_left (measured hp hq R)
  have df (x) (h : x ∈ domain p q R) := diff h.2
  filter_upwards [JointFiber.thin A df,JointFiber.regular A df] with a thin onto
  have cap := JointCritical.bound (full thin onto) (degree low.1 _) (degree low.2 _)
  have le := (encard_mono (inter_subset_inter_left _ sub)).trans cap
  simpa [number] using ENat.toENNReal_mono le

theorem estimate (hp : Function.Injective p) (hq : ∀ i, q i ≠ 0) (i : Fin n)
    (low : Budget R d) (sub : S ⊆ domain p q R) (A : Atlas S) (hw : Measurable w) :
    area A (probe R) w ≤ JointCritical.price n d * ∫⁻ a, w a := by
  rw [← formula A (fun _ h => diff (sub h).2) hw,← lintegral_const_mul _ hw]
  exact lintegral_mono_ae ((count hp hq i low sub).mono fun _ le => mul_le_mul_left le _)

theorem window (hp : Function.Injective p) (hq : ∀ i, q i ≠ 0) (i : Fin n)
    (low : Budget R d) (sub : S ⊆ domain p q R) (A : Atlas S) {U : Set Plane}
    (hu : MeasurableSet U) :
    area A (probe R) (U.indicator 1) ≤ JointCritical.price n d * volume U := by
  simpa [lintegral_indicator hu] using
    estimate hp hq i low sub A (measurable_one.indicator hu)

end
end Max.Hypotheses.PolyMax.Scratch.Diagonal.JointProbeMass

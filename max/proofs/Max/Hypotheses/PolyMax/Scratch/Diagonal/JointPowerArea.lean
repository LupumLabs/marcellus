import Max.Hypotheses.PolyMax.Scratch.Diagonal.JointPowerCap

/-! # A polynomial observation budget for an entire physical level

Choose a relatively open part of the zero set in the off-pole
region. Almost every reading of a fixed pair has a countable full
fiber there. Transversality is required only of the two polynomial
levels and follows from Sard on the observation charts.
-/
namespace Max.Hypotheses.PolyMax.Scratch.Diagonal.JointPowerArea

open Electrostatics Resolution Resolution.HeightApolloniusJet JointPolynomial JointBlocks
open Resolution.HeightApolloniusCross Resolution.HeightApolloniusSheet
open Resolution.HeightApolloniusCount Resolution.HeightApolloniusVelocity
open Set Filter Topology MeasureTheory MvPolynomial
open JointPower JointProbe JointProbeRank JointLimited RayAtlas RaySurface RayPartition
open scoped ENNReal

set_option autoImplicit false
noncomputable section

variable {ι : Type} [Fintype ι] {n N d H : ℕ} {p : Fin n → Space} {S : Set Space}
  {P Q : Poly} {k : Fin 3} {I : Set ℝ} {f : ℝ → Point} {t : ℝ} {g : Space → ℝ}
  {R : JointProbeRank.Pair} {a : Plane} {W : Set Space}

def Level (W : Set Space) (g : Space → ℝ) := W ∩ {x | g x = 0}

def tray (W : Set Space) (g : Space → ℝ) (R : JointProbeRank.Pair) :=
  Level W g ∩ {x | Legal R x}

theorem full (op : IsOpen W) (off : ∀ x ∈ W, ∀ i, x ≠ p i)
    (small : (tray W g R ∩ probe R ⁻¹' {a}).Countable)
    (onto : ∀ x ∈ tray W g R, probe R x = a → Function.Surjective (fderiv ℝ (probe R) x)) :
    Cut p g (level R.1 a.1) (level R.2 a.2) (tray W g R ∩ probe R ⁻¹' {a}) := by
  refine ⟨small,fun _ h => off _ h.1.1.1,fun _ h => h.1.1.2,?_,?_,?_⟩
  · exact fun _ h => (levels h.1.2 a).mpr h.2
  · intro x h
    have tr := transverse h.1.2 (onto x h.1 h.2)
    rwa [show probe R x = a from h.2] at tr
  intro x h
  filter_upwards [(legal_open R).eventually_mem h.1.2,op.eventually_mem h.1.1.1]
    with y hy inside eq zero
  exact ⟨⟨⟨inside,zero⟩,hy⟩,(levels hy a).mp eq⟩

set_option maxHeartbeats 800000 in
theorem system (op : IsOpen W) (off : ∀ x ∈ W, ∀ i, x ≠ p i)
    (A : System ι p g H) (hn : n ≤ N) (ha : Fintype.card ι ≤ N^3)
    (B : Atlas (Level W g)) (d : ℕ) (high : H ≤ d+6) :
    Limited (Level W g) N d := by
  intro R low
  have ms : MeasurableSet (Level W g) := B.cover ▸ MeasurableSet.iUnion B.measurable
  let C : Atlas (tray W g R) :=
    RayIntegral.trim B inter_subset_left (ms.inter (legal_open R).measurableSet)
  have df (x) (h : x ∈ tray W g R) := diff h.2
  filter_upwards [JointFiber.thin C df,JointFiber.regular C df] with a thin onto
  have cap := JointPowerCap.bound A high (full op off thin onto)
    (degree low.1 _) (degree low.2 _)
  have hi : (tray W g R ∩ probe R ⁻¹' {a}).encard ≤ (↑(JointCritical.price N d) : ℕ∞) :=
    cap.trans (ENat.coe_le_coe.mpr (JointPowerCap.compare hn ha d))
  have bound := ENat.toENNReal_mono hi
  rw [ENat.toENNReal_coe] at bound
  exact bound

theorem limited (op : IsOpen W) (off : ∀ x ∈ W, ∀ i, x ≠ p i)
    (A : Formula ι p g) (hn : n ≤ N) (ha : Fintype.card ι ≤ N^3)
    (B : Atlas (Level W g)) (d : ℕ) : Limited (Level W g) N d :=
  system op off A hn ha B d (by omega)

end
end Max.Hypotheses.PolyMax.Scratch.Diagonal.JointPowerArea

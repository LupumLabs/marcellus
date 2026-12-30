import Max.Hypotheses.PolyMax.Scratch.Diagonal.JointProbeMass

/-! # Rational observations away from zero field

Separate the physical open hemisphere from the surface being
measured. A multiplicity cap for each fixed rational observation
is enough to run the same angular comparison on any such surface.
The determinant level supplies the first instance.
-/
namespace Max.Hypotheses.PolyMax.Scratch.Diagonal.JointLimited

open Electrostatics RaySurface RayAtlas RayIntegral RayPartition JointProbeRank
open Set MeasureTheory
open scoped ENNReal

set_option autoImplicit false
noncomputable section

variable {n N d : ℕ} {p : Fin n → Space} {q : Fin n → ℝ}
  {S T : Set Space} {R : JointProbeRank.Pair} {x : Space}

def Above (p : Fin n → Space) (q : Fin n → ℝ) :=
  {x | (∀ i, x ≠ p i) ∧ 0 < field p q x 0}

theorem domain (p : Fin n → Space) (q : Fin n → ℝ) : Domain p q ⊆ Above p q :=
  fun _ h => ⟨h.1.1,h.2⟩

theorem positive (h : x ∈ Above p q) : ContDiffAt ℝ 1 (bearing p q) x := by
  have F : ContDiffAt ℝ 1 (field p q) x := (analyticAt_field h.1 q).contDiffAt
  have c (i) := (EuclideanSpace.proj i : Space →L[ℝ] ℝ).contDiff.contDiffAt.comp x F
  exact ((c 1).div (c 0) h.2.ne').prodMk ((c 2).div (c 0) h.2.ne')

def Limited (S : Set Space) (N d : ℕ) :=
  ∀ R : JointProbeRank.Pair, Budget R d →
    ∀ᵐ a : Plane ∂volume, number (S ∩ {x | Legal R x}) (probe R) a ≤
      (JointCritical.price N d : ℝ≥0∞)

theorem critical (hp : Function.Injective p) (hq : ∀ i, q i ≠ 0) (i : Fin n)
    (sub : S ⊆ Domain p q) (d : ℕ) : Limited S n d :=
  fun _ low => JointProbeMass.count hp hq i low fun _ h => ⟨sub h.1,h.2⟩

theorem smaller (h : Limited S N d) (sub : T ⊆ S) : Limited T N d := by
  intro R low
  filter_upwards [h R low] with a cap
  have s : T ∩ {x | Legal R x} ⊆ S ∩ {x | Legal R x} := inter_subset_inter_left _ sub
  exact (ENat.toENNReal_mono (encard_mono (inter_subset_inter_left _ s))).trans cap

theorem window (h : Limited S N d) (low : Budget R d) (sub : T ⊆ S ∩ {x | Legal R x})
    (A : Atlas T) {U : Set Plane} (hu : MeasurableSet U) :
    area A (probe R) (U.indicator 1) ≤ JointCritical.price N d * volume U := by
  rw [← formula A (fun _ m => diff (sub m).2) (measurable_one.indicator hu)]
  have eq : volume U = ∫⁻ a, U.indicator (1 : Plane → ℝ≥0∞) a :=
    (lintegral_indicator_one hu).symm
  rw [eq,← lintegral_const_mul _ (measurable_one.indicator hu)]
  apply lintegral_mono_ae
  filter_upwards [h R low] with a cap
  exact mul_le_mul_left
    ((ENat.toENNReal_mono (encard_mono (inter_subset_inter_left _ sub))).trans cap) _

end
end Max.Hypotheses.PolyMax.Scratch.Diagonal.JointLimited

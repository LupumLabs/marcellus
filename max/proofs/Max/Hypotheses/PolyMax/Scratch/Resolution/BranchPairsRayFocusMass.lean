import Max.Hypotheses.PolyMax.Scratch.Resolution.BranchPairsRayFocusScale
import Max.Hypotheses.PolyMax.Diagonal.JointCoulomb

/-! # The exact residual after personal measurable envelopes

A window is untouched by the personal regular exclusions. The
measurable covers can still contain particular bearings in it. Remove
all of those bearings together, losing zero area. Distinct positions
on every remaining bearing contribute at their full multiplicity.
The core below uses both the severe test and every actual arriving
label, with the same measurable envelope as the section argument.
-/

namespace Max.Hypotheses.PolyMax.Scratch.Resolution.BranchPairsRayFocusMass

open Electrostatics Diagonal Level RaySurface RayTrace RayIntegral RayPartition
open JointWeakEntry RayReached MeasureTheory Set
open scoped ENNReal Classical

set_option autoImplicit false
noncomputable section

variable {n m : ℕ} [NeZero n] {p : Fin n → Space} {q : Fin n → ℝ}
  {z : Fin m → Space} {W : Set Plane} {l : ℕ} {τ : ℝ} {d : ℕ}

def covers (p : Fin n → Space) (q : Fin n → ℝ) (z : Fin m → Space)
    (τ : ℝ) (d : ℕ) (j : Fin m) := toMeasurable volume (exposed p q τ d (z j))

def free (p : Fin n → Space) (q : Fin n → ℝ) (z : Fin m → Space)
    (τ : ℝ) (d : ℕ) (W : Set Plane) :=
  W \ ⋃ j, covers p q z τ d j

def core (s : Sample p q 0 z) (τ : ℝ) (d : ℕ) :=
  RaySlopeResidual.severe p q (2^d) (ends s) \
    {y | ∃ j, ((1:unitInterval),y) ∈ closure (route p q (z j) (field p q y)) ∧
      bearing p q y ∈ covers p q z τ d j}

def portion (s : Sample p q 0 z) (τ : ℝ) (d : ℕ) (W : Set Plane) :=
  core s τ d ∩ bearing p q ⁻¹' W

omit [NeZero n] in
theorem measurable (p : Fin n → Space) (q : Fin n → ℝ) (z : Fin m → Space)
    (τ : ℝ) (d : ℕ) (ms : MeasurableSet W) : MeasurableSet (free p q z τ d W) :=
  ms.diff (MeasurableSet.iUnion fun _ => measurableSet_toMeasurable ..)

omit [NeZero n] in
theorem volume_free (ms : MeasurableSet W)
    (clean : ∀ j, exposed p q τ d (z j) ∩ W = ∅) :
    volume (free p q z τ d W) = volume W := by
  have null : volume ((⋃ j, covers p q z τ d j) ∩ W) = 0 := by
    rw [iUnion_inter]
    apply measure_iUnion_null
    intro j
    rw [covers,Measure.measure_toMeasurable_inter_of_sFinite ms,clean,measure_empty]
  exact measure_sdiff_null' ((congrArg volume (inter_comm _ _)).trans null)

theorem fiber (s : Sample p q 0 z) (a : Plane) (ha : a ∈ free p q z τ d W)
    (high : ∀ y ∈ ends s, bearing p q y = a →
      y ∈ RaySlopeResidual.severe p q (2^d) (ends s)) :
    number (portion s τ d W) (bearing p q) a = number (ends s) (bearing p q) a := by
  have same : portion s τ d W ∩ bearing p q ⁻¹' {a} = ends s ∩ bearing p q ⁻¹' {a} := by
    refine Subset.antisymm (fun _ h => ⟨h.1.1.1.1,h.2⟩) ?_
    rintro y ⟨inSet,eq⟩
    change bearing p q y = a at eq
    refine ⟨⟨⟨high y inSet eq,?_⟩,show bearing p q y ∈ W from eq ▸ ha.1⟩,eq⟩
    rintro ⟨j,_,mem⟩
    exact ha.2 (mem_iUnion.mpr ⟨j,eq ▸ mem⟩)
  unfold number
  rw [same]

theorem charge (s : Sample p q 0 z) (ms : MeasurableSet W) (sq : W ⊆ RayBudget.square)
    (clean : ∀ j, exposed p q τ d (z j) ∩ W = ∅)
    (high : ∀ y ∈ ends s, bearing p q y ∈ W →
      y ∈ RaySlopeResidual.severe p q (2^d) (ends s))
    (many : ∀ a ∈ W, (l : ℝ≥0∞) ≤ number (ends s) (bearing p q) a) :
    (l : ℝ≥0∞) * volume W ≤ RayApart.charge p q (portion s τ d W) := by
  let V := free p q z τ d W
  have compare : (∫⁻ a, V.indicator (fun _ => (l:ℝ≥0∞)) a) ≤
      RayApart.charge p q (portion s τ d W) := by
    refine lintegral_mono fun a => ?_
    by_cases h : a ∈ V
    · rw [fiber s a h (fun y hy eq => high y hy (eq ▸ h.1))]
      simpa [RayBudget.window,h,sq h.1] using many a h.1
    simp [h]
  rwa [lintegral_indicator (measurable p q z τ d ms),setLIntegral_const,
    volume_free ms clean] at compare

theorem rest (s : Sample p q 0 z) (τ : ℝ) (d : ℕ) (W : Set Plane) :
    RayApart.charge p q (portion s τ d W) ≤ JointCoulomb.rest s d :=
  RayApart.mono _ _ (fun _ h => h.1.1)

end
end Max.Hypotheses.PolyMax.Scratch.Resolution.BranchPairsRayFocusMass

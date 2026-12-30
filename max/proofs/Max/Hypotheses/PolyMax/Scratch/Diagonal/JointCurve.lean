import Max.Hypotheses.PolyMax.Scratch.Diagonal.JointAvoid

/-! # Generic bearings avoid all fixed differentiable curve traces

Only differentiability at the observed parameters is required. We do
not need an immersion, a global injectivity assumption, a speed bound
or a measurable parameter set. The map from the plane ignores its
second coordinate, so its regular values miss the entire trace.
-/
namespace Max.Hypotheses.PolyMax.Scratch.Diagonal.JointCurve

open Electrostatics RaySurface RayAngle RayAtlas RayIntegral RayPanels Set
open MeasureTheory Filter Topology

set_option autoImplicit false
noncomputable section

variable {n : ℕ} {p : Fin n → Space} {q : Fin n → ℝ}
  {S T : Set Space} {x : Space} {t : ℝ}

def Absent (p : Fin n → Space) (q : Fin n → ℝ) (S : Set Space) :=
  ∀ᵐ a : Plane ∂volume, ∀ x ∈ Domain p q, bearing p q x = a → x ∉ S

def trace (f : ℝ → Space) :=
  {x | ∃ t : ℝ, DifferentiableAt ℝ f t ∧ f t = x}

theorem diff {f : ℝ → Space} (h : f t ∈ Domain p q) (hf : DifferentiableAt ℝ f t) :
    DifferentiableAt ℝ (bearing p q ∘ f) t := by
  have F := (analyticAt_field h.1.1 q).differentiableAt.comp t hf
  have c (i) := (EuclideanSpace.proj i : Space →L[ℝ] ℝ).differentiableAt.comp t F
  exact ((c 1).div (c 0) h.2.ne').prodMk ((c 2).div (c 0) h.2.ne')

theorem curve (p : Fin n → Space) (q : Fin n → ℝ) (f : ℝ → Space) :
    Absent p q (trace f) := by
  let r : Plane →L[ℝ] ℝ := ContinuousLinearMap.fst ℝ ℝ ℝ
  let g := bearing p q ∘ f
  let D := {z : Plane | DifferentiableAt ℝ g (r z)}
  have der (z) (hz : z ∈ D) : HasFDerivAt (g ∘ r) ((fderiv ℝ g (r z)).comp r) z :=
    (show DifferentiableAt ℝ g (r z) from hz).hasFDerivAt.comp z r.hasFDerivAt
  have zero (z) : ((fderiv ℝ g (r z)).comp r).det = 0 := by
    by_contra ne
    have inj := ((det_ne_iff_bijective _).mp ne).1
    have bad : ((0,1) : Plane) = 0 := inj (by simp [r])
    exact one_ne_zero (congrArg Prod.snd bad : (1:ℝ) = 0)
  have null : volume ((g ∘ r) '' D) = 0 :=
    addHaar_image_eq_zero_of_det_fderivWithin_eq_zero
      (f' := fun z => (fderiv ℝ g (r z)).comp r) volume
      (fun z hz => (der z hz).hasFDerivWithinAt) (fun z _ => zero z)
  filter_upwards [measure_eq_zero_iff_ae_notMem.mp null] with a out
  rintro x hx eq ⟨u,hu,rfl⟩
  exact out ⟨(u,0),diff hx hu,eq⟩

theorem mono (h : Absent p q T) (sub : S ⊆ T) : Absent p q S := by
  filter_upwards [h] with _ miss
  exact fun y hy eq e => miss y hy eq (sub e)

theorem union {ι : Type*} [Countable ι] {V : ι → Set Space}
    (h : ∀ i, Absent p q (V i)) : Absent p q (⋃ i, V i) := by
  filter_upwards [ae_all_iff.mpr h] with a miss
  intro y hy eq bad
  obtain ⟨i,hi⟩ := mem_iUnion.mp bad
  exact miss i y hy eq hi

end
end Max.Hypotheses.PolyMax.Scratch.Diagonal.JointCurve

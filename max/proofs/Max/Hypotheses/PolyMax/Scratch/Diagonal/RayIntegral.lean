import Max.Hypotheses.PolyMax.Scratch.Diagonal.RayArea

/-! # An intrinsic angular integral

First disjoint in space, then apply the planar area formula separately
on each parameter domain. The result is independent of the atlas and
permits arbitrary measurable restrictions of the critical locus. Its
multiplicity is the actual number of positions over each direction.
-/

namespace Max.Hypotheses.PolyMax.Scratch.Diagonal.RayIntegral

open Electrostatics RaySurface RayAtlas RayAngle RayPanels RayPartition RayArea
open Set Filter Topology MeasureTheory
open scoped ENNReal
set_option autoImplicit false
noncomputable section

variable {n : ℕ} {p : Fin n → Space} {q : Fin n → ℝ}
  {S T : Set Space} {g : Space → Plane} {w : Plane → ℝ≥0∞}

def trim (A : Atlas S) (sub : T ⊆ S) (meas : MeasurableSet T) : Atlas T where
  piece j := A.piece j ∩ T
  proj := A.proj
  param := A.param
  cover := by rw [← iUnion_inter,A.cover,inter_eq_right.mpr sub]
  disjoint := fun _ _ h => (A.disjoint h).mono inter_subset_left inter_subset_left
  measurable := fun j => (A.measurable j).inter meas
  charts := fun j => (A.charts j).mono inter_subset_left

theorem section_count (A : Atlas S) (g : Space → Plane) (j : ℕ) (a : Plane) :
    number (A.piece j) g a = number (params A j) (g ∘ A.param j) a := by
  have eq : A.proj j '' (A.piece j ∩ g ⁻¹' {a}) =
      params A j ∩ (g ∘ A.param j) ⁻¹' {a} := by
    ext y
    constructor
    · rintro ⟨x,⟨hx,h⟩,rfl⟩
      exact ⟨mem_image_of_mem _ hx,by
        rw [mem_preimage,Function.comp_apply,(A.charts j).inverse x hx]; exact h⟩
    rintro ⟨hy,h⟩
    have data := represented A j y hy
    exact ⟨_,⟨data.1,h⟩,data.2.1⟩
  rw [number,number,← eq,((A.charts j).injective.mono inter_subset_left).encard_image]

theorem count (A : Atlas S) (g : Space → Plane) (a : Plane) :
    number S g a = ∑' j, number (params A j) (g ∘ A.param j) a := by
  calc
    _ = number (⋃ j, A.piece j) g a := by rw [A.cover]
    _ = _ := by
      rw [RayPartition.union _ _ A.disjoint]
      exact tsum_congr fun j => section_count A g j a

def area (A : Atlas S) (g : Space → Plane) (w : Plane → ℝ≥0∞) :=
  ∑' j, ∫⁻ y in params A j, density (g ∘ A.param j) y * w (g (A.param j y))

theorem smooth (A : Atlas S) (diff : ∀ x ∈ S, ContDiffAt ℝ 1 g x) (j : ℕ)
    (y : Plane) (hy : y ∈ params A j) : ContDiffAt ℝ 1 (g ∘ A.param j) y :=
  (diff _ (A.sub j (represented A j y hy).1)).comp y (represented A j y hy).2.2

theorem formula (A : Atlas S) (diff : ∀ x ∈ S, ContDiffAt ℝ 1 g x) (hw : Measurable w) :
    ∫⁻ a, number S g a * w a = area A g w := by
  have h (j) := RayArea.measurable (A.image j) (smooth A diff j) hw
  simp_rw [count A,← ENNReal.tsum_mul_right]
  refine (lintegral_tsum h).trans ?_
  exact tsum_congr fun j => RayArea.formula (A.image j) (smooth A diff j) hw

theorem independent (A B : Atlas S) (diff : ∀ x ∈ S, ContDiffAt ℝ 1 g x) (hw : Measurable w) :
    area A g w = area B g w := (formula A diff hw).symm.trans (formula B diff hw)

/-- The direction map has no pole even near a nonregular point in this open hemisphere. -/
def bearing (p : Fin n → Space) (q : Fin n → ℝ) := angle ∘ field p q

theorem differentiable (sub : S ⊆ Domain p q) (x : Space) (hx : x ∈ S) :
    ContDiffAt ℝ 1 (bearing p q) x := by
  have h := sub hx
  have F : ContDiffAt ℝ 1 (field p q) x := (analyticAt_field h.1.1 q).contDiffAt
  have c (i) := (EuclideanSpace.proj i : Space →L[ℝ] ℝ).contDiff.contDiffAt.comp x F
  exact ((c 1).div (c 0) h.2.ne').prodMk ((c 2).div (c 0) h.2.ne')

theorem angular (A : Atlas S) (sub : S ⊆ Domain p q) (hw : Measurable w) :
    ∫⁻ a, number S (bearing p q) a * w a = area A (bearing p q) w :=
  formula A (differentiable sub) hw

end
end Max.Hypotheses.PolyMax.Scratch.Diagonal.RayIntegral

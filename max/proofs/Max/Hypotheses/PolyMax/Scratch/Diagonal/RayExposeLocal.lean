import Max.Hypotheses.PolyMax.Scratch.Diagonal.RayExposeControl

/-! # Two positions per line throughout one model region

A convex model region may contain the singularities of an entire sheet.
There is no restriction on the magnitude or orientation of the field,
the separation between the tested positions, or the number of charts
in the angular atlas.
-/

namespace Max.Hypotheses.PolyMax.Scratch.Diagonal.RayExposeLocal

open Electrostatics RayExposeChord RayExposeFrame RayExposeControl
open RayExpose RayAtlas RayIntegral RayReached Set MeasureTheory
open scoped ENNReal

set_option autoImplicit false
noncomputable section

variable {n m : ℕ} {p : Fin n → Space} {q : Fin n → ℝ} {z : Fin m → Space}
  {S T : Set Space} {M : Model}

structure Region (p : Fin n → Space) (q : Fin n → ℝ) (S : Set Space) (M : Model) : Prop where
  convex : Convex ℝ S
  off : ∀ x ∈ S, ∀ i, x ≠ p i
  close : ∀ x ∈ S, Close M p q x

theorem support (h : Region p q S M) (sub : T ⊆ S)
    (bad : ∀ x ∈ T, Discriminant.critical p q x) :
    Supports T (field p q) := by
  intro x hx
  obtain ⟨a,xa,da⟩ := axis M (bad x hx) (h.close x (sub hx))
  refine ⟨a,?_⟩
  intro y hy ne
  obtain ⟨b,yb,db⟩ := axis M (bad y hy) (h.close y (sub hy))
  have seg (t : ℝ) (ht : t ∈ Icc (0:ℝ) 1) : x + t • (y-x) ∈ S := by
    apply h.convex.segment_subset (sub hx) (sub hy)
    rw [segment_eq_image']
    exact ⟨t,ht,rfl⟩
  have clear : Clear p x y := fun t ht => h.off _ (seg t ht)
  obtain ⟨r,hr,null⟩ := mixed (q := q) clear xa.2 yb.2
  apply expose clear xa.2
  intro t ht
  exact strict (h.close _ (seg _ (Ioo_subset_Icc_self hr)))
    (h.close _ (seg _ (Ioo_subset_Icc_self ht))) xa.1 yb.1 da db (sub_ne_zero.mpr ne) null

theorem line (h : Region p q S M) (c d : Space) :
    {x ∈ S | Discriminant.critical p q x ∧
      ∃ t : ℝ, field p q x = c + t • d}.encard ≤ 2 := by
  let C := {x ∈ S | Discriminant.critical p q x}
  have e : Supports C (field p q) := support h (fun _ hx => hx.1) (fun _ hx => hx.2)
  exact RayExpose.line e c d fun _ hx => ⟨⟨hx.1,hx.2.1⟩,hx.2.2⟩

theorem count (h : Region p q S M) (sub : T ⊆ S) (legal : T ⊆ Domain p q) :
    RayApart.charge p q T ≤ 2 :=
  RayExpose.area (support h sub (fun _ hx => (legal hx).1)) (Subset.refl _) legal

theorem mass (h : Region p q S M) (s : Level.Sample p q 0 z) (A : Atlas (ends s))
    (mt : MeasurableSet T) (sub : T ⊆ S) : RaySpatial.mass p q A T ≤ 2 := by
  rw [RaySpatial.apply A (RayReached.sub s) mt]
  exact count h (inter_subset_right.trans sub) (inter_subset_left.trans (RayReached.sub s))

end
end Max.Hypotheses.PolyMax.Scratch.Diagonal.RayExposeLocal

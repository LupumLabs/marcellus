import Max.Hypotheses.PolyMax.Scratch.Diagonal.RayExpose
import Max.Hypotheses.PolyMax.Resolution.BranchCuspBounds

/-! # Two derivatives on a chord between critical positions

For endpoint kernel vectors a and b, the mixed scalar ⟪a,DF b⟫
vanishes at both ends. Its derivative vanishes somewhere in the
interior. A strictly positive projected curvature in the resulting
chord direction exposes the starting field value against the other.
-/

namespace Max.Hypotheses.PolyMax.Scratch.Diagonal.RayExposeChord

open Electrostatics Resolution.BranchCuspImplicit Set
open scoped RealInnerProductSpace

set_option autoImplicit false
noncomputable section

variable {n : ℕ} {p : Fin n → Space} {q : Fin n → ℝ}
  {x y d a b : Space} {t : ℝ}

theorem path (x d : Space) (t : ℝ) :
    HasDerivAt (fun s : ℝ => x + s • d) d t := by
  simpa only [one_smul] using ((hasDerivAt_id' t).smul_const d).const_add x

theorem first (off : ∀ i, x + t • d ≠ p i) (q : Fin n → ℝ) (a : Space) :
    HasDerivAt (fun s : ℝ => ⟪a,field p q (x + s • d)⟫) ⟪a,J p q (x + t • d) d⟫ t := by
  have h := (analyticAt_field off q).differentiableAt.hasFDerivAt.comp_hasDerivAt t (path x d t)
  simpa [Function.comp_def,J] using (hasDerivAt_const t a).inner ℝ h

theorem second (off : ∀ i, x + t • d ≠ p i) (q : Fin n → ℝ) (a b : Space) :
    HasDerivAt (fun s : ℝ => ⟪a,J p q (x + s • d) b⟫) ⟪a,H p q (x + t • d) d b⟫ t := by
  have h := (analyticAt_field off q).fderiv.differentiableAt.hasFDerivAt.comp_hasDerivAt t
    (path x d t)
  have e := (hasDerivAt_const t a).inner ℝ (h.clm_apply (hasDerivAt_const t b))
  simpa [Function.comp_def,H,J] using e

def Clear (p : Fin n → Space) (x y : Space) :=
  ∀ t ∈ Icc (0:ℝ) 1, ∀ i, x + t • (y-x) ≠ p i

theorem left (off : ∀ i, x ≠ p i) (kill : J p q x a = 0) (v : Space) :
    ⟪a,J p q x v⟫ = 0 := by
  rw [J,← symmetric_fderiv_field off]
  rw [show fderiv ℝ (field p q) x a = 0 from kill,inner_zero_left]

theorem mixed (off : Clear p x y) (lo : J p q x a = 0) (hi : J p q y b = 0) :
    ∃ t ∈ Ioo (0:ℝ) 1, ⟪a,H p q (x + t • (y-x)) (y-x) b⟫ = 0 := by
  have init : ∀ i, x ≠ p i := by simpa using off 0 (by simp)
  refine exists_hasDerivAt_eq_zero (f := fun s : ℝ => ⟪a,J p q (x + s • (y-x)) b⟫)
    zero_lt_one (fun _ ht => (second (off _ ht) q a b).continuousAt.continuousWithinAt)
      ?_ (fun _ ht => second (off _ (Ioo_subset_Icc_self ht)) q a b)
  simp [hi,left init lo]

theorem expose (off : Clear p x y) (lo : J p q x a = 0)
    (curved : ∀ t ∈ Ioo (0:ℝ) 1, 0 < ⟪a,H p q (x + t • (y-x)) (y-x) (y-x)⟫) :
    0 < ⟪a,field p q y - field p q x⟫ := by
  let f (t : ℝ) := ⟪a,field p q (x + t • (y-x))⟫
  let g (t : ℝ) := ⟪a,J p q (x + t • (y-x)) (y-x)⟫
  let h (t : ℝ) := ⟪a,H p q (x + t • (y-x)) (y-x) (y-x)⟫
  have fd (t) (ht : t ∈ Icc (0:ℝ) 1) : HasDerivAt f (g t) t := first (off t ht) q a
  have gd (t) (ht : t ∈ Icc (0:ℝ) 1) : HasDerivAt g (h t) t := second (off t ht) q a _
  obtain ⟨t,ht,eq⟩ := exists_hasDerivAt_eq_slope f g zero_lt_one
    (fun _ hz => (fd _ hz).continuousAt.continuousWithinAt)
    (fun _ hz => fd _ (Ioo_subset_Icc_self hz))
  have sub : Icc (0:ℝ) t ⊆ Icc 0 1 := Icc_subset_Icc_right ht.2.le
  obtain ⟨u,hu,e⟩ := exists_hasDerivAt_eq_slope g h ht.1
    (fun _ hz => (gd _ (sub hz)).continuousAt.continuousWithinAt)
    (fun _ hz => gd _ (sub (Ioo_subset_Icc_self hz)))
  have pos := e ▸ (show 0 < h u from curved u ⟨hu.1,hu.2.trans ht.2⟩)
  have init : ∀ i, x ≠ p i := by simpa using off 0 (by simp)
  have base : g 0 = 0 := by simpa only [g,zero_smul,add_zero] using left init lo (y-x)
  have result := (lt_div_iff₀ (sub_pos.mpr ht.1)).mp pos
  simpa [base,eq,f,inner_sub_right] using result

end
end Max.Hypotheses.PolyMax.Scratch.Diagonal.RayExposeChord

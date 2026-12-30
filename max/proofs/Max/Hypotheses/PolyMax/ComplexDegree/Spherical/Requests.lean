import Max.Hypotheses.PolyMax.ComplexDegree.Spherical.Gram
import Max.Hypotheses.PolyMax.ComplexDegree.Angular.Decisions

/-! # Common sign requests after spherical projection -/

namespace Max.Hypotheses.PolyMax.ComplexDegree.Spherical

open Filter Topology Finset Annulus
open scoped RealInnerProductSpace

set_option autoImplicit false
noncomputable section

open Angular MvPolynomial Sheet

variable {n m : ℕ} {p : Fin n → Space} {x : Fin m → Space} {a y : Space}

private def projected (y w : Space) : Angular.Poly :=
  ∑ i, C (w i) * (X i - C (y i))

private theorem deg_projected (y w : Space) : (projected y w).totalDegree ≤ 2 := by
  exact totalDegree_finsetSum_le (fun i _ => scale_degree _
    ((totalDegree_sub ..).trans (by simp)))

private theorem eval_projected (x y w : Space) :
    eval (fun j => x j) (projected y w) = ⟪x-y,w⟫ := by
  simp [projected,PiLp.inner_apply]

theorem projection_ratio (away : y ≠ a)
    (off : ∀ j, x j ≠ a) (ne : ∀ j, x j ≠ y) (w : Space) :
    Ratio x (fun j => ⟪ray (x j) y a,w⟫) := by
  let P := C ⟪a-y,w⟫ * sqDist y - C (dist a y ^ 2) * projected y w
  refine ⟨P,C (dist a y ^ 2) * (sqDist y * sqDist a),?_,?_,?_⟩
  · exact (totalDegree_sub ..).trans (max_le (scale_degree _ (deg_sqDist _))
      (scale_degree _ (deg_projected ..)))
  · exact scale_degree _ ((totalDegree_mul ..).trans (Nat.add_le_add (deg_sqDist _) (deg_sqDist _)))
  intro j
  have pos := length_pos (Ne.symm (ne j)) (Ne.symm away) (Ne.symm (off j))
  refine ⟨_,pos,?_,?_⟩
  · simp only [P,map_sub,map_mul,eval_C,eval_sqDist,eval_projected,ray,if_neg (ne j),
      direction,real_inner_smul_left,← mul_assoc,mul_inv_cancel₀ pos.ne',one_mul,axis,
      inner_sub_left]
    rw [dist_comm (x j) y]
    ring
  simp only [map_mul,eval_C,eval_sqDist,length,dist_comm (x j) y,dist_comm (x j) a]
  ring

def decideSigns (p : Fin n → Space) (y w : Space) (t : Fin n → Threshold) (z : Space) :
    Signs n := fun i => decide ((t i).val ≤ (1+⟪ray z y (p i),w⟫)/2)

/-- Away from the center the two quartic tests per coordinate suffice.
All observations at the center request the same extra sign vector. -/
theorem request_bound (off : ∀ j i, x j ≠ p i) (away : ∀ i, y ≠ p i)
    (w : Space) (t : Fin n → Threshold) :
    (univ.image (decideSigns p y w t ∘ x)).card ≤ 8^3 * (2*n+1)^3 + 1 := by
  classical
  let s := univ.filter fun j => x j ≠ y
  let f (j : Fin s.card) := (s.equivFin.symm j).val
  let b := decideSigns p y w t
  let A := univ.image (b ∘ (x ∘ f))
  have sub : univ.image (b ∘ x) ⊆ insert (b y) A := by
    intro u hu
    obtain ⟨j,_,rfl⟩ := mem_image.mp hu
    by_cases e : x j = y
    · exact mem_insert.mpr (Or.inl (congrArg b e))
    let k : s := ⟨j,mem_filter.mpr ⟨mem_univ _,e⟩⟩
    refine mem_insert_of_mem (mem_image.mpr ⟨s.equivFin k,mem_univ _,?_⟩)
    simp [f,k]
  refine (card_le_card sub).trans ((card_insert_le ..).trans (Nat.succ_le_succ ?_))
  exact threshold_request_bound (x := x ∘ f) (fun i j => ⟪ray (x (f j)) y (p i),w⟫)
    (fun i => projection_ratio (away i) (fun j => off (f j) i)
      (fun j => (mem_filter.mp (s.equivFin.symm j).property).2) w) t

end
end Max.Hypotheses.PolyMax.ComplexDegree.Spherical

import Max.Hypotheses.PolyMax.Scratch.Diagonal.RayShiftSmooth

/-! # Reflecting the signed spacing

Spacing reversal only permutes the outer members of each triple.
The radial average must be permuted along with each atom.
The covariance holds even at shifts where a denominator vanishes.
-/

namespace Max.Hypotheses.PolyMax.Scratch.Diagonal.RayShiftReflect

open RayRationalFrame RayShiftFrame RayTripleData RayShiftFamily RayShiftDrift RayShiftNodes
open RayShiftPivot
set_option autoImplicit false
noncomputable section

def flip : Equiv.Perm (Fin 8) := (Equiv.swap 2 4).trans (Equiv.swap 5 7)

variable {f : Chart 8} {δ γ β : ℝ} {i j : Fin 8} {e : Equiv.Perm (Fin 8)}

theorem flip_site (δ : ℝ) (i : Fin 8) : p (-δ) i = p δ (flip i) := by
  fin_cases i <;> norm_num [p,flip,Equiv.swap_apply_def,Fin.ext_iff] <;> rfl

theorem flip_charge (δ : ℝ) (i : Fin 8) : q (-δ) i = q δ (flip i) := by
  fin_cases i <;> norm_num [q,flip,Equiv.swap_apply_def,Fin.ext_iff] <;>
    first | rfl | ring

theorem frame (hf : Fixed f) (hp : ∀ k, p γ k = p δ (e k))
    (eq : p γ i = p δ j) :
    H (p γ) f i 0 = H (p δ) f j 0 ∧
    RayShiftFrame.factor (p γ) f β i 0 = RayShiftFrame.factor (p δ) f β j 0 := by
  have base := same (fitted hf δ) γ
  have t : height (p γ) f 0 = height (p δ) f 0 := by rw [height,height,base]
  have row : D (p γ) f i = D (p δ) f j := by rw [D,D,base,eq]
  have h : H (p γ) f i 0 = H (p δ) f j 0 := by rw [H,H,t,row]
  have r : RayShiftFrame.radial (p γ) f i 0 = RayShiftFrame.radial (p δ) f j 0 := by
    simp only [RayShiftFrame.radial,RayShiftRadial.code,t,row]
    congr 1
    refine Eq.trans ?_ (Equiv.sum_comp e _)
    apply Finset.sum_congr rfl
    intro k _
    have d : D (p γ) f k = D (p δ) f (e k) := by rw [D,D,base,hp]
    rw [d]
  exact ⟨h,by simp only [RayShiftFrame.factor,r,axis,h,eq,base]⟩

theorem identical (hf : Fixed f) (hp : ∀ k, p γ k = p δ (e k))
    (eq : p γ i = p δ j) (β : ℝ) (k : Fin 3) (m : ℕ) :
    kernel (p γ) f β 0 k m i = kernel (p δ) f β 0 k m j := by
  obtain ⟨h,r⟩ := frame (β := β) hf hp eq
  simp only [kernel,RayShiftDecay.delta,row,span,node,rate,h,r,eq]

theorem even (hf : Fixed f) (r : Label 8) (β δ : ℝ) :
    entry (p (-δ)) (q (-δ)) f β r 0 = entry (p δ) (q δ) f β r 0 := by
  rcases r with k|r
  · simp only [entry,RayShiftAnchor.anchor]
    refine Eq.trans ?_ (Equiv.sum_comp flip _)
    apply Finset.sum_congr rfl
    intro i _
    have h := (frame (β := β) hf (flip_site δ) (flip_site δ i)).1
    simp only [flip_charge,h,flip_site]
  simp only [entry,RayShiftTransport.linear]
  refine Eq.trans ?_ (Equiv.sum_comp flip _)
  apply Finset.sum_congr rfl
  intro i _
  rw [flip_charge,identical hf (flip_site δ) (flip_site δ i)]

end
end Max.Hypotheses.PolyMax.Scratch.Diagonal.RayShiftReflect

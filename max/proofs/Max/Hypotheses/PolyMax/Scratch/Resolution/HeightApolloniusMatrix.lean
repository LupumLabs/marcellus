import Max.Hypotheses.PolyMax.Scratch.Resolution.HeightApolloniusRadii

/-! # Counting by a matrix of cleared secant determinants

The entries may have a common multiplier depending on both points.
Its diagonal alone needs to be nonzero. A k by k determinant of cost-d
entries lies in the stage indexed by k*d. Independence of the diagonal
columns turns the filtration dimension into a sample count.
-/

namespace Max.Hypotheses.PolyMax.Scratch.Resolution.HeightApolloniusMatrix

open HeightApolloniusSpace HeightApolloniusCost Finset

set_option autoImplicit false
noncomputable section

variable {I J : Type*} {p : I → Space} {x : J → Space} {d k : ℕ}

abbrev Mat (k : ℕ) := Matrix (Fin k) (Fin k) ℝ

theorem determinant {M : J → Mat k} (small : ∀ i j, Cost p x d (fun z => M z i j)) :
    Cost p x (k*d) (fun z => (M z).det) := by
  simp only [Matrix.det_apply']
  apply total univ
  intro σ _
  have h := product (F := fun i z => M z (σ i) i) univ (fun i _ => small (σ i) i)
  rw [card_univ,Fintype.card_fin] at h
  exact scale _ h

variable [Fintype I] [Fintype J]

theorem diagonal {M : Matrix J J ℝ} (live : ∀ z, M z z ≠ 0)
    (zero : ∀ z w, z ≠ w → M z w = 0) : M.rank = Fintype.card J := by
  classical
  have eq : M = Matrix.diagonal fun z => M z z := by
    ext z w
    by_cases e : z = w
    · subst w
      simp
    simp [zero z w e,e]
  apply Matrix.rank_of_isUnit
  rw [eq,Matrix.isUnit_iff_isUnit_det,Matrix.det_diagonal,isUnit_iff_ne_zero]
  exact prod_ne_zero_iff.mpr fun z _ => live z

theorem count (K : J → J → Mat k) (live : ∀ z, (K z z).det ≠ 0)
    (zero : ∀ z w, z ≠ w → (K z w).det = 0)
    (W : J → J → ℝ) (pos : ∀ z, W z z ≠ 0)
    (small : ∀ w i j, Cost p x d (fun z => W z w * K z w i j)) :
    Fintype.card J ≤ 2^Fintype.card I * (k*d+1)^3 := by
  let M := Matrix.of fun z w => (W z w • K z w).det
  have h : M.rank = Fintype.card J := by
    apply diagonal
    · intro z
      change (W z z • K z z).det ≠ 0
      rw [Matrix.det_smul]
      exact mul_ne_zero (pow_ne_zero _ (pos z)) (live z)
    intro z w ne
    change (W z w • K z w).det = 0
    rw [Matrix.det_smul,zero z w ne,mul_zero]
  rw [← h]
  exact HeightApolloniusSpace.rank (p := p) (x := x)
    (fun w => determinant (M := fun z => W z w • K z w) (small w))

end
end Max.Hypotheses.PolyMax.Scratch.Resolution.HeightApolloniusMatrix

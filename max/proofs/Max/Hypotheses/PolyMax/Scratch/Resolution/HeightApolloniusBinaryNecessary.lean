import Max.Hypotheses.PolyMax.Scratch.Resolution.HeightApolloniusBinarySigned

/-! # A necessary exception count in full spatial dimension

If degree-r polynomials are detected on the full sample, one
nonzero word satisfying Strong already forces b+1 to be at least
twice the dimension of the degree-r spatial polynomial space.
For this lower bound the positive sign alone suffices.
-/

namespace Max.Hypotheses.PolyMax.Scratch.Resolution.HeightApolloniusBinaryNecessary

open HeightApolloniusBinarySigned HeightApolloniusBinaryStrong HeightApolloniusBinaryCode
open HeightApolloniusJet HeightApolloniusRestriction Finset
open HeightApolloniusBinary (Bits)

set_option autoImplicit false
noncomputable section

variable {n r b : ℕ} {p : Fin n → Space} {T Y : Finset Space}
  {C : Code n} {w : Bits n}

def Rich (r : ℕ) (T : Finset Space) :=
  ∀ P : Poly, P.totalDegree ≤ r → (∀ x ∈ T, read x P = 0) → P = 0

theorem injective (ok : Strong p T r b C) (wc : w ∈ C) (nz : w ≠ 0)
    (rich : Rich r T) (sub : Y ⊆ T) (many : b < Y.card) (σ : Y → Bool) :
    Function.Injective (grid r p w σ (fun y : Y => y.val)) := by
  rw [← LinearMap.ker_eq_bot,LinearMap.ker_eq_bot']
  intro A zero
  have lo := (MvPolynomial.mem_restrictTotalDegree ..).mp A.1.property
  have hi := (MvPolynomial.mem_restrictTotalDegree ..).mp A.2.property
  have e := HeightApolloniusBinaryStrong.subset ok wc nz (coe_subset.mpr sub)
    (by simpa using many) lo hi (fun y hy =>
      clear (σ := σ ⟨y,hy⟩) (congrFun zero ⟨y,hy⟩))
  exact Prod.ext (Subtype.ext (rich _ lo fun y hy => (e y hy).1))
    (Subtype.ext (rich _ hi fun y hy => (e y hy).2))

theorem needed (ok : Strong p T r b C) (wc : w ∈ C) (nz : w ≠ 0)
    (rich : Rich r T) (many : b < T.card) : width r ≤ b+1 := by
  obtain ⟨Y,sub,size⟩ := exists_subset_card_eq (show b+1 ≤ T.card from many)
  have h := LinearMap.finrank_le_finrank_of_injective
    (injective ok wc nz rich sub (by omega) (fun _ => true))
  simpa [width,size] using h

end
end Max.Hypotheses.PolyMax.Scratch.Resolution.HeightApolloniusBinaryNecessary

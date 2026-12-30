import Max.Hypotheses.PolyMax.Challenge.Outside
import Max.Hypotheses.PolyMax.Balance.Control
import Max.Hypotheses.PolyMax.Balance.Five

/-! # The first array with two reflected pairs in R1.H2 -/

namespace Max.Hypotheses.PolyMax.Challenge

open Electrostatics Set

set_option autoImplicit false
noncomputable section

theorem outside_four {n : ℕ} {p : Fin n → Space} {q : Fin n → ℝ}
    (size : n ≤ 4) (hp : Function.Injective p) (nz : ∀ i, q i ≠ 0)
    (reg : ∀ x ∈ equilibria q p, HasNondegenerateHessianAt (potential q p) x) :
    (outside q p).encard ≤ 2 := by
  rw [outside_eq]
  exact Balance.off_span_four_regular hp nz (by simpa using size) fun x hx =>
    mem_nondegenerate_iff.mp ⟨mem_iff.mpr hx,reg x (mem_iff.mpr hx)⟩

theorem outside_five {n : ℕ} {p : Fin n → Space} {q : Fin n → ℝ}
    (size : n ≤ 5) (nz : ∀ i, q i ≠ 0)
    (reg : ∀ x ∈ equilibria q p, HasNondegenerateHessianAt (potential q p) x) :
    (outside q p).encard ≤ 8 := by
  rw [outside_eq]
  exact Balance.off_span_five_regular nz (by simpa using size) fun x hx =>
    mem_nondegenerate_iff.mp ⟨mem_iff.mpr hx,reg x (mem_iff.mpr hx)⟩

/-- The minimum is attained with unit magnitudes and integer sites. -/
theorem outside_minimal :
    IsLeast {n : ℕ | ∃ (q : Fin n → ℝ) (p : Fin n → Space),
      Function.Injective p ∧ (∀ i, q i ≠ 0) ∧
      (∀ x ∈ equilibria q p, HasNondegenerateHessianAt (potential q p) x) ∧
      ¬ Collinear ℝ (range p) ∧ affineSpan ℝ (range p) ≠ ⊤ ∧
      2 < (outside q p).encard} 5 := by
  constructor
  · refine ⟨Balance.Control.charges,Balance.Control.sites,Balance.Control.injective,
      Balance.Control.nonzero,fun x hx => (mem_nondegenerate_iff.mpr
        (Balance.Control.regular x (mem_iff.mp hx))).2,
      Balance.Control.noncollinear,Balance.Control.proper,?_⟩
    rw [outside_eq]
    change 2 < Balance.Control.offPlane.encard
    rw [Balance.Control.offPlane_encard]
    norm_num
  rintro n ⟨q,p,hp,nz,reg,_,_,many⟩
  by_contra! lt
  exact many.not_ge (outside_four (by omega) hp nz reg)

end
end Max.Hypotheses.PolyMax.Challenge

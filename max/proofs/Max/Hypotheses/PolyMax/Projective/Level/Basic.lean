import Max.Hypotheses.PolyMax.Projective.Phase

/-! # Levels of the first missing moment row -/

namespace Max.Hypotheses.PolyMax.Projective.Moments.Level

open Finset Polynomial

set_option autoImplicit false
noncomputable section

variable {n a : ℕ} {t c : Fin n → ℝ} {α s : ℝ} {Q : ℝ[X]}

/-- The moment of order m with the polynomial in the weights. -/
def moment (t c : Fin n → ℝ) (α : ℝ) (Q : ℝ[X]) (m : ℕ) : ℝ :=
  ∑ j, c j * t j ^ m / (Q.eval (t j))^α

/-- The only row of the full system omitted from `Phase.rows t c α (a+1) (2*a+1)`. -/
def top (t c : Fin n → ℝ) (α : ℝ) (a : ℕ) (Q : ℝ[X]) : ℝ :=
  ∑ j, c j * t j ^ (2*a+1) / (Q.eval (t j))^α

theorem top_eq (t c : Fin n → ℝ) (α : ℝ) (a : ℕ) (Q : ℝ[X]) :
    top t c α a Q = moment t c α Q (2*a+1) := rfl

/-- Positive monic polynomials of degree 2a+2 with the first 2a+1 rows zero
and the last row prescribed. -/
def level (t c : Fin n → ℝ) (α : ℝ) (a : ℕ) (s : ℝ) : Set ℝ[X] :=
  {Q | Q ∈ Phase.rows t c α (a+1) (2*a+1) ∧ top t c α a Q = s}

theorem mem_level_top (h : Q ∈ Phase.rows t c α (a+1) (2*a+1)) :
    Q ∈ level t c α a (top t c α a Q) :=
  ⟨h,rfl⟩

theorem level_disjoint {r : ℝ} (ne : s ≠ r) : Disjoint (level t c α a s) (level t c α a r) :=
  Set.disjoint_left.mpr fun _ h g => ne (h.2.symm.trans g.2)

/-- The zero level is the full system. -/
theorem level_zero : level t c α a 0 = Phase.rows t c α (a+1) (2*(a+1)) := by
  ext Q
  constructor
  · rintro ⟨⟨monic,size,pos,rows⟩,zero⟩
    refine ⟨monic,size,pos,fun m hm => ?_⟩
    rcases Nat.lt_or_ge m (2*a+1) with lt | ge
    · exact rows m lt
    · obtain rfl : m = 2*a+1 := by omega
      exact zero
  · rintro ⟨monic,size,pos,rows⟩
    exact ⟨⟨monic,size,pos,fun m hm => rows m (by omega)⟩,rows (2*a+1) (by omega)⟩

end
end Max.Hypotheses.PolyMax.Projective.Moments.Level

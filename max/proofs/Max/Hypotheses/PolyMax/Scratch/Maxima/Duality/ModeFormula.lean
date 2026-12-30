import Max.Hypotheses.PolyMax.Scratch.Maxima.Duality.ModeFit

/-! # A closed scalar interpolation formula for S1

For each permitted configuration of slopes the two gradient coefficients
determine the entire candidate. Its two values and four derivatives are
already correct. One must find a nonzero direction whose kernel is
nonnegative on the plane off the diagonal. This is an open sign problem.
-/

namespace Max.Hypotheses.PolyMax.Scratch.Maxima.Duality.ModeFormula

open ModeContact ModeChord ModeHermite ModeFit ModeGeneric Exclusion
open Angular (Weights)

set_option autoImplicit false
noncomputable section

variable {p q r s m n : ℝ} {W : Weights}

theorem unique (pr : p ≠ r) (qs : q ≠ s) (nz : det p q r s ≠ 0)
    (h : Touch W p q) (g : Touch W r s) : candidate W.m W.n p q r s = W := by
  obtain ⟨a,b⟩ := solve (values h g) nz
  have fr : block W.m W.n p q r s (left W p) (left W r) = ⟨W.a,W.b,W.c⟩ := by
    rw [block,tang,tang,← h.first,← g.first,left,scaled]
    exact recover pr _ _ _
  have gr : block W.m W.n q p s r (right W q) (right W s) = ⟨W.u,W.v,W.w⟩ := by
    rw [block,tang,tang,← h.second,← g.second,right,scaled]
    exact recover qs _ _ _
  have h₁ : -cost W.m W.n p q - left W p = right W q := by rw [← h.value]; ring
  have h₂ : -cost W.m W.n r s - left W r = right W s := by rw [← g.value]; ring
  rw [candidate,← a,← b,build]
  simp only [h₁,h₂,fr,gr]

theorem nonzero : vector (candidate m n p q r s) ≠ 0 ↔ m ≠ 0 ∨ n ≠ 0 := by
  constructor
  · intro ne
    by_contra! h
    obtain ⟨rfl,rfl⟩ := h
    apply ne
    funext i
    fin_cases i <;>
      simp [vector,candidate,build,block,fit,tang,first,last,rhs₂,rhs,load,cost,slope,curve]
  rintro (hm | hn) z
  · exact hm (congrFun z 0)
  exact hn (congrFun z 1)

theorem exact_fit (pr : p ≠ r) (qs : q ≠ s) (nz : det p q r s ≠ 0) (m n : ℝ) :
    Touch (candidate m n p q r s) p q ∧ Touch (candidate m n p q r s) r s :=
  hits pr qs (solved _ _ nz)

/-- The two zero equations have been eliminated from the support problem. -/
theorem fixed (pq : p ≠ q) (rs : r ≠ s) (pr : p ≠ r) (qs : q ≠ s)
    (nz : det p q r s ≠ 0) :
    (∃ W, Support W p q r s) ↔ ∃ m n : ℝ, (m ≠ 0 ∨ n ≠ 0) ∧
      ∀ x y, x ≠ y → 0 ≤ kernel (candidate m n p q r s) x y := by
  constructor
  · rintro ⟨W,h⟩
    obtain ⟨u,v⟩ := both h pq rs
    have e := unique pr qs nz u v
    exact ⟨W.m,W.n,nonzero.mp (by rw [e]; exact h.ne),by rw [e]; exact h.all⟩
  rintro ⟨m,n,ne,h⟩
  obtain ⟨u,v⟩ := exact_fit pr qs nz m n
  exact ⟨_,nonzero.mpr ne,add_eq_zero_iff_eq_neg.mpr u.value,
    add_eq_zero_iff_eq_neg.mpr v.value,h⟩

/-- Open sign problem with one two-dimensional direction to be chosen. -/
def Formula : Prop :=
  ∀ p q r s : ℝ, p ≠ q → r ≠ s → (p - r) * (q - s) < 0 → witness p q r s ≠ 0 →
    ∃ m n : ℝ, (m ≠ 0 ∨ n ≠ 0) ∧ ∀ x y, x ≠ y → 0 ≤ kernel (candidate m n p q r s) x y

theorem formula_iff : Separates ↔ Formula := by
  rw [regular_iff]
  have sep {p q r s : ℝ} (h : (p - r) * (q - s) < 0) : p ≠ r ∧ q ≠ s :=
    ⟨sub_ne_zero.mp (left_ne_zero_of_mul h.ne),sub_ne_zero.mp (right_ne_zero_of_mul h.ne)⟩
  exact ⟨fun h p q r s a b c nz =>
    (fixed a b (sep c).1 (sep c).2 (invertible nz)).mp (h p q r s a b c nz),
    fun h p q r s a b c nz =>
    (fixed a b (sep c).1 (sep c).2 (invertible nz)).mpr (h p q r s a b c nz)⟩

end
end Max.Hypotheses.PolyMax.Scratch.Maxima.Duality.ModeFormula

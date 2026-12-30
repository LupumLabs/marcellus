import Max.Hypotheses.PolyMax.Scratch.Resolution.HeightApolloniusCoprime

/-! # Factoring a position equation and finding live real points

For an irreducible equation, any additional polynomial test of
bounded degree either holds on the entire hypersurface or cuts only
polynomially many occupied positions. In particular one fixed partial
derivative of the equation is nonzero outside a bounded exception.
-/

namespace Max.Hypotheses.PolyMax.Scratch.Resolution.HeightApolloniusFactors

open HeightApolloniusJet HeightApolloniusCoprime HeightApolloniusThin
open HeightApolloniusRestriction MvPolynomial Set

set_option autoImplicit false
noncomputable section

variable {n d : ℕ} {p : Fin n → Space} {q : Fin n → ℝ} {L : Finset (Fin n)}
  {S : Set Space} {P Q : Poly}

def zeroSet (P : Poly) := {x : Space | read x P = 0}

theorem positive (h : Irreducible P) : 0 < P.totalDegree := by
  by_contra! zero
  have e := totalDegree_eq_zero_iff_eq_C.mp (Nat.eq_zero_of_le_zero zero)
  have nz : P.coeff 0 ≠ 0 := fun z => h.ne_zero (by rw [e,z,map_zero])
  exact h.not_isUnit (e.symm ▸ (isUnit_iff_ne_zero.mpr nz).map C)

theorem factors (hp : P ≠ 0) :
    ∃ F : Finset Poly, F.card ≤ P.totalDegree ∧
      (∀ A ∈ F, Irreducible A ∧ A ∣ P) ∧
      ∀ x ∈ zeroSet P, ∃ A ∈ F, x ∈ zeroSet A := by
  classical
  induction P using UniqueFactorizationMonoid.induction_on_prime with
  | h₁ => exact (hp rfl).elim
  | h₂ P u =>
    exact ⟨∅,by simp,by simp,fun x h => False.elim ((u.map (read x)).ne_zero h)⟩
  | h₃ P A nz ir ih =>
    obtain ⟨F,size,good,hit⟩ := ih nz
    refine ⟨insert A F,?_,?_,?_⟩
    · rw [totalDegree_mul_of_isDomain ir.ne_zero nz]
      have := positive ir.irreducible
      exact (Finset.card_insert_le ..).trans (by omega)
    · intro B h
      rcases Finset.mem_insert.mp h with rfl | h
      · exact ⟨ir.irreducible,dvd_mul_right ..⟩
      exact ⟨(good _ h).1,dvd_mul_of_dvd_right (good _ h).2 _⟩
    intro x hx
    change read x (A*P) = 0 at hx
    rw [map_mul,mul_eq_zero] at hx
    rcases hx with h | h
    · exact ⟨A,Finset.mem_insert_self ..,h⟩
    obtain ⟨B,m,e⟩ := hit x h
    exact ⟨B,Finset.mem_insert_of_mem m,e⟩

theorem restrict (ev : Population p q L S) {U : Set Space} (sub : U ⊆ S) :
    Population p q L U := fun x h => ev x (sub h)

theorem cut (ev : Population p q L S) (ir : Irreducible P) (dp : P.totalDegree ≤ d)
    (dq : Q.totalDegree ≤ d) (nd : ¬ P ∣ Q) :
    (S ∩ zeroSet P ∩ zeroSet Q).encard ≤ price d n L.card := by
  have nz : Q ≠ 0 := fun h => nd (by rw [h]; exact dvd_zero P)
  exact mixed (P := P) (Q := Q) ⟨ir.ne_zero,dp,fun _ h => h.1.2⟩
    ⟨nz,dq,fun _ h => h.2⟩ (ir.isRelPrime_iff_not_dvd.mpr nd)
    (restrict ev (fun _ h => h.1.1))

theorem smooth_part (ev : Population p q L S) (ir : Irreducible P)
    (dp : P.totalDegree ≤ d) :
    ∃ j, (S ∩ zeroSet P ∩ zeroSet (pderiv j P)).encard ≤ price d n L.card := by
  obtain ⟨j,ne,deg⟩ := HarmonicForm.exists_partial (positive ir)
  refine ⟨j,cut ev ir dp (by omega) (fun h => ?_)⟩
  have := totalDegree_le_of_dvd_of_isDomain h ne
  omega

end
end Max.Hypotheses.PolyMax.Scratch.Resolution.HeightApolloniusFactors

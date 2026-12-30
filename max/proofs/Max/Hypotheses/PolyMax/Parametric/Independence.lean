import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import Mathlib.Data.Finsupp.Encodable
import Max.Hypotheses.PolyMax.Basic
import Max.Hypotheses.PolyMax.Parametric.Relations

/-! # Algebraic independence along a generic translated path

A single translation suffices at every real time. Two dependent
coordinates outside an independent base would impose two simultaneous
regular equations from a countable collection.
-/

namespace Max.Hypotheses.PolyMax.Parametric

open Set Filter MeasureTheory Relation

set_option autoImplicit false
noncomputable section

variable {ι E : Type} [Fintype ι] [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

theorem ae_independent (μ : Measure E) [μ.IsAddHaarMeasure] (L : E →L[ℝ] (ι → ℝ))
    (onto : Function.Surjective L) (path : ℝ → E) (sm : ContDiff ℝ 1 path) :
    ∀ᵐ a ∂μ, ∀ t, ∃ s : Set ι,
      Fintype.card ι ≤ s.ncard + 1 ∧ AlgebraicIndepOn ℚ (L (a + path t)) s := by
  classical
  letI (s : Set ι) : Countable (Equation s) := by
    haveI : Countable (MvPolynomial s ℚ) := inferInstanceAs (Countable ((s →₀ ℕ) →₀ ℚ))
    haveI : Countable (AddMonoidAlgebra (MvPolynomial s ℚ) ℕ) :=
      inferInstanceAs (Countable (ℕ →₀ MvPolynomial s ℚ))
    exact Polynomial.toFinsupp_injective.countable
  filter_upwards [ae_all_iff.mpr (fun s : Set ι => ae_all_iff.mpr (fun i : ι =>
    ae_all_iff.mpr (fun j : ι => ae_all_iff.mpr (fun p : Equation s =>
      ae_all_iff.mpr (fun q : Equation s => avoid μ L onto sm i j p q)))))] with a ok t
  obtain ⟨s,ind,rel⟩ := basis (L (a + path t))
  refine ⟨s,?_,ind⟩
  have small : sᶜ.ncard ≤ 1 := by
    apply (ncard_le_one_iff (toFinite _)).mpr
    intro i j hi hj
    obtain ⟨p,r,h⟩ := rel i hi
    obtain ⟨q,w,k⟩ := rel j hj
    exact ok s i j p q t hi hj r h w k
  have eq := ncard_add_ncard_compl s
  rw [Nat.card_eq_fintype_card] at eq
  omega

/-- At most one of the 3n position coordinates is lost along the path. -/
theorem ae_algebraicIndependent {n : ℕ} (path : ℝ → Fin n → Space)
    (sm : ContDiff ℝ 1 path) :
    ∀ᵐ a : Fin n → Space ∂volume, ∀ t, ∃ s : Set (Fin n × Fin 3),
      3*n ≤ s.ncard + 1 ∧
      AlgebraicIndependent ℚ (fun i : s => (a+path t) i.val.1 i.val.2) := by
  let L : (Fin n → Space) →ₗ[ℝ] (Fin n × Fin 3 → ℝ) :=
    { toFun := fun p i => p i.1 i.2
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  have onto : Function.Surjective L.toContinuousLinearMap :=
    fun z => ⟨fun i => WithLp.toLp 2 fun j => z (i,j),rfl⟩
  filter_upwards [ae_independent volume L.toContinuousLinearMap onto path sm] with a h t
  obtain ⟨s,hs,ind⟩ := h t
  exact ⟨s,by simpa [Nat.mul_comm] using hs,ind⟩

end
end Max.Hypotheses.PolyMax.Parametric

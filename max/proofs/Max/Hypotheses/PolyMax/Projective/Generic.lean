import Max.Hypotheses.PolyMax.Projective.Derivative
import Max.Hypotheses.PolyMax.Projective.Generic.Encode
import Mathlib.MeasureTheory.Function.Jacobian

/-! # Generic row regularity for all ordered solutions

At a bad tuple the nonzero slots and their conjugates impose one real
linear constraint per distinct value on the common weights. A zero slot
or a stationary row supplies another constraint. The exceptional
coefficients therefore lie in a finite union of differentiable images
of subsets of coordinate hyperplanes.
-/

namespace Max.Hypotheses.PolyMax.Projective

open Filter MeasureTheory Finset
open scoped Classical ComplexConjugate

set_option autoImplicit false
noncomputable section

variable {n b : ℕ} {d : Fin n → ℝ}

namespace Generic

private theorem plane_null (o : Fin n) : volume {t : Fin n → ℝ | t o = 0} = 0 := by
  let p : (Fin n → ℝ) →ₗ[ℝ] ℝ := LinearMap.proj o
  apply Measure.addHaar_submodule volume (LinearMap.ker p)
  intro eq
  have h : (1 : Fin n → ℝ) ∈ LinearMap.ker p := eq.symm ▸ Submodule.mem_top
  exact one_ne_zero (α := ℝ) h

private theorem ae_avoid (o : Fin n) (g : (Fin n → ℝ) → Fin n → ℝ) :
    ∀ᵐ c : Fin n → ℝ, ∀ t, t o = 0 → DifferentiableAt ℝ g t → g t ≠ c := by
  let S := {t | t o = 0 ∧ DifferentiableAt ℝ g t}
  have null : volume (g '' S) = 0 :=
    addHaar_image_eq_zero_of_differentiableOn_of_addHaar_eq_zero volume
      (fun _ ht => ht.2.differentiableWithinAt)
      (measure_mono_null (fun _ ht => ht.1) (plane_null o))
  have out : ∀ᵐ c, c ∉ g '' S := ae_iff.mpr (by simpa only [not_not, Set.setOf_mem_eq] using null)
  filter_upwards [out] with c hc t h0 diff eq
  exact hc ⟨t,⟨h0,diff⟩,eq⟩

private theorem ae_charts (d : Fin n → ℝ) (r : Fin b → ℝ) :
    ∀ᵐ c : Fin n → ℝ, ∀ (U : Finset (Fin n)) (o : Fin n) (ρ : U → U) (a : Option U)
        (f : Fin b → Option U) (t : Fin n → ℝ),
      t o = 0 → DifferentiableAt ℝ (chart d r U o ρ a f) t → chart d r U o ρ a f t ≠ c :=
  ae_all_iff.mpr fun U => ae_all_iff.mpr fun o => ae_all_iff.mpr fun ρ =>
    ae_all_iff.mpr fun a => ae_all_iff.mpr fun f => ae_avoid o (chart d r U o ρ a f)

end Generic

open Generic

/-- Outside a volume-null set of coefficient vectors all ordered solutions
avoid zero and all rows have nonzero slope with their weights held fixed.
No ordering of the distinct nodes or restriction on the exponents is needed. -/
theorem ae_regular [NeZero n] (hd : Function.Injective d) (r : Fin b → ℝ) :
    ∀ᵐ c : Fin n → ℝ, (∀ j, c j ≠ 0) ∧ ∀ y : Fin b → ℂ,
      NoPole d y → system d c r y = 0 →
      ∀ i, slope d (weights d c r y) y i ≠ 0 ∧ y i ≠ 0 := by
  have coeff : ∀ᵐ c : Fin n → ℝ, ∀ j, c j ≠ 0 :=
    ae_all_iff.mpr fun j => ae_iff.mpr (by simpa using plane_null j)
  filter_upwards [coeff,ae_charts d r] with c nz avoid
  refine ⟨nz,?_⟩
  intro y hn sol i
  let w := weights d c r y
  let S := ((univ.image y) ∪ (univ.image fun j => conj (y j))).erase 0
  have mem (z : ℂ) : z ∈ S ↔ z ≠ 0 ∧ ((∃ j, y j = z) ∨ ∃ j, conj (y j) = z) := by
    simp [S]
  have cover (j) (hj : y j ≠ 0) : y j ∈ S := (mem _).mpr ⟨hj,.inl ⟨j,rfl⟩⟩
  have closed (z) (hz : z ∈ S) : conj z ∈ S := by
    obtain ⟨ne,h⟩ := (mem z).mp hz
    refine (mem _).mpr ⟨by simpa using ne,?_⟩
    rcases h with ⟨j,rfl⟩ | ⟨j,rfl⟩
    · exact .inr ⟨j,rfl⟩
    exact .inl ⟨j,by simp⟩
  have roots (j) : Root d w (y j) := ⟨hn j,congrFun sol j⟩
  have hs (z) (hz : z ∈ S) : Root d w z := by
    rcases ((mem z).mp hz).2 with ⟨j,rfl⟩ | ⟨j,rfl⟩
    · exact roots j
    exact ⟨hn.conj_right j,by rw [← conj_row,(roots j).2,map_zero]⟩
  have nw : ∃ j, w j ≠ 0 := ⟨0,mul_ne_zero (nz 0) (prod_factor_ne hn r 0)⟩
  by_contra bad
  have repeated (h : y i ∈ S) : cross d w (y i) (y i) = 0 := by
    by_contra ne
    exact bad ⟨ne,((mem _).mp h).1⟩
  obtain ⟨U,o,ρ,a,f,t,ht,diff,eq⟩ :=
    in_chart hd hn nw (c := c) (r := r) rfl hs (roots i) closed cover (cover i) repeated
  exact avoid U o ρ a f t ht diff eq

end
end Max.Hypotheses.PolyMax.Projective

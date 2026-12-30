import Max.Hypotheses.PolyMax.Annulus.Path.Bounds

/-! # A path test on any subset of labels -/

namespace Max.Hypotheses.PolyMax.Annulus

open Filter Topology Set
open scoped ComplexConjugate

set_option autoImplicit false
noncomputable section

variable {m n : ℕ}

open scoped Classical in
/-- Every sign choice on a selected path has the same number of extensions. -/
theorem restrict_sum {u : Fin m → Fin n} (hu : Function.Injective u)
    (f : (Fin m → Bool) → ℝ) :
    ∑ s : Fin n → Bool, f (s ∘ u) = 2^(n-m) * ∑ s, f s := by
  let P (i) := i ∈ range u
  let a := Equiv.piEquivPiSubtypeProd P (fun _ => Bool)
  let b := Equiv.arrowCongr (Equiv.ofInjective u hu).symm (Equiv.refl Bool)
  let E := a.trans (Equiv.prodCongr b (Equiv.refl _))
  have size : Fintype.card {i // ¬P i} = n-m := by
    rw [Fintype.card_subtype_compl,Fintype.card_fin]
    have card : Fintype.card {i // P i} = m :=
      (Fintype.card_congr (Equiv.ofInjective u hu)).symm.trans (Fintype.card_fin _)
    rw [card]
  have sum := Equiv.sum_comp E (fun w => f w.1)
  rw [Fintype.sum_prod_type] at sum
  have apply (s) : (E s).1 = s ∘ u := by funext i; rfl
  simpa [apply,Fintype.card_fun,size,Finset.mul_sum] using sum

/-- Unused signs simply repeat the sum on the selected labels. -/
theorem restricted_upper {u : Fin m → Fin n} (hu : Function.Injective u)
    {r : Fin n → ℂ} (nz : ∀ i, r i ≠ 0) {E : ℝ} (bound : Path.variation (r ∘ u) ≤ E) :
    ∑ s, ‖Path.weight (Path.flip s r ∘ u)‖^2 ≤ 2^n * (2^(m-1) * Real.exp E) := by
  have le := Fintype.card_le_of_injective _ hu
  rw [Fintype.card_fin,Fintype.card_fin] at le
  have add : n-m+m = n := Nat.sub_add_cancel le
  have eq := restrict_sum hu (fun s => ‖Path.weight (Path.flip s (r ∘ u))‖^2)
  refine eq.le.trans ?_
  refine (mul_le_mul_of_nonneg_left (Path.upper (fun i => nz (u i)) bound)
    (by positivity : 0 ≤ (2:ℝ)^(n-m))).trans_eq ?_
  rw [mul_assoc ((2:ℝ)^m),← mul_assoc,← pow_add,add]

end
end Max.Hypotheses.PolyMax.Annulus

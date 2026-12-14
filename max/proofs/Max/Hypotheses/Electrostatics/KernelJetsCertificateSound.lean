import Max.Hypotheses.Electrostatics.KernelJetsCertificateGeometry
import Max.Hypotheses.Electrostatics.KernelJetsResidual

/-! # Soundness of the strip certificate checker -/

namespace Max.Hypotheses.Electrostatics.SpherePolynomial.RepresentedKernel.Meridian.Certificate

set_option autoImplicit false
noncomputable section

open JetControl Cubic
open scoped RealInnerProductSpace

private abbrev Index (xs : List Site) := Fin xs.length × Perm

private theorem sum_get (xs : List Site) (f : Site → ℤ) :
    (∑ i, (f (xs.get i) : ℝ)) = ((xs.map f).sum : ℝ) := by
  have eq : xs.map f = List.ofFn (f ∘ xs.get) := by
    rw [← List.map_ofFn, List.ofFn_get]
  rw [eq, List.sum_ofFn, Int.cast_sum]
  rfl

private theorem moment_sum {xs : List Site} (f : Site → ℤ)
    (g : Index xs → ℝ) (d : ℝ)
    (h : ∀ i, d * g i = (f (xs.get i.1) : ℝ)) :
    d * ∑ i, g i = (Fintype.card Perm : ℝ) * ((xs.map f).sum : ℝ) := by
  rw [Finset.mul_sum]
  simp only [h, Fintype.sum_prod_type, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
    ← Finset.mul_sum, sum_get]

private def mass {xs : List Site} (i : Index xs) : ℝ := (xs.get i.1).w

private def site {xs : List Site} (hv : ∀ i, valid (xs.get i) = true) (i : Index xs) :
    UnitNode Ambient :=
  node (point (xs.get i.1) (hv i.1)) i.2

private theorem row_sum {xs : List Site} {n : ℕ} (he : Even n)
    (hv : ∀ i, valid (xs.get i) = true) (i : Index xs) :
    (n.factorial : ℝ) * 5120 ^ n *
        (∑ k, mass k * (poly n).eval ⟪(site hv i).val, (site hv k).val⟫) =
      8 * (row n (xs.get i.1) xs : ℝ) := by
  rw [Fintype.sum_prod_type, row, ← sum_get, Finset.mul_sum, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j _
  simp only [mass, site, ← Finset.mul_sum, Int.cast_mul, Int.cast_natCast]
  rw [mul_left_comm, mul_left_comm (8 : ℝ)]
  exact congrArg (fun t : ℝ => (xs.get j).w * t) (entry_spec he _ _ (hv i.1) (hv j) i.2)

/-- A successful integer check in even degree supplies all the finite witness
conditions. Every checked row vanishes, so the full weighted Gram sum does too. -/
theorem sound {j : ℕ} {xs : List Site} (he : Even (j+1))
    (hc : check (j+1) xs = true) : Nonempty (OuterWitness j) := by
  simp only [check, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at hc
  obtain ⟨⟨⟨hv, hr⟩, hp⟩, hz⟩ := hc
  have valid_get (i : Fin xs.length) := hv (xs.get i) (xs.get_mem i)
  let e := (Fintype.equivFin (Index xs)).symm
  refine ⟨⟨_, fun i => site valid_get (e i), fun i => mass (e i),
    fun i => weight_pos _ (valid_get (e i).1),
    fun i => on_strip _ (valid_get (e i).1) (e i).2, ?_, ?_,
    poly (j+1), poly_eigen _, poly_degree _, poly_one _, ?_⟩⟩
  · rw [e.sum_comp (fun i => mass i * R (site valid_get i).val)]
    apply mul_left_cancel₀ (by norm_num : (5120 : ℝ) ^ 2 ≠ 0)
    unfold mass site
    rw [moment_sum horizontal _ _ (fun i => moment_R _ (valid_get i.1) i.2),
      hr, Int.cast_zero, mul_zero, mul_zero]
  · rw [e.sum_comp (fun i => mass i * P₄ ((site valid_get i).val 2))]
    apply neg_of_mul_neg_right _ (by norm_num : (0 : ℝ) ≤ 8 * 5120 ^ 2)
    unfold mass site
    rw [moment_sum fourth _ _ (fun i => moment_P _ (valid_get i.1) i.2)]
    exact mul_neg_of_pos_of_neg (by exact_mod_cast Fintype.card_pos (α := Perm))
      (by exact_mod_cast hp)
  · apply Finset.sum_eq_zero
    intro i _
    rw [e.sum_comp (fun k =>
      mass k * (poly (j+1)).eval ⟪(site valid_get (e i)).val, (site valid_get k).val⟫)]
    apply mul_eq_zero_of_right
    apply mul_left_cancel₀ (show ((j+1).factorial : ℝ) * 5120 ^ (j+1) ≠ 0 by positivity)
    rw [row_sum he, hz _ (xs.get_mem _), Int.cast_zero, mul_zero, mul_zero]

end
end Max.Hypotheses.Electrostatics.SpherePolynomial.RepresentedKernel.Meridian.Certificate

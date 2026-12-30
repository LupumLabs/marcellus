import Max.Hypotheses.PolyMax.MarkedSite.Freezing.Product
import Max.Hypotheses.PolyMax.MarkedSite.Physical

/-! # Integer certificates from the section inequalities

When the numerator contains strictly fewer factors overall we can
make the degree defect exactly one and recover the affine center.
Equal totals instead freeze the quotient of distance products.
-/

namespace Max.Hypotheses.PolyMax.MarkedSite.Freezing

open Electrostatics Set

set_option autoImplicit false
noncomputable section

variable {ι κ : Type*} [Fintype ι] [Fintype κ]
  {p : ι → Space} {q : ι → ℝ} {α β : ι → ℕ}

/-- The strict reverse total inequality forces the entire complex
parameter locus to be finite. -/
theorem finite_parameters [Nonempty ι] (e : OrthonormalBasis κ ℝ Space)
    (hp : Function.Injective p) (hq : ∀ i, q i ≠ 0) (dom : Dominates p q α β)
    (less : ∑ i, α i < ∑ i, β i) : {r | ∃ u, Sheet e p q r u}.Finite := by
  classical
  obtain ⟨j⟩ := ‹Nonempty ι›
  let d := (∑ i, β i) - (∑ i, α i) - 1
  let a (i) := α i + if i = j then d else 0
  have more : Dominates p q a β := fun A hA => (dom A hA).trans
    (Finset.sum_le_sum fun i _ => Nat.le_add_right (α i) _)
  have deg : 1 + ∑ i, a i = ∑ i, β i := by
    simp only [a,Finset.sum_add_distrib,Finset.sum_ite_eq',Finset.mem_univ,if_true]
    unfold d
    omega
  let D (r) := form e p a r / form e p β r
  let f (r : Key κ → ℂ) (s : Key κ) := r s ^ 1 * D r
  refine Set.Finite.of_injOn (f := f) ?_ ?_
    (Set.Finite.pi' fun s => finite_form e hp hq more s 1 deg)
  · rintro r ⟨u,sol⟩ s
    exact ⟨r,u,sol,rfl⟩
  · rintro r ⟨u,sol⟩ t ⟨w,other⟩ eq
    have same : D r = D t := by
      simpa only [f,pow_one,sol.1.unit,other.1.unit,one_mul] using congrFun eq none
    have ne : D t ≠ 0 := div_ne_zero (monomial_ne a (other.ne hq)) (monomial_ne β (other.ne hq))
    funext s
    exact mul_right_cancel₀ ne (by simpa only [f,pow_one,same] using congrFun eq s)

variable (e : OrthonormalBasis κ ℝ Space)

theorem real_gap (x y : Space) :
    gap e (encode e (x,‖x‖^2)) y = ((dist x y ^ 2 : ℝ) : ℂ) := by
  refine (gap_encode e (fun _ : Unit => y) (x,‖x‖^2) ()).trans ?_
  simp only [profile,dist_eq_norm,norm_sub_sq_real]
  congr 1
  ring

theorem physical {x : Space} (hx : Exceptional p q x) (zero : Kelvin.potential p q x = 0) :
    Sheet e p q (encode e (x,‖x‖^2)) (fun i => (weight p q x i : ℂ)) := by
  have rel := ((exceptional_iff p q x).mp hx).2
  have sol := lift_of_profile e (q := fun i => q i ^ 2) (k := 2) (l := 3)
    (z := (x,‖x‖^2)) (cone := True) (level := True) rel (by
      intro i
      have eq : profile p (x,‖x‖^2) i = dist x (p i)^2 := by
        simp only [profile,dist_eq_norm,norm_sub_sq_real]
        ring
      rw [eq,weight_sq (hx.1.1 i)]) (fun _ => rfl) (by
      intro _
      simpa only [dist_zero_right,mul_comm (weight p q x _)] using
        (Kelvin.second_moment hx 0).trans zero)
  simpa only [Sheet,Complex.ofReal_pow] using sol

/-- An integer certificate for finiteness of all zero-potential equilibria. -/
theorem finite_of_deficit (hp : Function.Injective p) (hq : ∀ i, q i ≠ 0)
    (dom : Dominates p q α β) (less : ∑ i, α i < ∑ i, β i) :
    {x | Equilibrium p q x ∧ Kelvin.potential p q x = 0}.Finite := by
  haveI : Nonempty ι := by
    by_contra empty
    haveI := not_nonempty_iff.mp empty
    simp at less
  let e := stdOrthonormalBasis ℝ Space
  have small : {x | Exceptional p q x ∧ Kelvin.potential p q x = 0}.Finite := by
    refine Set.Finite.of_injOn (f := fun x => encode e (x,‖x‖^2)) ?_ ?_
      (finite_parameters e hp hq dom less)
    · exact fun x hx => ⟨_,physical e hx.1 hx.2⟩
    · exact fun _ _ _ _ h => congrArg Prod.fst (encode_injective e h)
  refine ((finite_nonexceptional hp hq).union small).subset ?_
  rintro x ⟨hx,hz⟩
  by_cases nz : ∑ i, weight p q x i ≠ 0
  · exact .inl ⟨hx,nz⟩
  exact .inr ⟨⟨hx,not_ne_iff.mp nz⟩,hz⟩

/-- Equal total exponents force the quotient of physical squared
distance products to take finitely many values. -/
theorem finite_product [Nonempty ι] (hp : Function.Injective p) (hq : ∀ i, q i ≠ 0)
    (dom : Dominates p q α β) (same : ∑ i, α i = ∑ i, β i) :
    ((fun x => (∏ i, (dist x (p i) ^ 2) ^ α i) / ∏ i, (dist x (p i) ^ 2) ^ β i) ''
      {x | Exceptional p q x ∧ Kelvin.potential p q x = 0}).Finite := by
  let e := stdOrthonormalBasis ℝ Space
  apply Set.Finite.of_injOn (f := Complex.ofReal) _ Complex.ofReal_injective.injOn
    (finite_form e hp hq dom none 0 (by simpa only [zero_add] using same))
  rintro _ ⟨x,⟨hx,hz⟩,rfl⟩
  refine ⟨_,_,physical e hx hz,?_⟩
  simp only [form,monomial,real_gap,pow_zero,one_mul,Complex.ofReal_div,Complex.ofReal_prod,
    Complex.ofReal_pow]

end
end Max.Hypotheses.PolyMax.MarkedSite.Freezing

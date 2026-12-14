import Max.Contact.UnilateralFrictionTwoSiteExterior
import Max.Contact.UnilateralFrictionTwoSiteScalar

/-! Rational witnesses for every real-feasible rational two-site layout. -/

namespace Max.UnilateralFrictionTwoSiteRationality

open TransferRigidMotion UnilateralFrictionScatter UnilateralFrictionSynthesis
  UnilateralFrictionTwoSite UnilateralFrictionTwoSiteScalar UnilateralWrenchEnergy

set_option autoImplicit false

private def swapSources {T : Type*} (values : Fin 2 → T) : Fin 2 → T :=
  fun i => values i.rev

private theorem swapSources_twice {T : Type*} (values : Fin 2 → T) :
    swapSources (swapSources values) = values := by
  funext i
  exact congrArg values (Fin.rev_rev i)

private theorem sum_swapSources {T : Type*} [AddCommMonoid T] (values : Fin 2 → T) :
    ∑ i, swapSources values i = ∑ i, values i := by
  rw [Fin.sum_univ_two, Fin.sum_univ_two]
  change values 1 + values 0 = values 0 + values 1
  exact add_comm _ _

private theorem feasible_swap {K : Type*} [Ring K] [LE K] {μ : K} {ν : Fin 2 → K}
    {p : Fin 2 → Vec3 K} {q : Vec3 K} {A : Fin 2 → Block K} (h : Feasible μ ν p q A) :
    Feasible μ (swapSources ν) (swapSources p) q (swapSources A) := by
  refine ⟨(sum_swapSources A).trans h.1, ?_, fun i => h.2.2 i.rev⟩
  exact (sum_swapSources (fun i => momentMatrix (p i) * A i)).trans h.2.1

private theorem swap_real_witness (μ : ℚ) (ν : Fin 2 → ℚ) (p : Fin 2 → Vec3 ℚ) (q : Vec3 ℚ)
    {A : Fin 2 → Block ℝ} (valid : Feasible (μ : ℝ) (fun i => (ν i : ℝ))
      (fun i => realPoint (p i)) (realPoint q) A) :
    ∃ A : Fin 2 → Block ℝ, Feasible (μ : ℝ) (fun i => ((swapSources ν) i : ℝ))
      (fun i => realPoint ((swapSources p) i)) (realPoint q) A := by
  refine ⟨swapSources A, ?_⟩
  change Feasible (μ : ℝ) (swapSources (fun i => (ν i : ℝ)))
    (swapSources (fun i => realPoint (p i))) (realPoint q) (swapSources A)
  exact feasible_swap valid

private theorem return_to_source_order (μ : ℚ) (ν : Fin 2 → ℚ) (p : Fin 2 → Vec3 ℚ) (q : Vec3 ℚ)
    (h : ∃ R : Fin 2 → Block ℚ, Feasible (μ : ℝ) (fun i => ((swapSources ν) i : ℝ))
      (fun i => realPoint ((swapSources p) i)) (realPoint q) (fun i => realMatrix (R i))) :
    ∃ R : Fin 2 → Block ℚ, Feasible (μ : ℝ) (fun i => (ν i : ℝ))
      (fun i => realPoint (p i)) (realPoint q) (fun i => realMatrix (R i)) := by
  obtain ⟨R, valid⟩ := h
  have swapped := feasible_swap valid
  change Feasible _ (swapSources (swapSources (fun i => (ν i : ℝ))))
    (swapSources (swapSources (fun i => realPoint (p i)))) _ (fun i => realMatrix (swapSources R i)) at swapped
  exact ⟨swapSources R, by simpa only [swapSources_twice] using swapped⟩

private theorem share_on_normal (p : Fin 2 → Vec3 ℚ) (q : Vec3 ℚ) (α : ℚ)
    (normal : p 0 0 ≠ p 1 0) (line : q - p 1 = α • (p 0 - p 1)) :
    (q 0 - p 1 0) / (p 0 0 - p 1 0) = α ∧
      (q 0 - p 0 0) / (p 1 0 - p 0 0) = 1 - α := by
  have normal_eq := congrFun line 0
  change q 0 - p 1 0 = α * (p 0 0 - p 1 0) at normal_eq
  refine ⟨(div_eq_iff (sub_ne_zero.mpr normal)).mpr normal_eq, ?_⟩
  apply (div_eq_iff (sub_ne_zero.mpr normal.symm)).mpr
  linear_combination normal_eq

private theorem rational_two_wide_sites (μ : ℚ) (ν : Fin 2 → ℚ) (p : Fin 2 → Vec3 ℚ) (q : Vec3 ℚ)
    (hμ : 0 < μ) (hν : ∀ i, 0 < ν i) (normal : p 0 0 ≠ p 1 0)
    (wide₀ : μ ≤ ν 0) (wide₁ : μ ≤ ν 1) {A : Fin 2 → Block ℝ}
    (valid : Feasible (μ : ℝ) (fun i => (ν i : ℝ)) (fun i => realPoint (p i)) (realPoint q) A) :
    ∃ R : Fin 2 → Block ℚ, Feasible (μ : ℝ) (fun i => (ν i : ℝ))
      (fun i => realPoint (p i)) (realPoint q) (fun i => realMatrix (R i)) := by
  have distinct : p 0 ≠ p 1 := fun e => normal (congrFun e 0)
  have distinctReal : realPoint (p 0) ≠ realPoint (p 1) := fun e => distinct (realPoint_injective e)
  obtain ⟨a, _, line, _, _⟩ := (balances_iff_linePair (fun i => realPoint (p i))
    (realPoint q) A distinctReal).mp ⟨valid.1, valid.2.1⟩
  obtain ⟨α, _, rationalLine⟩ := rational_share_of_line p q distinct a line
  obtain ⟨share, reversedShare⟩ := share_on_normal p q α normal rationalLine
  by_cases left : α < 0
  · have outside : (q 0 - p 1 0) / (p 0 0 - p 1 0) < 0 := share.symm ▸ left
    exact rational_exterior_two_site μ ν p q hμ hν normal outside ⟨A, valid⟩
  by_cases right : 1 < α
  · have outside : (q 0 - p 0 0) / (p 1 0 - p 0 0) < 0 := reversedShare.symm ▸ sub_neg.mpr right
    have reversed := rational_exterior_two_site μ (swapSources ν) (swapSources p) q hμ
      (fun i => hν i.rev) normal.symm outside (swap_real_witness μ ν p q valid)
    exact return_to_source_order μ ν p q reversed
  exact rational_scalar_two_site μ ν p q hμ.le α (not_lt.mp left) (not_lt.mp right)
    rationalLine (fun _ => wide₀) (fun _ => wide₁)

/-- For positive rational friction and two registered sites, real feasibility
implies feasibility with rational scatter matrices. -/
theorem rational_two_site (μ : ℚ) (ν : Fin 2 → ℚ) (p : Fin 2 → Vec3 ℚ) (q : Vec3 ℚ)
    (hμ : 0 < μ) (hν : ∀ i, 0 < ν i)
    (h : ∃ A : Fin 2 → Block ℝ, Feasible (μ : ℝ) (fun i => (ν i : ℝ))
      (fun i => realPoint (p i)) (realPoint q) A) :
    ∃ R : Fin 2 → Block ℚ, Feasible (μ : ℝ) (fun i => (ν i : ℝ))
      (fun i => realPoint (p i)) (realPoint q) (fun i => realMatrix (R i)) := by
  by_cases same : p 0 = p 1
  · exact rational_coincident_two_site μ ν p q hμ.le (fun i => (hν i).le) same h
  by_cases tangent : p 0 0 = p 1 0
  · exact rational_tangent_two_site μ ν p q hμ.le (fun i => (hν i).le) same tangent h
  obtain ⟨A, valid⟩ := h
  by_cases wide₀ : μ ≤ ν 0
  · by_cases wide₁ : μ ≤ ν 1
    · exact rational_two_wide_sites μ ν p q hμ hν tangent wide₀ wide₁ valid
    · have reversed := rational_mixed_two_site μ (swapSources ν) (swapSources p) q
        (hν 1) (lt_of_not_ge wide₁) wide₀ (Ne.symm tangent) (swap_real_witness μ ν p q valid)
      exact return_to_source_order μ ν p q reversed
  · have wide₁ : μ ≤ ν 1 := by
      rcases target_le_some_source (μ : ℝ) (fun i => (ν i : ℝ)) (fun i => by exact_mod_cast (hν i).le)
          valid.1 valid.2.2 with first | second
      · exact (wide₀ (by exact_mod_cast first)).elim
      · exact_mod_cast second
    exact rational_mixed_two_site μ ν p q (hν 0) (lt_of_not_ge wide₀) wide₁ tangent ⟨A, valid⟩

end Max.UnilateralFrictionTwoSiteRationality

/-- info: 'Max.UnilateralFrictionTwoSiteRationality.rational_two_site' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.UnilateralFrictionTwoSiteRationality.rational_two_site

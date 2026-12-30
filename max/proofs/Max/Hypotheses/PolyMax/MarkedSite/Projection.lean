import Max.Hypotheses.Electrostatics.ComplexProjection
import Max.Hypotheses.PolyMax.MarkedSite.Compact

/-! # Finiteness of all complex distance parameters

Each ratio of a homogeneous coefficient to the marked gap has finite
or cofinite image by algebraic projection. Compactness excludes the
cofinite case. The first coefficient before taking ratios is one, so
these ratios determine all the coefficients.
-/

namespace Max.Hypotheses.PolyMax.MarkedSite

open Electrostatics Set MvPolynomial
open scoped RealInnerProductSpace

set_option autoImplicit false
noncomputable section

variable {ι κ V : Type*} [Fintype ι] [Fintype κ] [NormedAddCommGroup V]
  [InnerProductSpace ℝ V] (e : OrthonormalBasis κ ℝ V)

/-- Simultaneous complex power equations with arbitrary positive
integer exponents. No relation between the center and the constant
coefficient is imposed. -/
structure Lift (p : ι → V) (c : ι → ℂ) (k l : ℕ) (r : Key κ → ℂ) (u : ι → ℂ) : Prop where
  unit : r none = 1
  balance : Balance p u
  power : ∀ i, u i ^ k * gap e r (p i) ^ l = c i

/-- Variables for the homogeneous gap form and its weights. -/
abbrev Idx (ι κ : Type*) := Key κ ⊕ ι

/-- The gap form as a polynomial in the profile coordinates. -/
def distance (y : V) : MvPolynomial (Idx ι κ) ℂ :=
  X (.inl none) * C ((‖y‖^2 : ℝ) : ℂ) + X (.inl (some none)) -
    2 * ∑ s, X (.inl (some (some s))) * C (⟪e s,y⟫ : ℂ)

omit [Fintype ι] in
theorem eval_distance (v : Idx ι κ → ℂ) (y : V) :
    eval v (distance e y) = gap e (v ∘ Sum.inl) y := by
  simp only [distance,gap,map_sub,map_add,map_mul,map_sum,map_ofNat,eval_X,eval_C,
    Function.comp_apply]

private def equations (p : ι → V) (c : ι → ℂ) (k l : ℕ) : Set (MvPolynomial (Idx ι κ) ℂ) :=
  {X (.inl none) - 1} ∪ {∑ i, X (.inr i)} ∪
    range (fun y : V => ∑ i, X (.inr i) * C (⟪y,p i⟫ : ℂ)) ∪
    range (fun i => X (.inr i) ^ k * distance e (p i) ^ l - C (c i))

variable {p : ι → V} {c : ι → ℂ} {k l : ℕ} {j : ι} {r : Key κ → ℂ} {u : ι → ℂ}

private theorem solution (v : Idx ι κ → ℂ) :
    (∀ f ∈ equations e p c k l, eval v f = 0) ↔
      Lift e p c k l (v ∘ Sum.inl) (v ∘ Sum.inr) := by
  simp only [equations,mem_union,or_imp,forall_and,forall_mem_range,mem_singleton_iff,forall_eq,
    map_sub,map_mul,map_pow,map_sum,map_one,eval_X,eval_C,eval_distance,sub_eq_zero]
  exact ⟨fun h => ⟨h.1.1.1,⟨h.1.1.2,h.1.2⟩,h.2⟩,fun h =>
    ⟨⟨⟨h.unit,h.balance.1⟩,h.balance.2⟩,h.power⟩⟩

private def restricted (p : ι → V) (c : ι → ℂ) (k l : ℕ) (cone level : Prop) :
    Set (MvPolynomial (Idx ι κ) ℂ) :=
  equations e p c k l ∪
    ((range fun _ : cone => X (.inl none) * X (.inl (some none)) -
      ∑ s, X (.inl (some (some s)))^2) ∪
    (range fun _ : level => ∑ i, X (.inr i) * C ((‖p i‖^2 : ℝ) : ℂ)))

variable {cone level : Prop}

private theorem restricted_iff (v : Idx ι κ → ℂ) :
    (∀ f ∈ restricted e p c k l cone level, eval v f = 0) ↔
      Lift e p c k l (v ∘ Sum.inl) (v ∘ Sum.inr) ∧
      Cuts p cone level (v ∘ Sum.inl) (v ∘ Sum.inr) := by
  simp only [restricted,mem_union,or_imp,forall_and,solution,forall_mem_range,
    map_sub,map_mul,map_pow,map_sum,eval_X,eval_C,sub_eq_zero,
    Cuts,Function.comp_apply]

variable {e}

theorem Lift.gap_ne (sol : Lift e p c k l r u) (active : c j ≠ 0)
    (hl : 0 < l) : gap e r (p j) ≠ 0 := by
  intro hz
  exact active (by rw [← sol.power,hz,zero_pow hl.ne',mul_zero])

variable (e)

/-- Rational projection after one additional polynomial equation. The
extra cut may involve both the homogeneous parameters and the weights. -/
theorem projective_test_cofinite_on (D P Q : MvPolynomial (Idx ι κ) ℂ)
    (H : (Key κ → ℂ) → (ι → ℂ) → Prop)
    (cut : ∀ r u, eval (Sum.elim r u) D = 0 ↔ H r u)
    (T : (Key κ → ℂ) → (ι → ℂ) → ℂ)
    (test : ∀ r u, Lift e p c k l r u → Cuts p cone level r u → H r u →
      eval (Sum.elim r u) Q ≠ 0 ∧ eval (Sum.elim r u) P / eval (Sum.elim r u) Q = T r u)
    (inf : {z | ∃ r u, Lift e p c k l r u ∧ Cuts p cone level r u ∧ H r u ∧ T r u = z}.Infinite) :
    {z | ∃ r u, Lift e p c k l r u ∧ Cuts p cone level r u ∧ H r u ∧ T r u = z}ᶜ.Finite := by
  let system := insert D (restricted e p c k l cone level)
  have eq : {z | ∃ r u, Lift e p c k l r u ∧ Cuts p cone level r u ∧ H r u ∧ T r u = z} =
      ComplexProjection.ratioValues system (fun _ : Unit => 1) P Q := by
    ext z
    constructor
    · rintro ⟨r,u,sol,cuts,h,rfl⟩
      refine ⟨Sum.elim r u,?_,by simp,test r u sol cuts h⟩
      rintro F (rfl|mem)
      · exact (cut r u).mpr h
      exact (restricted_iff e _).mpr ⟨sol,cuts⟩ _ mem
    · rintro ⟨v,hv,_,_,rfl⟩
      obtain ⟨sol,cuts⟩ := (restricted_iff e v).mp
        (fun F mem => hv F (Set.mem_insert_of_mem _ mem))
      have hv' : Sum.elim (v ∘ Sum.inl) (v ∘ Sum.inr) = v := by
        funext i
        cases i <;> rfl
      have h := (cut (v ∘ Sum.inl) (v ∘ Sum.inr)).mp
        (by rw [hv']; exact hv _ (Set.mem_insert _ _))
      exact ⟨_,_,sol,cuts,h,by simpa only [hv'] using (test _ _ sol cuts h).2.symm⟩
  rw [eq] at inf ⊢
  exact ComplexProjection.ratio_cofinite inf

/-- A rational test defined on the full restricted complex lift takes
either finitely many or all but finitely many values. -/
theorem projective_test_cofinite (P Q : MvPolynomial (Idx ι κ) ℂ)
    (T : (Key κ → ℂ) → (ι → ℂ) → ℂ)
    (test : ∀ r u, Lift e p c k l r u → Cuts p cone level r u →
      eval (Sum.elim r u) Q ≠ 0 ∧ eval (Sum.elim r u) P / eval (Sum.elim r u) Q = T r u)
    (inf : {z | ∃ r u, Lift e p c k l r u ∧ Cuts p cone level r u ∧ T r u = z}.Infinite) :
    {z | ∃ r u, Lift e p c k l r u ∧ Cuts p cone level r u ∧ T r u = z}ᶜ.Finite := by
  simpa only [true_and] using projective_test_cofinite_on e 0 P Q (fun _ _ => True)
    (fun _ _ => by simp) T (fun r u sol cuts _ => test r u sol cuts)
    (by simpa only [true_and] using inf)

private theorem finite_ratio (safe : Avoids e p c k l j cone level) (active : c j ≠ 0)
    (hk : 0 < k) (hl : 0 < l) (s : Key κ) :
    {z : ℂ | ∃ r u, Lift e p c k l r u ∧ Cuts p cone level r u ∧ r s / gap e r (p j) = z}.Finite := by
  by_contra inf
  have hf := projective_test_cofinite e (X (.inl s)) (distance e (p j))
    (fun r _ => r s / gap e r (p j)) (by
      intro r u sol _
      rw [eval_distance,eval_X]
      exact ⟨sol.gap_ne active hl,rfl⟩) inf
  obtain ⟨K,compact,bound⟩ := compact_ratio_of_avoids safe s
  have fin : Kᶜ.Finite := by
    apply hf.subset
    apply compl_subset_compl_of_subset
    rintro _ ⟨r,u,sol,cuts,rfl⟩
    have nr : r ≠ 0 := fun hz => zero_ne_one ((congrFun hz none).symm.trans sol.unit)
    have nu : u ≠ 0 := by
      intro hz
      apply active
      rw [← sol.power,hz,Pi.zero_apply,zero_pow hk.ne',zero_mul]
    refine bound _ _ nr nu ⟨sol.balance,fun i => ?_⟩ cuts
    rw [sol.power,sol.power,mul_comm]
  have all := compact.union fin.isCompact
  rw [Set.union_compl_self] at all
  exact (not_compactSpace_iff.mpr (inferInstance : NoncompactSpace ℂ)) ⟨all⟩

/-- Finiteness also holds when the marked gap avoids zero only after
imposing the cone or the second moment equation. -/
theorem finite_parameters_of_avoids (safe : Avoids e p c k l j cone level) (active : c j ≠ 0)
    (hk : 0 < k) (hl : 0 < l) :
    {r | ∃ u, Lift e p c k l r u ∧ Cuts p cone level r u}.Finite := by
  let f (r : Key κ → ℂ) (s : Key κ) := r s / gap e r (p j)
  refine Set.Finite.of_injOn (f := f) ?_ ?_ (Set.Finite.pi' (finite_ratio e safe active hk hl))
  · rintro r ⟨u,sol,cuts⟩ s
    exact ⟨r,u,sol,cuts,rfl⟩
  · rintro r ⟨u,sol,_⟩ t ⟨w,other,_⟩ eq
    have zero := congrFun eq none
    simp only [f,sol.unit,other.unit,one_div,inv_inj] at zero
    funext s
    have es := congrFun eq s
    simp only [f,zero] at es
    exact (div_left_inj' (other.gap_ne active hl)).mp es

variable [FiniteDimensional ℝ V]

/-- Finiteness for the entire complexified parameter set, before any
positivity conditions on the distances. -/
theorem finite_parameters (h : General p j) (active : c j ≠ 0)
    (hk : 0 < k) (hl : 0 < l) : {r | ∃ u, Lift e p c k l r u}.Finite := by
  simpa only [Cuts,IsEmpty.forall_iff,and_self,and_true] using
    finite_parameters_of_avoids e (general_avoids e h active k hl) active hk hl

end
end Max.Hypotheses.PolyMax.MarkedSite

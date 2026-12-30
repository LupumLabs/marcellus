import Max.Hypotheses.Electrostatics.ComplexProjection
import Max.Hypotheses.PolyMax.PlanarFinite.Normalize

/-! # Finite complex projections

A polynomial projection to the complex line is finite or cofinite.
Its compact boundary model yields a closed superset missing a point,
ruling out the cofinite case. The two coordinates play symmetric roles.
-/

namespace Max.Hypotheses.PolyMax.PlanarFinite

open Electrostatics Set MvPolynomial

set_option autoImplicit false
noncomputable section

variable {ι : Type*} [Fintype ι] {a b c : ι → ℂ} {k l : ℕ}

private abbrev Idx (ι : Type*) := Bool ⊕ ι

private def equations (a b c : ι → ℂ) (k l : ℕ) : Set (MvPolynomial (Idx ι) ℂ) :=
  range (fun i => X (.inr i) ^ k * (X (.inl true) - C (a i)) ^ l *
    (X (.inl false) - C (b i)) ^ l - C (c i)) ∪
    {∑ i, X (.inr i) * (X (.inl true) - C (a i))} ∪
    {∑ i, X (.inr i) * (X (.inl false) - C (b i))}

private theorem solution (v : Idx ι → ℂ) :
    (∀ f ∈ equations a b c k l, eval v f = 0) ↔
      Lift a b c k l (v (.inl true)) (v (.inl false)) (v ∘ Sum.inr) := by
  simp only [equations,mem_union,or_imp,forall_and,forall_mem_range,mem_singleton_iff,forall_eq,
    map_sub,map_mul,map_pow,map_sum,eval_X,eval_C,sub_eq_zero]
  exact ⟨fun h => ⟨h.1.1,h.1.2,h.2⟩,fun h => ⟨⟨h.power,h.first⟩,h.second⟩⟩

/-- The first coordinate takes only finitely many values, allowing
zeros among the coefficients and every complex choice of radicals. -/
theorem finite_left (ha : Function.Injective a) (hb : Function.Injective b) (act : ∃ j, c j ≠ 0)
    (hk : 0 < k) (hl : k < 2*l) : {z | ∃ w u, Lift a b c k l z w u}.Finite := by
  obtain ⟨j,live⟩ := act
  let S := ComplexProjection.values (equations a b c k l) 1 (X (.inl true))
  have incl : S ⊆ Boundary.envelope a b c k l j := by
    rintro _ ⟨v,hv,_,rfl⟩
    rw [eval_X]
    exact Boundary.contains ((solution v).mp hv) live hk hl
  have fin : S.Finite := by
    by_contra inf
    have cof := (ComplexProjection.cofinite inf).subset (compl_subset_compl_of_subset incl)
    have clopen : IsClopen (Boundary.envelope a b c k l j) :=
      ⟨Boundary.closed _ _ _ _ _ _,isClosed_compl_iff.mp cof.isClosed⟩
    have eq := clopen.eq_univ ((Set.Infinite.nonempty inf).mono incl)
    exact Boundary.misses ha hb live hk hl (eq.symm ▸ mem_univ _)
  apply fin.subset
  rintro z ⟨w,u,h⟩
  let v : Idx ι → ℂ := Sum.elim (fun d => if d then z else w) u
  exact ⟨v,(solution v).mpr h,by simp,eval_X _⟩

theorem Lift.swap {z w : ℂ} {u : ι → ℂ} (h : Lift a b c k l z w u) :
    Lift b a c k l w z u := by
  refine ⟨fun i => ?_,h.second,h.first⟩
  rw [mul_right_comm,h.power]

theorem finite_pairs (ha : Function.Injective a) (hb : Function.Injective b)
    (act : ∃ j, c j ≠ 0) (hk : 0 < k) (hl : k < 2*l) :
    {v : ℂ × ℂ | ∃ u, Lift a b c k l v.1 v.2 u}.Finite := by
  apply ((finite_left ha hb act hk hl).prod (finite_left hb ha act hk hl)).subset
  rintro ⟨z,w⟩ ⟨u,h⟩
  exact ⟨⟨w,u,h⟩,⟨z,u,h.swap⟩⟩

/-- With all coefficients nonzero, the entire lifted complex system
has a finite zero set. -/
theorem finite_lifts [Nonempty ι] (ha : Function.Injective a) (hb : Function.Injective b)
    (live : ∀ i, c i ≠ 0) (hk : 0 < k) (hl : k < 2*l) :
    {v : (ℂ × ℂ) × (ι → ℂ) | Lift a b c k l v.1.1 v.1.2 v.2}.Finite := by
  obtain ⟨j⟩ := ‹Nonempty ι›
  let fibers (v : ℂ × ℂ) := {u | Lift a b c k l v.1 v.2 u}
  have fin (v : ℂ × ℂ) : (fibers v).Finite := by
    let D (i) := (v.1-a i)^l * (v.2-b i)^l
    have each (i) := Polynomial.finite_setOf_isRoot
      (Polynomial.X_pow_sub_C_ne_zero hk (c i / D i))
    apply (Set.Finite.pi' each).subset
    intro u hu i
    have e : u i ^ k * D i = c i := by unfold D; rw [← mul_assoc,hu.power]
    have nz : D i ≠ 0 := fun eq => live i (by rw [← e,eq,mul_zero])
    simpa [Polynomial.IsRoot,sub_eq_zero] using (eq_div_iff nz).mpr e
  refine ((finite_pairs ha hb ⟨j,live j⟩ hk hl).biUnion (t := fun v =>
    Prod.mk v '' fibers v) (fun v _ => (fin v).image _)).subset ?_
  rintro ⟨v,u⟩ h
  exact mem_iUnion₂.mpr ⟨v,⟨u,h⟩,u,h,rfl⟩

end
end Max.Hypotheses.PolyMax.PlanarFinite

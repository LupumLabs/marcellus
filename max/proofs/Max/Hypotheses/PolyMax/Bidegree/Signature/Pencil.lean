import Max.Hypotheses.PolyMax.Bidegree.Pencil
import Max.Hypotheses.PolyMax.Bidegree.Truncated.Basic

/-! # Keeping two reduction budgets along one quadratic family

A second coefficient allows a prescribed comparison system at parameter
one while the leading term controls the rank. The exceptional parameters
are eigenvalues of a companion endomorphism. -/

namespace Max.Hypotheses.PolyMax.Bidegree.Signature

open Set
open scoped ComplexConjugate

set_option autoImplicit false
noncomputable section

open Filter Module

private theorem invertible {E : Type} [AddCommGroup E] [Module ℝ E]
    [FiniteDimensional ℝ E] (U F : End ℝ E) :
    ∀ᶠ t : ℝ in cofinite, Function.Surjective
      (t^2 • (LinearMap.id : End ℝ E) + t • U + F) := by
  let A : End ℝ (E × E) := LinearMap.prod (LinearMap.snd ℝ E E)
    (-(F.comp (LinearMap.fst ℝ E E) + U.comp (LinearMap.snd ℝ E E)))
  filter_upwards [A.finite_hasEigenvalue.eventually_cofinite_notMem] with t avoid
  apply LinearMap.injective_iff_surjective.mp
  rw [injective_iff_map_eq_zero]
  intro x hx
  by_contra ne
  apply avoid
  apply End.hasEigenvalue_of_hasEigenvector (x := (x,t • x))
  refine ⟨End.mem_eigenspace_iff.mpr ?_,fun h => ne (congrArg Prod.fst h)⟩
  refine Prod.ext rfl ?_
  change -(F x + U (t • x)) = t • t • x
  change t^2 • x + t • U x + F x = 0 at hx
  rw [map_smul,smul_smul,← sq,add_comm (F x)]
  exact (eq_neg_of_add_eq_zero_left (by rwa [← add_assoc] :
    t^2 • x + (t • U x + F x) = 0)).symm

variable {α β ι : Type} {d : Degree}

private def correct (d : Degree) (V : ℝ → Submodule ℝ (Form α β)) :
    Submodule ℝ (Form α β) where
  carrier := {f | ∃ u ∈ level α β d, ∃ w ∈ level α β d, ∀ t, t^2 • f + t • u + w ∈ V t}
  zero_mem' := ⟨0,Submodule.zero_mem _,0,Submodule.zero_mem _,by simp⟩
  add_mem' := by
    rintro f g ⟨u,hu,w,hw,a⟩ ⟨v,hv,x,hx,b⟩
    refine ⟨u+v,Submodule.add_mem _ hu hv,w+x,Submodule.add_mem _ hw hx,fun t => ?_⟩
    rw [smul_add,smul_add,add_add_add_comm (t^2 • f),add_add_add_comm]
    exact (V t).add_mem (a t) (b t)
  smul_mem' := by
    rintro c f ⟨u,hu,w,hw,a⟩
    refine ⟨c • u,Submodule.smul_mem _ c hu,c • w,Submodule.smul_mem _ c hw,fun t => ?_⟩
    rw [smul_comm _ c,smul_comm t c,← smul_add,← smul_add]
    exact (V t).smul_mem c (a t)

private theorem cover [Finite α] [Finite β] {V : ℝ → Submodule ℝ (Form α β)}
    (le : level α β d ≤ correct d V) : ∀ᶠ t : ℝ in cofinite, level α β d ≤ V t := by
  let E := level α β d
  have aux (x : E) : ∃ u w : E, ∀ t, t^2 • x.val + t • u.val + w.val ∈ V t := by
    obtain ⟨u,hu,w,hw,h⟩ := le x.property
    exact ⟨⟨u,hu⟩,⟨w,hw⟩,h⟩
  choose u w hw using aux
  let b := finBasis ℝ E
  let U : End ℝ E := b.constr ℝ (fun i => u (b i))
  let F : End ℝ E := b.constr ℝ (fun i => w (b i))
  filter_upwards [invertible U F] with t surj
  let A : End ℝ E := t^2 • LinearMap.id + t • U + F
  have good : ⊤ ≤ (V t).comap (E.subtype.comp A) := by
    rw [← b.span_eq,Submodule.span_le]
    apply range_subset_iff.mpr
    intro i
    change t^2 • (b i).val + t • (U (b i)).val + (F (b i)).val ∈ V t
    simpa only [U,F,Basis.constr_basis] using hw (b i) t
  intro f hf
  obtain ⟨x,hx⟩ := surj ⟨f,hf⟩
  have h : (A x).val ∈ V t := good (Submodule.mem_top : x ∈ (⊤ : Submodule ℝ E))
  rw [show A x = ⟨f,hf⟩ from hx] at h
  exact h

/-- At most k row-independent tests suffice for this whole bidegree.
The generators themselves can have arbitrary degrees. -/
def Spans (D : ι → Degree) (F : Point α β → ι → ℝ) (d : Degree) (k : ℕ) : Prop :=
  ∃ N : Finset (Form α β), N.card ≤ k ∧ ∀ V : Submodule ℝ (Form α β),
    (∀ i e, D i + e ≤ d → ∀ f ∈ level α β e, (fun z => F z i) * f ∈ V) →
      (∀ f ∈ N, f ∈ V) → level α β d ≤ V

/-- The leading term supplies the same rank bound at all but finitely
many parameters. The exceptional set can depend on d. -/
theorem spans [Finite α] [Finite β] {D : ι → Degree}
    {F U : Point α β → ι → ℝ} {M : ι → Row α β} {k : ℕ}
    (red : ReducesAt (range M) d k) (degree : ∀ i, (M i).d = D i)
    (hf : ∀ i, (fun z => F z i) ∈ level α β (D i))
    (hu : ∀ i, (fun z => U z i) ∈ level α β (D i)) :
    ∀ᶠ t : ℝ in cofinite, Spans D (fun z => F z + t • U z + t^2 • fun i => (M i).f z) d k := by
  obtain ⟨N,card,red⟩ := red
  let L (t : ℝ) (z : Point α β) := F z + t • U z + t^2 • fun i => (M i).f z
  let P (t) (V : Submodule ℝ (Form α β)) :=
    (∀ i e, D i + e ≤ d → ∀ f ∈ level α β e, (fun z => L t z i) * f ∈ V) ∧
    (∀ f ∈ N, f ∈ V)
  let V (t) : Submodule ℝ (Form α β) := ⨅ W, ⨅ _ : P t W, W
  have hull : level α β d ≤ correct d V := by
    apply red
    · rintro _ ⟨i,rfl⟩ e le g hg
      rw [degree] at le
      refine ⟨_,mono le (mul (hu i) hg),_,mono le (mul (hf i) hg),fun t => ?_⟩
      simp only [V,Submodule.mem_iInf]
      intro W hw
      convert hw.1 i e le g hg using 1
      ext z
      simp only [Pi.add_apply,Pi.smul_apply,Pi.mul_apply,L,smul_eq_mul]
      ring
    intro f mem
    refine ⟨_,(level α β d).zero_mem,_,(level α β d).zero_mem,fun t => ?_⟩
    simp only [smul_zero,add_zero,V,Submodule.mem_iInf]
    exact fun W hw => W.smul_mem _ (hw.2 f mem)
  filter_upwards [cover hull] with t le
  exact ⟨N,card,fun W u v => le.trans (iInf_le_of_le W (iInf_le_of_le ⟨u,v⟩ le_rfl))⟩

end
end Max.Hypotheses.PolyMax.Bidegree.Signature

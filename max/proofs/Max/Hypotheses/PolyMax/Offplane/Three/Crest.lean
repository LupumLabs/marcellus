import Max.Hypotheses.PolyMax.Lone.Dual.Fin
import Max.Hypotheses.PolyMax.Lone.Dual.Rigid
import Max.Hypotheses.PolyMax.Offplane.Hessian
import Max.Hypotheses.PolyMax.Offplane.Three

/-! # Three charges: one crest when the inverted triangle is rigid

Three sites of space, not on one line, carry one positive charge, at
site k, and two negative charges. Let v be a unit normal of their plane.
Call a crest an equilibrium whose weights have nonpositive sum and at
which the second derivative of the potential is negative on the nonzero
vectors orthogonal to v.

A crest is in the plane (`Offplane.three_plane`) and its potential is
positive (`Twin.plane_pos`). So, with site k moved to the index `none`,
the crests are among the crests of `Dual.crest_subsingleton`, and there
is at most one when the triangle of site k and the images of the other
two sites under inversion in the unit sphere about site k is rigid on
the plane (`Offplane.three_crest`). Rigidity (`Dual.Rigid`) is a
hypothesis: the library does not prove it for any triangle.
-/

namespace Max.Hypotheses.PolyMax.Offplane

open Electrostatics Electrostatics.Kelvin Finset Challenge Lone
open scoped RealInnerProductSpace

set_option autoImplicit false
noncomputable section

variable {p : Fin 3 → Space} {q : Fin 3 → ℝ} {k : Fin 3} {v : Space} {b : ℝ}

/-- Three sites not on one line, in the plane where the inner product with the unit vector
v is b, carry a positive charge at site k and negative charges at the other two. If site k
and the images of the other two sites under inversion in the unit sphere about site k are
rigid on the vectors orthogonal to v, then at most one equilibrium has weights of
nonpositive sum and second derivative of the potential negative on the nonzero vectors
orthogonal to v. -/
theorem three_crest (hv : ‖v‖ = 1) (level : ∀ j, ⟪v, p j⟫ = b)
    (line : ¬Collinear ℝ (Set.range p)) (hk : 0 < q k) (neg : ∀ j, j ≠ k → q j < 0)
    (rigid : Dual.Rigid (correctedSites (p ∘ (finSuccEquiv' k).symm)) (ℝ ∙ v)ᗮ) :
    {x ∈ light p q | ∀ u : Space, ⟪v, u⟫ = 0 → u ≠ 0 →
      iteratedFDeriv ℝ 2 (potential q p) x ![u, u] < 0}.Subsingleton := by
  have nz (j : Fin 3) : q j ≠ 0 := by
    rcases eq_or_ne j k with rfl | h
    · exact hk.ne'
    · exact (neg j h).ne
  have inj : Function.Injective (p ∘ (finSuccEquiv' k).symm) :=
    (three_injective line).comp (finSuccEquiv' k).symm.injective
  have low (i : Fin 2) : (q ∘ (finSuccEquiv' k).symm) (some i) < 0 := by
    rw [Function.comp_apply,finSuccEquiv'_symm_some]
    exact neg _ (Fin.succAbove_ne k i)
  have centre : (p ∘ (finSuccEquiv' k).symm) none = p k := by
    rw [Function.comp_apply,finSuccEquiv'_symm_none]
  obtain ⟨e₁,e₂,n₁,n₂,orth,v₁,v₂,-⟩ := frame hv
  refine (Dual.crest_subsingleton inj low rigid).anti fun x hx => ?_
  obtain ⟨lx,crest⟩ := hx
  refine ⟨(Dual.equilibrium_comp _ _ _ _).mpr (mem_iff.mp lx.1),?_,?_,?_⟩
  · rw [centre,Submodule.mem_orthogonal_singleton_iff_inner_right,inner_sub_right,
      three_plane level line nz lx.1,level,sub_self]
  · rw [Dual.potential_comp]
    refine Twin.plane_pos (k := k.succAbove 0) (l := k.succAbove 1) (a := e₁) (b := e₂)
      (fun j h0 h1 => ?_) lx fun c d cd => crest _ ?_ fun zero => ?_
    · rcases Fin.eq_self_or_eq_succAbove k j with rfl | ⟨i,rfl⟩
      · exact hk.le
      · fin_cases i
        · exact absurd rfl h0
        · exact absurd rfl h1
    · rw [inner_add_right,real_inner_smul_right,real_inner_smul_right,v₁,v₂]
      ring
    · have hc := congrArg (fun z => ⟪e₁, z⟫) zero
      have hd := congrArg (fun z => ⟪e₂, z⟫) zero
      simp only [inner_add_right,real_inner_smul_right,inner_zero_right,orth,
        real_inner_self_eq_norm_sq,n₁,n₂,real_inner_comm e₁ e₂] at hc hd
      rcases cd with c0 | d0
      · exact c0 (by linarith)
      · exact d0 (by linarith)
  · intro a ha a0
    rw [Dual.potential_comp]
    exact crest a (Submodule.mem_orthogonal_singleton_iff_inner_right.mp ha) a0

end

end Max.Hypotheses.PolyMax.Offplane

import Max.Hypotheses.PolyMax.Meridian.Interpolation.Sharp

/-! # Inverse collinear Maxwell interpolation

On fixed distinct sites, exact spatial prescription is possible precisely
at the full budget and away from prescribed axial targets. `Family.solve`
gives uniqueness up to scalar, and `Family.solve_at` fixes that scalar.
`Family.signs_iff` characterizes the compatible sign patterns.
`Family.solve_sharp` realizes arbitrary circle allocations attaining the
sign-change bound, with one simple axial root in each same-sign gap.
-/

namespace Max.Hypotheses.PolyMax.Meridian.Interpolation

open Electrostatics Orders Layers Finset
open scoped ComplexConjugate

set_option autoImplicit false
noncomputable section

theorem Target.embed_mem_iff (T : Target) (z : ℂ) :
    embed z ∈ T.orbit ↔ ∃ j, T.location j = z := by
  constructor
  · intro h
    change representative (embed z) = T.z at h
    rw [representative_embed] at h
    rcases le_or_gt 0 z.im with up | down
    · rw [abs_of_nonneg up] at h
      exact ⟨⟨0,T.copies_pos⟩,h.symm⟩
    · have im : |z.im| = T.z.im := congrArg Complex.im h
      have pos := (abs_pos.mpr down.ne).trans_eq im
      refine ⟨⟨1,by simp [Target.copies,pos.ne']⟩,?_⟩
      change conj T.z = z
      apply Complex.ext
      · exact (congrArg Complex.re h).symm
      · rw [Complex.conj_im,← im,abs_of_neg down,neg_neg]
  · rintro ⟨j,rfl⟩
    exact T.location_mem j

namespace Family

variable {ι : Type} {F : Family ι} {n : ℕ} {a q : Fin n → ℝ}

theorem Realizes.inside (h : F.Realizes a q) (j : Fin n) : a j ∈ F.domain := by
  intro i eq
  have root := (h.roots _).mpr ⟨i,(F.target i).embed_mem⟩
  exact root.1 j (by rw [eq,embed_real]; rfl)

theorem Realizes.meridian (h : F.Realizes a q) (z : ℂ) :
    Equilibrium (axis ∘ a) q (embed z) ↔ z ∈ Set.range F.point := by
  rw [h.roots]
  constructor
  · rintro ⟨i,hi⟩
    obtain ⟨j,eq⟩ := ((F.target i).embed_mem_iff z).mp hi
    exact ⟨⟨i,j⟩,eq⟩
  · rintro ⟨p,rfl⟩
    exact ⟨p.1,(F.target p.1).location_mem p.2⟩

variable [Fintype ι]

theorem Realizes.size (h : F.Realizes a q) (inj : Function.Injective a) : n = F.cost + 1 := by
  classical
  haveI : NeZero n := ⟨by
    rintro rfl
    exact h.active (by simp [moment])⟩
  obtain ⟨S⟩ := exists_orders inj h.nonzero
  have low := (F.prescribed_iff h.inside).mp h.prescribed
  have inf : S.infinity = F.infinity :=
    le_antisymm (le_of_not_gt fun lt => h.active (S.lower _ lt)) (low.le_infinity S)
  have ord (p : F.Points) : S.order (F.point p) = F.order p := by
    refine le_antisymm (le_of_not_gt fun lt => ?_) (low.le S p)
    have first := (h.jets p.1 _ ((F.target p.1).location_mem p.2)).2
    exact first ((S.first (low.mem S p)).1 _ lt)
  have all : S.roots = univ.image F.point := by
    ext z
    simp [S.mem_iff,h.meridian,Set.mem_range]
  have budget := S.balance inj h.nonzero
  rw [all,sum_image F.point_injective.injOn,inf] at budget
  simp only [ord,F.sum_order] at budget
  exact budget.symm

variable (F)

/-- Exact inverse criterion, including empty prescriptions and one site. -/
theorem exists_iff (inj : Function.Injective a) :
    (∃ q, F.Realizes a q) ↔ n = F.cost + 1 ∧ ∀ j, a j ∈ F.domain := by
  constructor
  · rintro ⟨q,h⟩
    exact ⟨h.size inj,h.inside⟩
  · rintro ⟨size,inside⟩
    obtain ⟨q,h,_⟩ := F.solve size inj inside
    exact ⟨q,h⟩

end Family
end
end Max.Hypotheses.PolyMax.Meridian.Interpolation

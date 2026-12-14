import Max.Whitney.WorkCurlCondensation
import Mathlib.LinearAlgebra.Prod

/-! Condensed energy composes along exact linear maps of reachable patch data. -/

namespace Max.WorkCurlCondensation

set_option autoImplicit false

open LinearMap (BilinForm)

variable {R V S Y V₂ S₂ : Type*} [Field R]
  [AddCommGroup V] [Module R V] [AddCommGroup S] [Module R S]
  [AddCommGroup Y] [Module R Y]
  [AddCommGroup V₂] [Module R V₂] [AddCommGroup S₂] [Module R S₂]

variable {B : BilinForm R V} {P : V →ₗ[R] S} {Q : S →ₗ[R] Y}

namespace StationarySection

/-- The reduced form depends only on the fibers and the symmetric energy form. -/
theorem reducedForm_eq (h₁ h₂ : StationarySection B P) (hB : B.IsSymm) :
    h₁.reducedForm = h₂.reducedForm := by
  have pair_eq (a b : StationarySection B P) (s t : S) :
      B (a.lift s) (a.lift t) = B (a.lift s) (b.lift t) := by
    apply sub_eq_zero.mp
    rw [← map_sub]
    exact a.stationary s _ (by rw [map_sub, a.project, b.project, sub_self])
  ext s t
  simp only [reducedForm_apply]
  calc
    B (h₁.lift s) (h₁.lift t) = B (h₁.lift s) (h₂.lift t) := pair_eq h₁ h₂ s t
    _ = B (h₂.lift t) (h₁.lift s) := hB.eq _ _
    _ = B (h₂.lift t) (h₂.lift s) := (pair_eq h₂ h₁ t s).symm
    _ = B (h₂.lift s) (h₂.lift t) := hB.eq _ _

/-- Eliminating along a second map preserves stationarity for the composite fiber. -/
def comp (h : StationarySection B P) (next : StationarySection h.reducedForm Q) :
    StationarySection B (Q.comp P) where
  lift := h.lift.comp next.lift
  project s := by simp only [LinearMap.comp_apply, h.project, next.project]
  stationary s k hk := by
    have hk₁ : P (k - h.lift (P k)) = 0 := by rw [map_sub, h.project, sub_self]
    have hk₂ : B (h.lift (next.lift s)) (h.lift (P k)) = 0 :=
      next.stationary s (P k) hk
    simpa only [LinearMap.comp_apply, map_sub, hk₂, sub_zero] using
      h.stationary (next.lift s) _ hk₁

/-- Sequential elimination computes the same form as the composed lift. -/
@[simp] theorem comp_reducedForm (h : StationarySection B P)
    (next : StationarySection h.reducedForm Q) :
    (h.comp next).reducedForm = next.reducedForm := by
  ext s t
  rfl

end StationarySection

/-- Energy sums across patches with disjoint volume interiors. -/
def sumForm (A₁ : BilinForm R V) (A₂ : BilinForm R V₂) : BilinForm R (V × V₂) :=
  A₁.compl₁₂ (LinearMap.fst R V V₂) (LinearMap.fst R V V₂) +
    A₂.compl₁₂ (LinearMap.snd R V V₂) (LinearMap.snd R V V₂)

@[simp] theorem sumForm_apply (A₁ : BilinForm R V) (A₂ : BilinForm R V₂) (x y : V × V₂) :
    sumForm A₁ A₂ x y = A₁ x.1 y.1 + A₂ x.2 y.2 := rfl

variable {B₂ : BilinForm R V₂} {P₂ : V₂ →ₗ[R] S₂}

namespace StationarySection

/-- Patches with additive energies can eliminate their interiors independently. -/
def prod (h₁ : StationarySection B P) (h₂ : StationarySection B₂ P₂) :
    StationarySection (sumForm B B₂) (P.prodMap P₂) where
  lift := h₁.lift.prodMap h₂.lift
  project s := Prod.ext (h₁.project s.1) (h₂.project s.2)
  stationary s k hk := by
    have hk₁ : P k.1 = 0 := congrArg Prod.fst hk
    have hk₂ : P₂ k.2 = 0 := congrArg Prod.snd hk
    simp only [sumForm_apply, LinearMap.prodMap_apply, h₁.stationary _ _ hk₁,
      h₂.stationary _ _ hk₂, add_zero]

@[simp] theorem prod_reducedForm (h₁ : StationarySection B P) (h₂ : StationarySection B₂ P₂) :
    (h₁.prod h₂).reducedForm = sumForm h₁.reducedForm h₂.reducedForm := by
  exact LinearMap.ext fun _ => LinearMap.ext fun _ => rfl

end StationarySection

variable [LinearOrder R] [IsStrictOrderedRing R]

theorem sumForm_isPosSemidef (h₁ : B.IsPosSemidef) (h₂ : B₂.IsPosSemidef) :
    (sumForm B B₂).IsPosSemidef := by
  constructor
  · exact ⟨fun x y => by simp only [sumForm_apply, h₁.isSymm.eq x.1 y.1, h₂.isSymm.eq x.2 y.2]⟩
  · exact ⟨fun x => add_nonneg (h₁.isNonneg.nonneg x.1) (h₂.isNonneg.nonneg x.2)⟩

/-- A joint linear constraint on the ports has the same budget verdict before
and after interior elimination. It may impose both trace matching and signed work. -/
theorem StationarySection.budget_iff (h : StationarySection B P) (hB : B.IsPosSemidef)
    (constraint : S →ₗ[R] Y) (b : Y) (budget : R) :
    (∃ x : V, constraint (P x) = b ∧ B x x ≤ budget) ↔
      ∃ s : S, constraint s = b ∧ h.reducedForm s s ≤ budget := by
  constructor
  · rintro ⟨x, hx, bound⟩
    exact ⟨P x, hx, (h.minimal hB x).trans bound⟩
  · rintro ⟨s, hs, bound⟩
    exact ⟨h.lift s, by rw [h.project, hs], by simpa only [StationarySection.reducedForm_apply]
      using bound⟩

end Max.WorkCurlCondensation

/-- info: 'Max.WorkCurlCondensation.StationarySection.reducedForm_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Max.WorkCurlCondensation.StationarySection.reducedForm_eq

/-- info: 'Max.WorkCurlCondensation.StationarySection.comp' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Max.WorkCurlCondensation.StationarySection.comp

/-- info: 'Max.WorkCurlCondensation.StationarySection.budget_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Max.WorkCurlCondensation.StationarySection.budget_iff

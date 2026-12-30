import Max.Hypotheses.PolyMax.Regular
import Max.Hypotheses.PolyMax.Splitting.Coulomb
import Max.Hypotheses.PolyMax.Splitting.Crossing
import Max.Hypotheses.PolyMax.Splitting.Directions
import Max.Hypotheses.PolyMax.Splitting.Selection

/-! # One-site regularization

Pair the two signs of one displacement near each isolated equilibrium.
One sign wins globally. The choice need not win in every neighborhood.
-/

namespace Max.Hypotheses.PolyMax

open Electrostatics Filter Topology MeasureTheory Set

set_option autoImplicit false
noncomputable section

namespace OneSite

variable {n : ℕ} {p : Fin n → Space} {q : Fin n → ℝ} {j : Fin n}

theorem paired_hit (hp : Function.Injective p) (hq : q j ≠ 0) (x : Space)
    (hx : x ∈ isolatedLocus p q) (U : Set Space) (hU : U ∈ 𝓝 x) :
    ∀ᵐ e ∂volume, ∀ᶠ t in 𝓝[>] (0 : ℝ), PairedHit p q j U e t := by
  obtain ⟨H,k,_,principal⟩ := exists_coulomb_principal hp ⟨j,hq⟩ hx.1
  have base : Equilibrium (move p j 0) q x := by simpa using hx.1
  obtain ⟨A,err⟩ := comparison hq base
  simp only [move_zero, sub_zero] at err
  filter_upwards [volume.ae_ne (0 : Space),principal.ae_section A] with e he sections
  obtain ⟨s⟩ := sections
  filter_upwards [opposite_hits hq hx hU he principal err s] with t pair
  obtain ⟨y,hy,z,hz,pos,neg,fy,fz⟩ := pair
  exact ⟨y,hy,z,hz,fun eq => (eq ▸ pos : 0 < s.height x z).not_ge neg.le,fy,fz⟩

/-- The same displacement may meet any additional full-measure condition. -/
theorem regularize_with (hp : Function.Injective p) (hq : q j ≠ 0)
    {δ : ℝ} (hd : 0 < δ) {D : Set Space} (near : ∀ x ∈ isolatedLocus p q, D ∈ 𝓝 x)
    {P : Space → Prop} (good : ∀ᵐ h ∂volume, P h) :
    ∃ h : Space, h ≠ 0 ∧ ‖h‖ < δ ∧ Function.Injective (move p j h) ∧ P h ∧
      (∀ x, Equilibrium (move p j h) q x → Nondegenerate (move p j h) q x) ∧
      ∃ y : isolatedLocus p q → Space, Function.Injective y ∧
        ∀ a, y a ∈ D ∧ Nondegenerate (move p j h) q (y a) :=
  select_displacement_with hp hq hd near good (paired_hit hp hq)

/-- Move any prescribed nonzero charge alone. Every new equilibrium
is regular, and any neighborhood of the old isolated locus can retain
at least the old count. The other strengths need no sign or size condition. -/
theorem regularize_in (hp : Function.Injective p) (hq : q j ≠ 0)
    {δ : ℝ} (hd : 0 < δ) {D : Set Space} (near : ∀ x ∈ isolatedLocus p q, D ∈ 𝓝 x) :
    ∃ h : Space, h ≠ 0 ∧ ‖h‖ < δ ∧ Function.Injective (move p j h) ∧
      (∀ x, Equilibrium (move p j h) q x → Nondegenerate (move p j h) q x) ∧
      ∃ y : isolatedLocus p q → Space, Function.Injective y ∧
        ∀ a, y a ∈ D ∧ Nondegenerate (move p j h) q (y a) :=
  select_displacement_in hp hq hd near (paired_hit hp hq)

end OneSite

open OneSite in
theorem oneSiteRegularization : OneSiteRegularization := by
  intro n p q hp hq j δ hd
  obtain ⟨h,_,lt,inj,_,y,hy,roots⟩ :=
    regularize_in hp (hq j) hd (D := univ) (fun _ _ => univ_mem)
  exact ⟨move p j h,inj,by simpa [dist_eq_norm] using lt,fun _ hi => move_other p h hi,
    y,hy,fun a => (roots a).2⟩

end
end Max.Hypotheses.PolyMax

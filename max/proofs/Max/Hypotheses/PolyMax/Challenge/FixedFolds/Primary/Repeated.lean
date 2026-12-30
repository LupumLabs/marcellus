import Max.Hypotheses.PolyMax.Challenge.FixedFolds.Primary.Angle

/-! # A repeated-direction conormal is impossible at distinct sites -/

namespace Max.Hypotheses.PolyMax.Challenge.FixedFolds.Primary

open Electrostatics Folds Filter Topology
open scoped RealInnerProductSpace

set_option autoImplicit false
noncomputable section

variable {X v a : Space}

private theorem cancellation (hx : X ≠ 0) (hv : ‖v‖^2 = 1) (c : ℝ) :
    tidal ((3*c/2) • angular v X) X + quad v (c • v) X = 0 := by
  rw [Five.scale,tidal_eq,quad_eq hx,angular]
  simp only [real_inner_smul_left,real_inner_smul_right,inner_sub_right,
    real_inner_self_eq_norm_sq,hv,cosine]
  match_scalars <;> field_simp <;> ring

theorem tidal_injective (hx : X ≠ 0) : Function.Injective (fun u => tidal u X) := by
  intro b c he
  apply sub_eq_zero.mp
  by_contra h
  apply action_ne hx h
  change tidal (b-c) X = 0
  change tidal b X = tidal c X at he
  rw [← sub_eq_zero.mpr he]
  rw [tidal_eq,tidal_eq,tidal_eq,inner_sub_right]
  module

theorem repeated (hx : X ≠ 0) (hv : ‖v‖^2 = 1) {c : ℝ}
    (h : tidal a X + quad v (c • v) X = 0) : a = (3*c/2) • angular v X := by
  apply tidal_injective hx
  exact add_right_cancel (h.trans (cancellation hx hv c).symm)

/-- Two distinct active sites already rule out a conormal
whose Jacobian component is parallel to the kernel direction. -/
theorem no_repeated {n : ℕ} {p : Sites n} {q : Fin n → ℝ} {x : Space}
    {i j : Fin n} (ne : p i ≠ p j) (hq : ∀ l, q l ≠ 0)
    (crit : Critical (p,q) x v) {c : ℝ}
    (flat : Flat (fun u : Sites n => ⟪field u q x,a⟫ +
      ⟪jacobian u q x v,c • v⟫) p) : a = 0 ∧ c • v = 0 := by
  have hx (l) := sub_ne_zero.mpr (crit.root.1 l)
  have h (l) : a = (3*c/2) • angular v (x-p l) :=
    repeated (hx l) crit.unit (one_zero hq crit.root.1 flat l)
  by_cases hc : c = 0
  · simp [hc] at h
    exact ⟨h i,by simp [hc]⟩
  have eq := smul_right_injective Space (show 3*c/2 ≠ 0 by positivity)
    ((h i).symm.trans (h j))
  exact (ne (sub_right_inj.mp (angular_injective (hx i) (hx j) crit.unit eq))).elim

end
end Max.Hypotheses.PolyMax.Challenge.FixedFolds.Primary

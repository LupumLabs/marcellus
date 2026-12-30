import Max.Hypotheses.PolyMax.Realization.Profile

/-! # Moving spherical rules with matching moments

Compare the height polynomials of two rules at the same scale. Once these
agree, their potential difference starts in degree D+1 with a smooth
coefficient. Normalization by scale to the power D therefore preserves
the limiting profile.
-/

namespace Max.Hypotheses.PolyMax.Realization

open Electrostatics Filter Topology Polynomial Finset
open scoped RealInnerProductSpace

set_option autoImplicit false
noncomputable section

variable {D N M : ℕ} {t : ℝ}

private theorem compare_height {p : Fin M → Space} {q : Fin M → ℝ}
    {u : Fin N → Space} {w : Fin N → ℝ} {x : Space}
    (moments : ∀ k ≤ D, ∑ i, q i * ⟪x,p i⟫^k = ∑ i, w i * ⟪x,u i⟫^k)
    {P : ℝ[X]} (deg : P.natDegree ≤ D) :
    ∑ i, q i * P.eval ⟪x,p i⟫ = ∑ i, w i * P.eval ⟪x,u i⟫ := by
  simp_rw [eval_eq_sum_range, mul_sum]
  conv_lhs => rw [sum_comm]
  conv_rhs => rw [sum_comm]
  refine sum_congr rfl fun k hk => ?_
  simp only [mul_left_comm (q _) (P.coeff k), mul_left_comm (w _) (P.coeff k), ← mul_sum,
    moments k ((Nat.le_of_lt_succ (mem_range.mp hk)).trans deg)]

/-- At each scale the moving sites and strengths need only match the
unrestricted mixture through degree D. The extra padding of `F.charges`
is unnecessary. No distinctness of the moving sites is required. -/
theorem Family.matched (F : Family D N t) {p : ℝ → Fin M → Space} {q : ℝ → Fin M → ℝ}
    (smooth_p : ContDiffAt ℝ 2 p 0) (smooth_q : ContDiffAt ℝ 2 q 0)
    (unit : ∀ᶠ s in 𝓝 0, ∀ i, ‖p s i‖ = 1)
    (moments : ∀ᶠ s in 𝓝 0, ∀ x : Space, ∀ k ≤ D,
      ∑ i, q s i * ⟪x,p s i⟫^k = ∑ i, mix D t F.mass F.w F.v s i * ⟪x,F.p i⟫^k) :
    ∃ P : ℝ × Space → ℝ, (∀ x : Space, x ≠ 0 → ContDiffAt ℝ 2 P (0,x)) ∧
      (∀ x : Space, P (0,x) = HarmonicJet.nested D t (fun j => x j)) ∧
      ∀ x : Space, x ≠ 0 → ∀ᶠ z : ℝ × Space in 𝓝 (0,x), z.1 ≠ 0 →
        Kelvin.potential (p z.1) (q z.1) (z.1 • z.2) = F.mass + z.1^D * P z := by
  let b := mix D t F.mass F.w F.v
  let R (z : ℝ × Space) := remainder (p z.1) (q z.1) (D+1) z -
    remainder F.p (b z.1) (D+1) z - Kelvin.potential F.p 1 (z.1 • z.2)
  refine ⟨fun z => F.profile z + z.1 * R z, ?_, ?_, ?_⟩
  · intro x hx
    have hb : ContDiffAt ℝ 2 b 0 := by
      unfold b mix
      fun_prop
    have away (i) : (0 : ℝ) • x ≠ F.p i := by
      rw [zero_smul, ne_comm]
      exact norm_ne_zero_iff.mp (by rw [F.unit]; norm_num)
    have h : ContDiffAt ℝ 2 (fun z : ℝ × Space => z.1 • z.2) (0,x) :=
      contDiffAt_fst.smul contDiffAt_snd
    exact (F.smooth hx).add (contDiffAt_fst.mul
      (((remainder_moving_smooth smooth_p smooth_q (D+1) x).sub
        (remainder_moving_smooth (p := fun _ => F.p) contDiffAt_const hb (D+1) x)).sub
          ((potential_smooth away 1).comp (0,x)
            (f := fun z : ℝ × Space => z.1 • z.2) (g := Kelvin.potential F.p 1) h)))
  · intro x
    simp only [zero_mul, add_zero, F.limit]
  · intro x hx
    filter_upwards [F.realizes hx, expand_moving smooth_p unit q (D+1) x,
      expand_moving (p := fun _ => F.p) contDiffAt_const
        (Eventually.of_forall fun _ => F.unit) b (D+1) x,
      continuous_fst.continuousAt.eventually moments] with z hF hp hb hm hs
    have eq := compare_height (hm z.2)
      (Nat.le_of_lt_succ (heightApprox_degree (Nat.succ_pos D) z))
    have pad : Kelvin.potential F.p (F.charges z.1) (z.1 • z.2) =
        Kelvin.potential F.p (b z.1) (z.1 • z.2) +
          z.1^(D+1) * Kelvin.potential F.p 1 (z.1 • z.2) := by
      simp [Kelvin.potential, Family.charges, b, div_eq_mul_inv, add_mul, sum_add_distrib, mul_sum]
    specialize hF hs
    rw [pad, hb, pow_succ] at hF
    rw [hp, eq, pow_succ]
    unfold R
    unfold b at hF ⊢
    linear_combination hF

end
end Max.Hypotheses.PolyMax.Realization

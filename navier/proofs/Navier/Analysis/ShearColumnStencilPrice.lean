import Navier.Analysis.ShearColumnStencil

/-!
# Exact real formulas for the two-roll grid price

Transport preserves the conjugate pair. The pair contributes twice the
single real product, including when both trials vanish on a guard row.
-/

namespace Navier.Shear.Nonlinear.Column.Galerkin.Band.TwoRoll

open Pair Complex SignedReturn
open scoped ComplexConjugate InnerProductSpace

set_option autoImplicit false
noncomputable section

theorem waveCases {motive : strip.waves → Prop}
    (pos : ∀ j h, motive ⟨(j,1),h⟩) (neg : ∀ j h, motive ⟨-(j,1),h⟩)
    (k : strip.waves) : motive k := by
  rcases k with ⟨⟨j,k⟩,h⟩
  rcases (mem_strip _ |>.mp h).2 with hk|hk <;> change k = _ at hk <;> subst k
  · exact pos j h
  · obtain ⟨j,rfl⟩ := neg_surjective j
    exact neg j h

private def oppositeWave (S : Band) : S.waves ≃ S.waves where
  toFun k := ⟨-k.val, S.flip _ k.property⟩
  invFun k := ⟨-k.val, S.flip _ k.property⟩
  left_inv k := Subtype.ext (neg_neg k.val)
  right_inv k := Subtype.ext (neg_neg k.val)

private theorem lift_conj (x : ℤ → ℝ) (k : strip.waves) :
    lift x (oppositeWave strip k) = conj (lift x k) := by
  induction k using waveCases with
  | pos j h => exact (lift_neg x j _).trans (congrArg _ (lift_pos x j h).symm)
  | neg j h => simp [oppositeWave, lift]

theorem transport_conj (v : Velocity) (x : ℤ → ℝ) (k : Index)
    (h : k ∈ strip.waves) (hn : -k ∈ strip.waves) :
    strip.transport v (lift x) ⟨-k,hn⟩ = conj (strip.transport v (lift x) ⟨k,h⟩) := by
  have edge (m : Index) : v.edge (-k) (-m) = conj (v.edge k m) := by
    rw [Velocity.edge, Velocity.edge, show -k - -m = -(k - m) by abel, v.real_y, v.real_z]
    simp
    ring
  change (∑ m : strip.waves, v.edge (-k) m * lift x m) =
    conj (∑ m : strip.waves, v.edge k m * lift x m)
  rw [← (oppositeWave strip).sum_comp, map_sum]
  apply Finset.sum_congr rfl
  intro m _
  rw [lift_conj, map_mul]
  exact congrArg (· * _) (edge m)

theorem transport_lift (a b s : ℝ) (x : ℤ → ℝ) (hx : ∀ j, 6 < |j| → x j = 0) :
    strip.transport (velocity a b s) (lift x) = lift (transportRow a b s x) := by
  have hc (j : ℤ) : coeff (lift x) (j,1) = phase j * x j := by
    by_cases hj : (j,1) ∈ strip.waves
    · rw [coeff, dif_pos hj, lift_pos]
    have hh : 6 < |j| := by
      simp only [mem_strip, true_or, and_true, not_le] at hj
      omega
    rw [coeff, dif_neg hj, hx _ hh, ofReal_zero, mul_zero]
  apply PiLp.ext
  intro k
  induction k using waveCases with
  | pos j h => rw [stencil _ a b s j h x hc, lift_pos]; rfl
  | neg j h =>
    have hj : (j,1) ∈ strip.waves := by simpa only [neg_neg] using strip.flip _ h
    rw [transport_conj _ _ _ hj h, stencil _ a b s j hj x hc, lift_neg]
    rfl

theorem damping_lift (x : ℤ → ℝ) :
    strip.damping (lift x) = lift (fun j => (j : ℝ)^2 * x j) := by
  apply PiLp.ext
  intro k
  induction k using waveCases <;>
    simp [damping, lift, gap, Complex.real_smul] <;> ring

theorem source_lift (t : ℝ) : strip.sourceTest t = lift (sourceRow t) := by
  apply PiLp.ext
  intro k
  induction k using waveCases with
  | pos j h =>
    by_cases hj : j = 0 <;>
      norm_num [sourceTest, base, PiLp.single_apply, Subtype.ext_iff, Prod.ext_iff,
        Complex.real_smul, lift, sourceRow, hj, phase_seed.2]
    ring
  | neg j h =>
    by_cases hj : j = 0 <;>
      norm_num [sourceTest, base, PiLp.single_apply, Subtype.ext_iff, Prod.ext_iff,
        Complex.real_smul, lift, sourceRow, hj, phase_seed.2]
    ring

private def signedIndex (i : ℕ) (b : Bool) : Index :=
  if b then ((i : ℤ)-8,1) else -((i : ℤ)-8,1)

private theorem signed_mem (i : ℕ) (h : i ∈ Finset.range 17) (b : Bool) :
    signedIndex i b ∈ strip.waves := by
  rw [Finset.mem_range] at h
  cases b <;> simp [signedIndex, mem_strip, abs_le] <;> omega

theorem sum_pairs (f : strip.waves → ℝ) (g : ℤ → ℝ)
    (pos : ∀ j h, f ⟨(j,1),h⟩ = g j) (neg : ∀ j h, f ⟨-(j,1),h⟩ = g j) :
    ∑ k, f k = ∑ i ∈ Finset.range 17, 2 * g ((i : ℤ)-8) := by
  let d := Finset.range 17 ×ˢ (Finset.univ : Finset Bool)
  let m (k : ℕ × Bool) (h : k ∈ d) : strip.waves :=
    ⟨signedIndex k.1 k.2, signed_mem _ (Finset.mem_product.mp h).1 _⟩
  suffices (∑ i ∈ d, g ((i.1 : ℤ)-8)) = ∑ k, f k by
    rw [← this, Finset.sum_product]
    simp [two_mul]
  refine Finset.sum_bij m (fun _ _ => Finset.mem_univ _) ?_ ?_ ?_
  · rintro ⟨i,b⟩ hi ⟨j,c⟩ hj e
    have eq := congrArg Subtype.val e
    cases b <;> cases c <;> simp [m, signedIndex, Prod.ext_iff] at eq ⊢ <;> omega
  · intro k _
    induction k using waveCases with
    | pos j h =>
      have hj := (mem_strip _ |>.mp h).1
      simp only [abs_le] at hj
      refine ⟨((j+8).toNat,true), ?_, Subtype.ext ?_⟩
      · simp [d]; omega
      · simp [m, signedIndex]; omega
    | neg j h =>
      have hj := (mem_strip _ |>.mp h).1
      simp only [Prod.neg_mk, abs_neg, abs_le] at hj
      refine ⟨((j+8).toNat,false), ?_, Subtype.ext ?_⟩
      · simp [d]; omega
      · simp [m, signedIndex]; omega
  · rintro ⟨i,b⟩ h
    cases b
    · exact (neg _ _).symm
    · exact (pos _ _).symm

private theorem unit_inner (z : ℂ) (h : ‖z‖ = 1) (a b : ℝ) :
    ⟪z * a,z * b⟫_ℝ = a*b := by
  rw [mul_comm z, mul_comm z, ← Complex.real_smul, ← Complex.real_smul,
    real_inner_smul_left, real_inner_smul_right, real_inner_self_eq_norm_sq, h]
  ring

theorem lift_inner (x y : ℤ → ℝ) :
    ⟪lift x, lift y⟫_ℝ =
      ∑ i ∈ Finset.range 17, 2 * (x ((i : ℤ)-8) * y ((i : ℤ)-8)) := by
  rw [PiLp.inner_apply]
  refine sum_pairs _ (fun j => x j * y j) ?_ ?_
  · intro j h
    rw [lift_pos, lift_pos]
    exact unit_inner _ (phase_norm j) _ _
  · intro j h
    rw [lift_neg, lift_neg, map_mul, map_mul, conj_ofReal, conj_ofReal]
    exact unit_inner _ (by rw [norm_conj, phase_norm]) _ _

variable {x p : ℝ → strip.Field} {X P dX dP : ℤ → ℝ}

theorem density_eq (a b T t : ℝ)
    (hX : ∀ j, 6 < |j| → X j = 0) (hP : ∀ j, 6 < |j| → P j = 0)
    (hx : x t = lift X) (hp : p t = lift P)
    (hdx : deriv x t = lift dX) (hdp : deriv p t = lift dP) :
    density (velocity a b) T x p t =
      ∑ i ∈ Finset.range 17, densityRow a b T t X P dX dP ((i : ℤ)-8) := by
  simp only [density, lower, primalDefect, dualDefect, reverseOp, generator,
    LinearMap.sub_apply, hx, hp, hdx, hdp, transport_lift _ _ _ X hX,
    transport_lift _ _ _ P hP, damping_lift, source_lift, ← map_sub lift, ← map_add lift,
    ← map_smul lift, ← real_inner_self_eq_norm_sq, lift_inner, Finset.sum_div,
    ← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro i _
  simp only [densityRow, Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  ring

theorem endpoint_eq (T : ℝ) (hx : x T = lift X) (hp : p T = lift P) :
    endpoint T x p = ∑ i ∈ Finset.range 17, endpointRow T X P ((i : ℤ)-8) := by
  simp only [endpoint, hx, hp, source_lift, ← map_smul lift, ← map_add lift, ← map_sub lift,
    ← real_inner_self_eq_norm_sq, lift_inner, Finset.mul_sum, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  simp only [endpointRow, Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  ring

end
end Navier.Shear.Nonlinear.Column.Galerkin.Band.TwoRoll

/-- info: 'Navier.Shear.Nonlinear.Column.Galerkin.Band.TwoRoll.density_eq' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Shear.Nonlinear.Column.Galerkin.Band.TwoRoll.density_eq

/-- info: 'Navier.Shear.Nonlinear.Column.Galerkin.Band.TwoRoll.endpoint_eq' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Shear.Nonlinear.Column.Galerkin.Band.TwoRoll.endpoint_eq

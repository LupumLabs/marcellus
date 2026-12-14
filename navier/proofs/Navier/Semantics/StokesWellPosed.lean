import Navier.Semantics.TransientStokes
import Mathlib.LinearAlgebra.FiniteDimensional.Basic

/-! Exact finite coupled Stokes systems with a declared pressure anchor.

The viscosity and incidence tables are inputs. The pressure-gradient kernel must
contain only constants. These results concern real arithmetic, independently of
source enumeration, iterative solvers, floating evaluation, or continuum limits.
-/

namespace Navier.Semantics.StokesWellPosed

open Finset TransientStokes

noncomputable section

variable {cells faces links walls : ℕ}

/-- The topology and coefficients connect all pressure cells through the gradient. -/
def GradientConstantsOnly (p : CartesianProjection.Model cells faces) : Prop :=
  ∀ q : Fin cells → ℝ, p.gradient q = 0 → ∃ c : ℝ, q = fun _ => c

theorem dot_self_eq_zero (u : Fin faces → ℝ) : dot u u = 0 ↔ u = 0 := by
  constructor
  · intro hz
    funext i
    have term : u i ^ 2 ≤ dot u u := by
      simpa [dot, pow_two] using
        (single_le_sum (fun j _ => mul_self_nonneg (u j)) (mem_univ i))
    rw [hz] at term
    change u i = 0
    nlinarith [sq_nonneg (u i)]
  · intro hz
    simp [hz, dot]

/-- Backward Euler controls every velocity, hence also every divergence-free velocity. -/
theorem helmholtz_coercive (m : ChannelViscosity.Model faces links walls)
    (alpha : ℝ) (u : Fin faces → ℝ) :
    alpha * dot u u ≤ metric m alpha u u := by
  rw [metric_self]
  exact le_add_of_nonneg_right (m.dissipation_nonnegative u)

theorem metric_self_eq_zero (m : ChannelViscosity.Model faces links walls)
    (alpha : ℝ) (ha : 0 < alpha) (u : Fin faces → ℝ) :
    metric m alpha u u = 0 ↔ u = 0 := by
  constructor
  · intro hz
    have bound := helmholtz_coercive m alpha u
    have positive := dot_self_nonnegative u
    have zero : dot u u = 0 := by nlinarith
    exact (dot_self_eq_zero u).mp zero
  · intro hz
    simp [hz, metric, dot]

def gradientMap (p : CartesianProjection.Model cells faces) :
    (Fin cells → ℝ) →ₗ[ℝ] (Fin faces → ℝ) where
  toFun := p.gradient
  map_add' q r := by
    funext f
    simp only [CartesianProjection.Model.gradient, Pi.add_apply]
    ring
  map_smul' t q := by
    funext f
    simp only [CartesianProjection.Model.gradient, Pi.smul_apply, smul_eq_mul,
      RingHom.id_apply]
    ring

def divergenceMap (p : CartesianProjection.Model cells faces) :
    (Fin faces → ℝ) →ₗ[ℝ] (Fin cells → ℝ) where
  toFun := p.divergence
  map_add' u v := by
    funext i
    simp only [CartesianProjection.Model.divergence, Pi.add_apply, ← sum_add_distrib]
    apply sum_congr rfl
    intro f _
    split_ifs <;> ring
  map_smul' t u := by
    funext i
    simp only [CartesianProjection.Model.divergence, Pi.smul_apply, smul_eq_mul,
      RingHom.id_apply, mul_sum]
    apply sum_congr rfl
    intro f _
    split_ifs <;> ring

theorem gradient_sub (p : CartesianProjection.Model cells faces)
    (q r : Fin cells → ℝ) : p.gradient (q - r) = p.gradient q - p.gradient r :=
  (gradientMap p).map_sub q r

theorem coupled_homogeneous_velocity_zero (m : ChannelViscosity.Model faces links walls)
    (p : CartesianProjection.Model cells faces) (alpha : ℝ) (ha : 0 < alpha)
    (u : Fin faces → ℝ) (q : Fin cells → ℝ)
    (momentum : helmholtz m alpha u + p.gradient q = 0)
    (closed : p.divergence u = 0) : u = 0 := by
  have work : dot u (helmholtz m alpha u + p.gradient q) = 0 := by
    rw [momentum]
    simp [dot]
  rw [dot_add, gradient_orthogonal p u q closed, add_zero] at work
  exact (metric_self_eq_zero m alpha ha u).mp work

theorem anchored_gradient_zero (p : CartesianProjection.Model cells faces)
    (kernel : GradientConstantsOnly p) (anchor : Fin cells) (q : Fin cells → ℝ)
    (gradient : p.gradient q = 0) (anchored : q anchor = 0) : q = 0 := by
  obtain ⟨c, hc⟩ := kernel q gradient
  have hc0 : c = 0 := by simpa [hc] using anchored
  rw [hc, hc0]
  rfl

/-- Equality of the complete anchored pair follows from the coupled equations. -/
theorem coupled_pair_unique (m : ChannelViscosity.Model faces links walls)
    (p : CartesianProjection.Model cells faces) (kernel : GradientConstantsOnly p)
    (alpha : ℝ) (ha : 0 < alpha) (anchor : Fin cells)
    (b u v : Fin faces → ℝ) (q r : Fin cells → ℝ)
    (momentum_u : helmholtz m alpha u + p.gradient q = b)
    (momentum_v : helmholtz m alpha v + p.gradient r = b)
    (closed_u : p.divergence u = 0) (closed_v : p.divergence v = 0)
    (anchor_q : q anchor = 0) (anchor_r : r anchor = 0) : u = v ∧ q = r := by
  have homogeneous : helmholtz m alpha (u - v) + p.gradient (q - r) = 0 := by
    rw [map_sub, gradient_sub]
    calc
      helmholtz m alpha u - helmholtz m alpha v + (p.gradient q - p.gradient r) =
          (helmholtz m alpha u + p.gradient q) -
            (helmholtz m alpha v + p.gradient r) := by abel
      _ = 0 := by rw [momentum_u, momentum_v, sub_self]
  have closed : p.divergence (u - v) = 0 := by
    rw [divergence_sub, closed_u, closed_v, sub_self]
  have velocity_zero := coupled_homogeneous_velocity_zero m p alpha ha (u - v)
    (q - r) homogeneous closed
  have huv := sub_eq_zero.mp velocity_zero
  have pressure_gradient : p.gradient (q - r) = 0 := by
    simpa [velocity_zero] using homogeneous
  have pressure_zero := anchored_gradient_zero p kernel anchor (q - r) pressure_gradient
    (by simp [Pi.sub_apply, anchor_q, anchor_r])
  exact ⟨huv, sub_eq_zero.mp pressure_zero⟩

def anchoredPressure (anchor : Fin cells) : Submodule ℝ (Fin cells → ℝ) where
  carrier := {q | q anchor = 0}
  zero_mem' := rfl
  add_mem' := by
    intro q r hq hr
    change q anchor + r anchor = 0
    rw [hq, hr, add_zero]
  smul_mem' := by
    intro t q hq
    change t * q anchor = 0
    rw [hq, mul_zero]

/-- Reanchoring makes the coupled operator square without discarding a divergence constraint. -/
def anchorProjection (anchor : Fin cells) :
    (Fin cells → ℝ) →ₗ[ℝ] anchoredPressure anchor where
  toFun q := ⟨fun i => q i - q anchor, by change q anchor - q anchor = 0; ring⟩
  map_add' q r := by
    apply Subtype.ext
    funext i
    change (q + r) i - (q + r) anchor = (q i - q anchor) + (r i - r anchor)
    simp only [Pi.add_apply]
    ring
  map_smul' t q := by
    apply Subtype.ext
    funext i
    change t * q i - t * q anchor = t * (q i - q anchor)
    ring

/-- Zero reanchored divergence is constant. Its zero total and the anchor force that constant to vanish. -/
theorem divergence_eq_zero_of_reanchored (p : CartesianProjection.Model cells faces)
    (anchor : Fin cells) (u : Fin faces → ℝ)
    (reanchored : anchorProjection anchor (p.divergence u) = 0) :
    p.divergence u = 0 := by
  have constant (i : Fin cells) : p.divergence u i = p.divergence u anchor := by
    have hi := congrArg (fun q : anchoredPressure anchor => (q : Fin cells → ℝ) i) reanchored
    change p.divergence u i - p.divergence u anchor = 0 at hi
    exact sub_eq_zero.mp hi
  have total := p.divergence_total u
  simp only [constant, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul] at total
  have cells_positive : 0 < cells := lt_of_le_of_lt (Nat.zero_le anchor.val) anchor.isLt
  have cells_nonzero : (cells : ℝ) ≠ 0 := by exact_mod_cast cells_positive.ne'
  have anchor_zero : p.divergence u anchor = 0 := (mul_eq_zero.mp total).resolve_left cells_nonzero
  funext i
  simp [constant, anchor_zero]

def coupledMap (m : ChannelViscosity.Model faces links walls)
    (p : CartesianProjection.Model cells faces) (alpha : ℝ) (anchor : Fin cells) :
    ((Fin faces → ℝ) × anchoredPressure anchor) →ₗ[ℝ]
      ((Fin faces → ℝ) × anchoredPressure anchor) where
  toFun x := (helmholtz m alpha x.1 + gradientMap p x.2,
    anchorProjection anchor (divergenceMap p x.1))
  map_add' x y := by
    apply Prod.ext
    · change helmholtz m alpha (x.1 + y.1) +
        gradientMap p ((x.2 : Fin cells → ℝ) + (y.2 : Fin cells → ℝ)) =
        (helmholtz m alpha x.1 + gradientMap p x.2) +
          (helmholtz m alpha y.1 + gradientMap p y.2)
      rw [map_add, map_add]
      abel
    · change anchorProjection anchor (divergenceMap p (x.1 + y.1)) =
        anchorProjection anchor (divergenceMap p x.1) +
          anchorProjection anchor (divergenceMap p y.1)
      rw [map_add, map_add]
  map_smul' t x := by
    apply Prod.ext
    · change helmholtz m alpha (t • x.1) + gradientMap p (t • (x.2 : Fin cells → ℝ)) =
        t • (helmholtz m alpha x.1 + gradientMap p x.2)
      rw [map_smul, map_smul, smul_add]
    · change anchorProjection anchor (divergenceMap p (t • x.1)) =
        t • anchorProjection anchor (divergenceMap p x.1)
      rw [map_smul, map_smul]

theorem coupledMap_injective (m : ChannelViscosity.Model faces links walls)
    (p : CartesianProjection.Model cells faces) (kernel : GradientConstantsOnly p)
    (alpha : ℝ) (ha : 0 < alpha) (anchor : Fin cells) :
    Function.Injective (coupledMap m p alpha anchor) := by
  intro x y hxy
  have hz : coupledMap m p alpha anchor (x - y) = 0 := by rw [map_sub, hxy, sub_self]
  have momentum := congrArg Prod.fst hz
  have reanchored := congrArg Prod.snd hz
  change helmholtz m alpha (x.1 - y.1) +
    p.gradient ((x.2 : Fin cells → ℝ) - (y.2 : Fin cells → ℝ)) = 0 at momentum
  change anchorProjection anchor (p.divergence (x.1 - y.1)) = 0 at reanchored
  have closed := divergence_eq_zero_of_reanchored p anchor (x.1 - y.1) reanchored
  have velocity_zero := coupled_homogeneous_velocity_zero m p alpha ha (x.1 - y.1)
    ((x.2 : Fin cells → ℝ) - (y.2 : Fin cells → ℝ)) momentum closed
  have gradient_zero : p.gradient ((x.2 : Fin cells → ℝ) - (y.2 : Fin cells → ℝ)) = 0 := by
    simpa [velocity_zero] using momentum
  have pressure_zero := anchored_gradient_zero p kernel anchor
    ((x.2 : Fin cells → ℝ) - (y.2 : Fin cells → ℝ)) gradient_zero
    (by change (x.2 : Fin cells → ℝ) anchor - (y.2 : Fin cells → ℝ) anchor = 0
        rw [x.2.property, y.2.property, sub_self])
  apply Prod.ext (sub_eq_zero.mp velocity_zero)
  exact Subtype.ext (sub_eq_zero.mp pressure_zero)

/-- Existence uses injectivity of a finite-dimensional square coupled operator. -/
theorem coupled_exists (m : ChannelViscosity.Model faces links walls)
    (p : CartesianProjection.Model cells faces) (kernel : GradientConstantsOnly p)
    (alpha : ℝ) (ha : 0 < alpha) (anchor : Fin cells) (b : Fin faces → ℝ) :
    ∃ u : Fin faces → ℝ, ∃ q : Fin cells → ℝ,
      helmholtz m alpha u + p.gradient q = b ∧ p.divergence u = 0 ∧ q anchor = 0 := by
  have onto := LinearMap.surjective_of_injective (coupledMap_injective m p kernel alpha ha anchor)
  obtain ⟨x, hx⟩ := onto (b, 0)
  have momentum := congrArg Prod.fst hx
  have reanchored := congrArg Prod.snd hx
  change helmholtz m alpha x.1 + p.gradient (x.2 : Fin cells → ℝ) = b at momentum
  change anchorProjection anchor (p.divergence x.1) = 0 at reanchored
  exact ⟨x.1, x.2, momentum,
    divergence_eq_zero_of_reanchored p anchor x.1 reanchored, x.2.property⟩

theorem backwardEuler_pair_unique (m : ChannelViscosity.Model faces links walls)
    (p : CartesianProjection.Model cells faces) (kernel : GradientConstantsOnly p)
    (k : ℝ) (hk : 0 < k) (anchor : Fin cells)
    (old force u v : Fin faces → ℝ) (q r : Fin cells → ℝ)
    (solved_u : momentumResidual m p k old u force q = 0)
    (solved_v : momentumResidual m p k old v force r = 0)
    (closed_u : p.divergence u = 0) (closed_v : p.divergence v = 0)
    (anchor_q : q anchor = 0) (anchor_r : r anchor = 0) : u = v ∧ q = r := by
  rw [backwardEuler_residual_form, sub_eq_zero] at solved_u solved_v
  exact coupled_pair_unique m p kernel (1 / k) (one_div_pos.mpr hk) anchor
    ((1 / k) • old + force) u v q r solved_u solved_v closed_u closed_v anchor_q anchor_r

/-- The source velocity and force are arbitrary; only the returned velocity is divergence-free. -/
theorem backwardEuler_exists_unique (m : ChannelViscosity.Model faces links walls)
    (p : CartesianProjection.Model cells faces) (kernel : GradientConstantsOnly p)
    (k : ℝ) (hk : 0 < k) (anchor : Fin cells) (old force : Fin faces → ℝ) :
    ∃! pair : (Fin faces → ℝ) × (Fin cells → ℝ),
      momentumResidual m p k old pair.1 force pair.2 = 0 ∧
        p.divergence pair.1 = 0 ∧ pair.2 anchor = 0 := by
  obtain ⟨u, q, momentum, closed, anchored⟩ := coupled_exists m p kernel
    (1 / k) (one_div_pos.mpr hk) anchor ((1 / k) • old + force)
  have solved : momentumResidual m p k old u force q = 0 := by
    rw [backwardEuler_residual_form, momentum, sub_self]
  refine ⟨(u, q), ⟨solved, closed, anchored⟩, ?_⟩
  intro other hother
  have unique := backwardEuler_pair_unique m p kernel k hk anchor old force other.1 u
    other.2 q hother.1 solved hother.2.1 closed hother.2.2 anchored
  exact Prod.ext unique.1 unique.2

end
end Navier.Semantics.StokesWellPosed

/-- info: 'Navier.Semantics.StokesWellPosed.dot_self_eq_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.StokesWellPosed.dot_self_eq_zero

/-- info: 'Navier.Semantics.StokesWellPosed.helmholtz_coercive' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.StokesWellPosed.helmholtz_coercive

/-- info: 'Navier.Semantics.StokesWellPosed.metric_self_eq_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.StokesWellPosed.metric_self_eq_zero

/-- info: 'Navier.Semantics.StokesWellPosed.gradient_sub' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.StokesWellPosed.gradient_sub

/-- info: 'Navier.Semantics.StokesWellPosed.coupled_homogeneous_velocity_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.StokesWellPosed.coupled_homogeneous_velocity_zero

/-- info: 'Navier.Semantics.StokesWellPosed.anchored_gradient_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.StokesWellPosed.anchored_gradient_zero

/-- info: 'Navier.Semantics.StokesWellPosed.coupled_pair_unique' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.StokesWellPosed.coupled_pair_unique

/-- info: 'Navier.Semantics.StokesWellPosed.divergence_eq_zero_of_reanchored' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.StokesWellPosed.divergence_eq_zero_of_reanchored

/-- info: 'Navier.Semantics.StokesWellPosed.coupledMap_injective' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.StokesWellPosed.coupledMap_injective

/-- info: 'Navier.Semantics.StokesWellPosed.coupled_exists' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.StokesWellPosed.coupled_exists

/-- info: 'Navier.Semantics.StokesWellPosed.backwardEuler_pair_unique' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.StokesWellPosed.backwardEuler_pair_unique

/-- info: 'Navier.Semantics.StokesWellPosed.backwardEuler_exists_unique' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.StokesWellPosed.backwardEuler_exists_unique

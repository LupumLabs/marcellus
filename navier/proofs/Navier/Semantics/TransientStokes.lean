import Navier.Semantics.ChannelViscosity
import Mathlib.Algebra.QuadraticDiscriminant
import Mathlib.Algebra.BigOperators.Field

/-! Exact backward Euler on the signed Minerva viscous generator.

The supplied incidence and wall tables remain premises. Native arithmetic,
time truncation and continuum correspondence are separate obligations.
-/

namespace Navier.Semantics.TransientStokes

open Finset

noncomputable section

def dot {n : ℕ} (u v : Fin n → ℝ) : ℝ := ∑ i, u i * v i

theorem dot_comm {n : ℕ} (u v : Fin n → ℝ) : dot u v = dot v u := by
  simp [dot, mul_comm]

theorem dot_add {n : ℕ} (u v w : Fin n → ℝ) :
    dot u (v + w) = dot u v + dot u w := by
  simp [dot, mul_add, sum_add_distrib]

theorem dot_sub {n : ℕ} (u v w : Fin n → ℝ) :
    dot u (v - w) = dot u v - dot u w := by
  simp [dot, mul_sub, sum_sub_distrib]

def energy {n : ℕ} (u : Fin n → ℝ) : ℝ := dot u u / 2

theorem dot_self_nonnegative {n : ℕ} (u : Fin n → ℝ) : 0 ≤ dot u u := by
  exact sum_nonneg fun i _ => mul_self_nonneg (u i)

theorem backward_difference {n : ℕ} (old u : Fin n → ℝ) :
    dot u (u - old) = energy u - energy old + energy (u - old) := by
  simp only [energy, dot, Pi.sub_apply]
  simp only [sum_div, ← sum_add_distrib, ← sum_sub_distrib]
  apply sum_congr rfl
  intro i _
  ring

variable {cells faces links walls : ℕ}

def momentumResidual (m : ChannelViscosity.Model faces links walls)
    (p : CartesianProjection.Model cells faces) (k : ℝ)
    (old u force : Fin faces → ℝ) (pressure : Fin cells → ℝ) : Fin faces → ℝ :=
  fun i => (u i - old i) / k - m.rhs u i - force i + p.gradient pressure i

/-- Inexact divergence does pressure work, even when a solver reports convergence. -/
theorem backwardEuler_energy (m : ChannelViscosity.Model faces links walls)
    (p : CartesianProjection.Model cells faces) (k : ℝ) (hk : k ≠ 0)
    (old u force : Fin faces → ℝ) (pressure : Fin cells → ℝ) :
    energy u - energy old + energy (u - old) + k * m.dissipation u =
      k * dot u force + k * dot u (momentumResidual m p k old u force pressure) +
        k * dot pressure (p.divergence u) := by
  have time := backward_difference old u
  have work := m.forced_work p u force pressure
  have residual :
      k * dot u (momentumResidual m p k old u force pressure) =
        dot u (u - old) - k * dot u (fun i => m.rhs u i + force i - p.gradient pressure i) := by
    simp only [dot, mul_sum, ← sum_sub_distrib, momentumResidual, Pi.sub_apply]
    apply sum_congr rfl
    intro i _
    field_simp
    ring
  change dot u (fun i => m.rhs u i + force i - p.gradient pressure i) =
    -m.dissipation u + dot u force + dot pressure (p.divergence u) at work
  rw [work, time] at residual
  linarith

theorem backwardEuler_unforced_decay (m : ChannelViscosity.Model faces links walls)
    (p : CartesianProjection.Model cells faces) (k : ℝ) (hk : 0 < k)
    (old u : Fin faces → ℝ) (pressure : Fin cells → ℝ)
    (solved : momentumResidual m p k old u 0 pressure = 0)
    (closed : p.divergence u = 0) : energy u ≤ energy old := by
  have balance := backwardEuler_energy m p k hk.ne' old u 0 pressure
  simp only [solved, closed, dot, Pi.zero_apply, mul_zero, sum_const_zero, add_zero] at balance
  have htime : 0 ≤ energy (u - old) := div_nonneg (dot_self_nonnegative _) (by norm_num)
  have hvisc := mul_nonneg hk.le (m.dissipation_nonnegative u)
  linarith

def helmholtz (m : ChannelViscosity.Model faces links walls) (alpha : ℝ) :
    (Fin faces → ℝ) →ₗ[ℝ] (Fin faces → ℝ) :=
  alpha • (LinearMap.id : (Fin faces → ℝ) →ₗ[ℝ] (Fin faces → ℝ)) - m.generator

theorem helmholtz_apply (m : ChannelViscosity.Model faces links walls)
    (alpha : ℝ) (u : Fin faces → ℝ) (i : Fin faces) :
    helmholtz m alpha u i = alpha * u i - m.rhs u i := by
  simp [helmholtz, m.rhs_eq_generator]

theorem backwardEuler_residual_form (m : ChannelViscosity.Model faces links walls)
    (p : CartesianProjection.Model cells faces) (k : ℝ)
    (old u force : Fin faces → ℝ) (pressure : Fin cells → ℝ) :
    momentumResidual m p k old u force pressure =
      helmholtz m (1 / k) u + p.gradient pressure - ((1 / k) • old + force) := by
  funext i
  simp only [momentumResidual, Pi.add_apply, Pi.sub_apply, Pi.smul_apply,
    smul_eq_mul, helmholtz_apply]
  ring

def metric (m : ChannelViscosity.Model faces links walls) (alpha : ℝ)
    (u v : Fin faces → ℝ) : ℝ := dot u (helmholtz m alpha v)

theorem metric_add (m : ChannelViscosity.Model faces links walls) (alpha : ℝ)
    (u v w : Fin faces → ℝ) :
    metric m alpha u (v + w) = metric m alpha u v + metric m alpha u w := by
  simp [metric, map_add, dot_add]

theorem metric_sub (m : ChannelViscosity.Model faces links walls) (alpha : ℝ)
    (u v w : Fin faces → ℝ) :
    metric m alpha u (v - w) = metric m alpha u v - metric m alpha u w := by
  simp [metric, map_sub, dot_sub]

theorem metric_self (m : ChannelViscosity.Model faces links walls) (alpha : ℝ)
    (u : Fin faces → ℝ) :
    metric m alpha u u = alpha * dot u u + m.dissipation u := by
  simp only [metric, dot, helmholtz_apply, mul_sub, sum_sub_distrib]
  rw [m.work]
  simp only [sub_neg_eq_add, mul_sum]
  congr 1
  apply sum_congr rfl
  intro i _
  ring

theorem metric_nonnegative (m : ChannelViscosity.Model faces links walls) (alpha : ℝ)
    (ha : 0 ≤ alpha) (u : Fin faces → ℝ) : 0 ≤ metric m alpha u u := by
  rw [metric_self]
  exact add_nonneg (mul_nonneg ha (dot_self_nonnegative u)) (m.dissipation_nonnegative u)

theorem viscous_pairing (m : ChannelViscosity.Model faces links walls)
    (u v : Fin faces → ℝ) :
    dot u (m.rhs v) =
      -(∑ f, (m.rate f : ℝ) * (u (m.head f) - u (m.tail f)) *
        (v (m.head f) - v (m.tail f))) -
      ∑ w, (m.wallRate w : ℝ) * u (m.wallNode w) * v (m.wallNode w) := by
  have interior :
      (∑ i, ∑ f, u i * ((if i = m.tail f then (m.rate f : ℝ) *
        (v (m.head f) - v (m.tail f)) else 0) -
        (if i = m.head f then (m.rate f : ℝ) *
        (v (m.head f) - v (m.tail f)) else 0))) =
        -(∑ f, (m.rate f : ℝ) * (u (m.head f) - u (m.tail f)) *
          (v (m.head f) - v (m.tail f))) := by
    rw [sum_comm, ← sum_neg_distrib]
    apply sum_congr rfl
    intro f _
    simp only [mul_sub, mul_ite, mul_zero, sum_sub_distrib, sum_ite_eq', mem_univ, ite_true]
    ring
  have wall :
      (∑ i, ∑ w, u i * (if i = m.wallNode w then
        (m.wallRate w : ℝ) * v (m.wallNode w) else 0)) =
        ∑ w, (m.wallRate w : ℝ) * u (m.wallNode w) * v (m.wallNode w) := by
    rw [sum_comm]
    apply sum_congr rfl
    intro w _
    simp only [mul_ite, mul_zero, sum_ite_eq', mem_univ, ite_true]
    ring
  simp only [dot, ChannelViscosity.Model.rhs, mul_sub, sum_sub_distrib, mul_sum]
  simp only [mul_sub, sum_sub_distrib] at interior
  rw [interior, wall]

theorem metric_symm (m : ChannelViscosity.Model faces links walls) (alpha : ℝ)
    (u v : Fin faces → ℝ) : metric m alpha u v = metric m alpha v u := by
  have expand (a b : Fin faces → ℝ) :
      metric m alpha a b = alpha * dot a b - dot a (m.rhs b) := by
    simp only [metric, dot, helmholtz_apply, mul_sub, sum_sub_distrib, mul_sum]
    congr 1
    apply sum_congr rfl
    intro i _
    ring
  rw [expand, expand, dot_comm u v, viscous_pairing, viscous_pairing]
  simp only [mul_comm, mul_left_comm]

theorem metric_smul (m : ChannelViscosity.Model faces links walls) (alpha t : ℝ)
    (u v : Fin faces → ℝ) : metric m alpha u (t • v) = t * metric m alpha u v := by
  simp only [metric, map_smul, dot, Pi.smul_apply, smul_eq_mul, mul_sum]
  apply sum_congr rfl
  intro i _
  ring

theorem metric_cauchy (m : ChannelViscosity.Model faces links walls) (alpha : ℝ)
    (ha : 0 ≤ alpha) (u v : Fin faces → ℝ) :
    metric m alpha u v ^ 2 ≤ metric m alpha u u * metric m alpha v v := by
  have polynomial : ∀ t : ℝ,
      0 ≤ metric m alpha v v * (t * t) + (2 * metric m alpha u v) * t +
        metric m alpha u u := by
    intro t
    have h := metric_nonnegative m alpha ha (u + t • v)
    rw [metric_add, metric_smul, metric_symm m alpha (u + t • v) u,
      metric_add, metric_smul, metric_symm m alpha (u + t • v) v,
      metric_add, metric_smul, metric_symm m alpha v u] at h
    nlinarith
  have bound := discrim_le_zero polynomial
  dsimp [discrim] at bound
  nlinarith

theorem helmholtz_injective (m : ChannelViscosity.Model faces links walls)
    (alpha : ℝ) (ha : 0 < alpha) : Function.Injective (helmholtz m alpha) := by
  intro u v huv
  have hz : helmholtz m alpha (u - v) = 0 := by simp [map_sub, huv]
  have hq : metric m alpha (u - v) (u - v) = 0 := by simp [metric, hz, dot]
  rw [metric_self] at hq
  have hs := dot_self_nonnegative (u - v)
  have hd := m.dissipation_nonnegative (u - v)
  have total : dot (u - v) (u - v) = 0 := by nlinarith
  funext i
  have term : (u i - v i) ^ 2 ≤ dot (u - v) (u - v) := by
    simpa [dot, pow_two] using
      (single_le_sum (fun j _ => mul_self_nonneg ((u - v) j)) (mem_univ i))
  rw [total] at term
  nlinarith [sq_nonneg (u i - v i)]

theorem divergence_sub (p : CartesianProjection.Model cells faces)
    (u v : Fin faces → ℝ) : p.divergence (u - v) = p.divergence u - p.divergence v := by
  funext i
  simp only [CartesianProjection.Model.divergence, Pi.sub_apply, ← sum_sub_distrib]
  apply sum_congr rfl
  intro f _
  split_ifs <;> ring

theorem gradient_orthogonal (p : CartesianProjection.Model cells faces)
    (u : Fin faces → ℝ) (pressure : Fin cells → ℝ) (closed : p.divergence u = 0) :
    dot u (p.gradient pressure) = 0 := by
  have h := p.pairing pressure u
  change dot pressure (p.divergence u) = -dot (p.gradient pressure) u at h
  simp only [closed, dot, Pi.zero_apply, mul_zero, sum_const_zero] at h
  simpa [dot, mul_comm] using (neg_eq_zero.mp h.symm)

theorem metric_difference (m : ChannelViscosity.Model faces links walls) (alpha : ℝ)
    (u v : Fin faces → ℝ) :
    metric m alpha (u - v) (u - v) =
      metric m alpha u u - 2 * metric m alpha u v + metric m alpha v v := by
  rw [metric_sub, metric_symm m alpha (u - v) u, metric_sub,
    metric_symm m alpha (u - v) v, metric_sub, metric_symm m alpha v u]
  ring

theorem metric_difference_bound (m : ChannelViscosity.Model faces links walls)
    (alpha : ℝ) (ha : 0 ≤ alpha) (u v : Fin faces → ℝ) (a b : ℝ)
    (a_nonneg : 0 ≤ a) (b_nonneg : 0 ≤ b)
    (hu : metric m alpha u u ≤ a ^ 2) (hv : metric m alpha v v ≤ b ^ 2) :
    metric m alpha (u - v) (u - v) ≤ (a + b) ^ 2 := by
  have cs := metric_cauchy m alpha ha u v
  have product : metric m alpha u u * metric m alpha v v ≤ a ^ 2 * b ^ 2 :=
    mul_le_mul hu hv (metric_nonnegative m alpha ha v) (sq_nonneg a)
  have hab := mul_nonneg a_nonneg b_nonneg
  have cross : -(a * b) ≤ metric m alpha u v := by nlinarith
  rw [metric_difference]
  nlinarith

end
end Navier.Semantics.TransientStokes

/-- info: 'Navier.Semantics.TransientStokes.backwardEuler_energy' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.TransientStokes.backwardEuler_energy

/-- info: 'Navier.Semantics.TransientStokes.backwardEuler_unforced_decay' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.TransientStokes.backwardEuler_unforced_decay

/-- info: 'Navier.Semantics.TransientStokes.helmholtz_injective' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.TransientStokes.helmholtz_injective

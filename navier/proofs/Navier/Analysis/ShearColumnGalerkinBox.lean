import Navier.Analysis.ShearColumnGalerkinGrid
import Mathlib.Tactic.Module

/-!
# Cover a rectangle of velocity histories with four time-grid checks

Freeze both trials and the time mesh. The residual density is convex
in the transport operator. Subtract the tangent to the launch cost
before interpolation, so the quantity being bounded remains convex.
-/

namespace Navier.Shear.Nonlinear.Column.Galerkin.Band

open SignedReturn Set
open scoped InnerProductSpace

set_option autoImplicit false
noncomputable section

variable {S : Band} {T : ℝ} {x p : ℝ → S.Field} {n : ℕ} {knot : ℕ → ℝ}
  {V W U : ℝ → Velocity} {k A B : ℝ}

private theorem sq_mix (hk : k ∈ Icc (0:ℝ) 1) (y z : S.Field) :
    ‖(1-k) • y + k • z‖^2 ≤ (1-k)*‖y‖^2 + k*‖z‖^2 := by
  have h := mul_nonneg (mul_nonneg hk.1 (sub_nonneg.mpr hk.2)) (sq_nonneg ‖y-z‖)
  rw [norm_sub_sq_real] at h
  rw [norm_add_sq_real, real_inner_smul_left, real_inner_smul_right, norm_smul, norm_smul,
    Real.norm_eq_abs, Real.norm_eq_abs, mul_pow, mul_pow, sq_abs, sq_abs]
  linarith only [h]

private theorem density_mix (hk : k ∈ Icc (0:ℝ) 1) (t : ℝ)
    (mix : ∀ s z, S.transport (U s) z = (1-k) • S.transport (V s) z + k • S.transport (W s) z) :
    density U T x p t ≤ (1-k)*density V T x p t + k*density W T x p t := by
  have pr : primalDefect U T x t =
      (1-k) • primalDefect V T x t + k • primalDefect W T x t := by
    simp only [primalDefect, reverseOp, generator, LinearMap.sub_apply, mix]
    module
  let q := fun V => primalDefect V T x t - (2*t) • dualDefect V T p t
  have qr : q U = (1-k) • q V + k • q W := by
    simp only [q, pr, dualDefect, mix]
    module
  have sq := sq_mix hk (q V) (q W)
  rw [← qr] at sq
  unfold q at sq
  rw [pr] at sq
  simp only [density, lower, pr, inner_add_right, real_inner_smul_right]
  linarith only [sq]

/-- A bound is witnessed by a whole mesh of upper bounds, with one
pair of paths shared across all interpolation vertices. -/
def Encloses (V : ℝ → Velocity) (T : ℝ) (x p : ℝ → S.Field) (n : ℕ)
    (knot : ℕ → ℝ) (A : ℝ) :=
  ∃ w : Grid V T x p, w.n = n ∧ w.knot = knot ∧ w.price ≤ A

theorem Encloses.mix (left : Encloses V T x p n knot A) (right : Encloses W T x p n knot B)
    (hk : k ∈ Icc (0:ℝ) 1)
    (mix : ∀ s z, S.transport (U s) z = (1-k) • S.transport (V s) z + k • S.transport (W s) z) :
    Encloses U T x p n knot ((1-k)*A+k*B) := by
  obtain ⟨v,rfl,rfl,hv⟩ := left
  obtain ⟨w,hn,hw,hb⟩ := right
  let z : Grid U T x p := {
    n := v.n, knot := v.knot, cap := fun i => (1-k)*v.cap i+k*w.cap i
    first := v.first, last := v.last, order := v.order
    seed := v.seed, primal := v.primal, dual := v.dual
    check := by
      intro i hi t ht
      obtain ⟨dx,dp,cap⟩ := v.check i hi t ht
      have other := (w.check i (hn.symm ▸ hi) t (by rwa [hw])).2.2
      exact ⟨dx,dp,(density_mix hk t mix).trans (add_le_add
        (mul_le_mul_of_nonneg_left cap (sub_nonneg.mpr hk.2))
        (mul_le_mul_of_nonneg_left other hk.1))⟩ }
  refine ⟨z,rfl,rfl,le_trans ?_ (add_le_add
    (mul_le_mul_of_nonneg_left hv (sub_nonneg.mpr hk.2))
    (mul_le_mul_of_nonneg_left hb hk.1))⟩
  apply le_of_eq
  simp only [Grid.price, z, hn, hw, mul_add, Finset.mul_sum]
  rw [add_add_add_comm]
  congr 1
  · ring
  rw [← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun _ _ => by ring

namespace TwoRoll

open scoped ComplexConjugate
open Pair

/-- The two vertical velocity harmonics after translating the sine
detector and both harmonics by π/2 in y. -/
private def pair (d : Index) (z : ℂ) (j : Index) :=
  (if j = d then z else 0) + (if j = -d then conj z else 0)

private theorem opposite (d : Index) (z : ℂ) (j : Index) :
    pair d z (-j) = conj (pair d z j) := by
  simp only [pair, neg_eq_iff_eq_neg, neg_neg]
  split_ifs <;> simp [add_comm]

private def first (s : ℝ) := pair (1,0) (-Real.exp (-s))

private def second (s : ℝ) := pair (2,0) (-Complex.I * Real.exp (-4*s))

/-- B_z = −2a exp(−s) cos y + 2b exp(−4s) sin(2y). -/
def velocity (a b s : ℝ) : Velocity where
  y _ := 0
  z j := a * first s j + b * second s j
  real_y _ := by simp
  real_z j := by simp only [first, second, opposite, map_add, map_mul, Complex.conj_ofReal]
  divergence := by
    rintro ⟨i,j⟩
    by_cases h : j = 0
    · simp [h]
    simp [first, second, pair, Prod.ext_iff, h]

/-- Zero extension is part of the residual, including at the two
guard rows where a truncated trial is identically zero. -/
def coeff (q : S.Field) (j : Index) := if h : j ∈ S.waves then q ⟨j,h⟩ else 0

private theorem single (q : S.Field) (j d : Index) (z : ℂ) :
    ∑ m : S.waves, (if j - m.val = d then z else 0) * q m = z * coeff q (j-d) := by
  by_cases h : j-d ∈ S.waves
  · rw [Finset.sum_eq_single (⟨j-d,h⟩ : S.waves)]
    · simp [coeff, h]
    · intro m _ hm
      have off : j - m.val ≠ d := by
        intro e
        exact hm (Subtype.ext (by simp [← e]))
      rw [if_neg off, zero_mul]
    · simp
  rw [coeff, dif_neg h, mul_zero]
  apply Finset.sum_eq_zero
  intro i _
  have off : j - i.val ≠ d := by
    intro e
    apply h
    rw [← e, sub_sub_cancel]
    exact i.property
  rw [if_neg off, zero_mul]

private theorem shift (q : S.Field) (j d : Index) (z : ℂ) :
    ∑ m : S.waves, pair d z (j - m.val) * q m =
      z * coeff q (j-d) + conj z * coeff q (j+d) := by
  simp only [pair, add_mul, Finset.sum_add_distrib, single, sub_neg_eq_add]

open Complex in
/-- Sine coefficients after translating by π/2. -/
def phase (j : ℤ) := -I * I^j

theorem phase_norm (j : ℤ) : ‖phase j‖ = 1 := by
  simp [phase, norm_zpow]

theorem phase_seed : phase 1 = 1 ∧ phase 0 = -Complex.I := by
  norm_num [phase]

open Complex in
theorem stencil (q : S.Field) (a b s : ℝ) (j : ℤ) (hj : (j,1) ∈ S.waves)
    (v : ℤ → ℝ) (hv : ∀ i, coeff q (i,1) = phase i * v i) :
    S.transport (velocity a b s) q ⟨(j,1),hj⟩ =
      phase j * ↑(a * Real.exp (-s) * (v (j+1) - v (j-1)) +
        b * Real.exp (-4*s) * (v (j+2) - v (j-2))) := by
  have row (m : S.waves) : (velocity a b s).edge (j,1) m * q m =
      I * (a * (first s ((j,1)-m.val) * q m) + b * (second s ((j,1)-m.val) * q m)) := by
    rw [Velocity.on_output]
    simp only [velocity, mul_zero, zero_add, Int.cast_one, one_mul]
    ring
  change ∑ m : S.waves, (velocity a b s).edge (j,1) m * q m = _
  simp only [row, ← Finset.mul_sum, Finset.sum_add_distrib, first, second, shift,
    Prod.mk_sub_mk, Prod.mk_add_mk, sub_zero, add_zero, hv]
  simp only [map_mul, map_neg, conj_I, conj_ofReal, phase, zpow_add₀ I_ne_zero,
    zpow_sub₀ I_ne_zero, zpow_ofNat, I_sq, div_eq_mul_inv, inv_neg, inv_one]
  push_cast
  ring_nf
  simp [I_sq]
  ring

def lerp (k a b : ℝ) := (1-k)*a + k*b

private theorem transport (a b e f k s : ℝ) (z : S.Field) :
    S.transport (velocity (lerp k a e) (lerp k b f) s) z =
      (1-k) • S.transport (velocity a b s) z + k • S.transport (velocity e f s) z := by
  ext j
  simp only [Band.transport, LinearMap.coe_mk, AddHom.coe_mk, PiLp.add_apply, PiLp.smul_apply,
    Complex.real_smul, Finset.mul_sum, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  simp only [Velocity.edge, velocity, lerp]
  push_cast
  ring

def tangent (a b : ℝ) := 2*(1.8*a - 0.53*b) - 1.8^2 - 0.53^2

def Fits (T : ℝ) (x p : ℝ → S.Field) (n : ℕ) (knot : ℕ → ℝ) (a b alpha : ℝ) :=
  Encloses (velocity a b) T x p n knot (alpha + 0.192 * tangent a b)

variable {a b e f alpha : ℝ}

theorem Fits.mix (l : Fits T x p n knot a b alpha) (r : Fits T x p n knot e f alpha)
    (hk : k ∈ Icc (0:ℝ) 1) :
    Fits T x p n knot (lerp k a e) (lerp k b f) alpha := by
  unfold Fits at *
  convert l.mix r hk (transport a b e f k) using 1
  unfold tangent lerp
  ring

private theorem blend {l r y : ℝ} (h : y ∈ Icc l r) (lt : l < r) :
    ∃ k ∈ Icc (0:ℝ) 1, y = lerp k l r := by
  refine ⟨(y-l)/(r-l), ⟨div_nonneg (sub_nonneg.mpr h.1) (by linarith),
    (div_le_one (by linarith : 0 < r-l)).mpr (by linarith [h.2])⟩, ?_⟩
  unfold lerp
  have := sub_ne_zero.mpr lt.ne'
  field_simp
  ring

/-- Four enclosures on identical nodes and trials control every
intermediate velocity. No convexity of the optimizing solution is used. -/
theorem rectangle (ll : Fits T x p n knot 1.65 (-0.68) alpha)
    (hl : Fits T x p n knot 1.95 (-0.68) alpha)
    (lh : Fits T x p n knot 1.65 (-0.38) alpha)
    (hh : Fits T x p n knot 1.95 (-0.38) alpha)
    (ha : a ∈ Icc (1.65:ℝ) 1.95) (hb : b ∈ Icc (-0.68:ℝ) (-0.38))
    {u : ℝ → S.Field} {d : ℝ} (flow : Projected (velocity a b) T u x p d) :
    ⟪S.detector,u T⟫_ℝ / 2 ≤ alpha + 0.192 * (a^2 + b^2 + ‖u 0‖^2 / 2 + d) := by
  obtain ⟨i,hi,rfl⟩ := blend ha (by norm_num)
  obtain ⟨j,hj,rfl⟩ := blend hb (by norm_num)
  have same (l y : ℝ) : lerp l y y = y := by unfold lerp; ring
  have box := (ll.mix hl hi).mix (lh.mix hh hi) hj
  rw [same, same i (-0.68), same i (-0.38)] at box
  obtain ⟨w,_,_,price⟩ := box
  unfold tangent at price
  linarith only [price, w.projected_bound flow, sq_nonneg (lerp i 1.65 1.95 - 1.8),
    sq_nonneg (lerp j (-0.68) (-0.38) + 0.53)]

end TwoRoll
end
end Navier.Shear.Nonlinear.Column.Galerkin.Band

/-- info: 'Navier.Shear.Nonlinear.Column.Galerkin.Band.TwoRoll.rectangle' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Shear.Nonlinear.Column.Galerkin.Band.TwoRoll.rectangle

/-- info: 'Navier.Shear.Nonlinear.Column.Galerkin.Band.TwoRoll.stencil' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Shear.Nonlinear.Column.Galerkin.Band.TwoRoll.stencil

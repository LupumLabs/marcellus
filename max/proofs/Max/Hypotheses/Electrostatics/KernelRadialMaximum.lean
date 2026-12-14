import Max.Hypotheses.Electrostatics.KernelRotationCasimir
import Mathlib.Analysis.Calculus.DerivativeTest

/-! # Maximum principle for a finite harmonic extension

At an interior minimum, the radial second derivative and all three
rotation second derivatives are nonnegative. The Casimir identity
makes their weighted sum strictly negative after subtracting a small
positive multiple of the radius.
-/

namespace Max.Hypotheses.Electrostatics.SpherePolynomial.RepresentedKernel

set_option autoImplicit false
noncomputable section

open Module MeasureTheory Finset Filter Topology
open scoped RealInnerProductSpace

namespace RadialMaximum

private theorem second_nonneg {f d : ℝ → ℝ} {x q : ℝ}
    (h : IsLocalMin f x) (hd : ∀ t, HasDerivAt f (d t) t) (hd₂ : HasDerivAt d q x) :
    0 ≤ q := by
  have eq : deriv f = d := funext fun t => (hd t).deriv
  have e : deriv (deriv f) x = q := by rw [eq, hd₂.deriv]
  by_contra! neg
  have mx := isLocalMax_of_deriv_deriv_neg (e.trans_lt neg) h.deriv_eq_zero
    (hd x).continuousAt
  have he : f =ᶠ[𝓝 x] fun _ => f x := by
    filter_upwards [h, mx] with y hy hy'
    exact le_antisymm hy' hy
  have z := he.deriv.deriv_eq
  rw [e] at z
  exact neg.ne (by simpa using z)

private theorem radial_term (s : ℝ) (n : ℕ) :
    s^2 * (n * (↑(n-1) * s^(n-1-1))) + 2*s * (n * s^(n-1)) =
      n * (n+1 : ℝ) * s^n := by
  rcases n with _ | _ | n
  · simp
  · norm_num
  · simp only [Nat.add_sub_cancel, Nat.cast_succ, pow_succ]
    ring

private theorem radial_test {D : ℕ} (a : Fin (D+1) → ℝ) {s ε : ℝ}
    (h : IsLocalMin (fun t => (∑ i, t^i.val * a i) - ε*t) s) :
    2*ε*s ≤ ∑ i, i.val * (i.val+1 : ℝ) * s^i.val * a i := by
  let d (t : ℝ) := (∑ i, (i.val * t^(i.val-1)) * a i) - ε
  have hd (t : ℝ) : HasDerivAt (fun u => (∑ i, u^i.val * a i) - ε*u) (d t) t := by
    simpa only [d, mul_one] using! (HasDerivAt.fun_sum (u := univ)
      (fun i _ => (hasDerivAt_pow i.val t).mul_const (a i))).sub
      ((hasDerivAt_id' t).const_mul ε)
  have hd₂ : HasDerivAt d (∑ i, (i.val * (↑(i.val-1) * s^(i.val-1-1))) * a i) s := by
    exact (HasDerivAt.fun_sum (u := univ) (fun i _ =>
      ((hasDerivAt_pow (i.val-1) s).const_mul (i.val : ℝ)).mul_const (a i))).sub_const ε
  have pos := mul_nonneg (sq_nonneg s) (second_nonneg h hd hd₂)
  have z := h.hasDerivAt_eq_zero (hd s)
  unfold d at z
  simp_rw [← radial_term, add_mul, mul_assoc (s^2), mul_assoc (2*s), sum_add_distrib,
    ← mul_sum]
  rw [sub_eq_zero.mp z]
  linarith only [pos]

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [FiniteDimensional ℝ V] {m n D : ℕ} {f : V → ℝ}
  (dim : finrank ℝ V = 3)

open Rotation

private theorem rotation_deriv (j : Fin 3) (x : V) (t : ℝ) :
    HasDerivAt (fun u => turn dim j u x) (velocity dim j (turn dim j t x)) t := by
  let u := basis dim j
  let v := basis dim (j+1)
  let p := ⟪u, x⟫ • u + ⟪v, x⟫ • v
  let a := velocity dim j x
  have ne : j ≠ j+1 := by fin_cases j <;> decide
  have hu : velocity dim j u = v := by
    simp only [u, v, velocity_apply, real_inner_self_eq_norm_sq, (basis dim).orthonormal.1,
      (basis dim).orthonormal.inner_eq_zero ne.symm, one_pow, one_smul, zero_smul, sub_zero]
  have hv : velocity dim j v = -u := by
    simp only [u, v, velocity_apply, real_inner_self_eq_norm_sq, (basis dim).orthonormal.1,
      (basis dim).orthonormal.inner_eq_zero ne, one_pow, one_smul, zero_smul, zero_sub]
  have hp : velocity dim j p = a := by
    unfold p
    rw [map_add, map_smul, map_smul, hu, hv, smul_neg, ← sub_eq_add_neg]
    rfl
  have ha : velocity dim j a = -p := by
    rw [show a = ⟪u, x⟫ • v - ⟪v, x⟫ • u from rfl, map_sub, map_smul, map_smul, hu, hv,
      smul_neg, sub_eq_add_neg, ← neg_add]
  have eq (r : ℝ) : turn dim j r x = x + (Real.cos r - 1) • p + Real.sin r • a := rfl
  have vel : velocity dim j (turn dim j t x) =
      0 + (-Real.sin t) • p + Real.cos t • a := by
    rw [eq, map_add, map_add, map_smul, map_smul, hp, ha, smul_neg, neg_smul, zero_add,
      sub_smul, one_smul]
    change a + (_ - a) + _ = _
    abel
  simp_rw [vel, eq]
  exact ((hasDerivAt_const t x).fun_add
    (((Real.hasDerivAt_cos t).sub_const 1).smul_const p)).fun_add
      ((Real.hasDerivAt_sin t).smul_const a)

private theorem orbit_deriv (j : Fin 3) (hf : f ∈ space V n) (x : V) (t : ℝ) :
    HasDerivAt (fun u => f (turn dim j u x)) (X dim j f (turn dim j t x)) t := by
  rw [Rotation.apply dim j hf]
  exact (differentiable hf _).hasFDerivAt.comp_hasDerivAt t (rotation_deriv dim j x t)

variable [MeasurableSpace V] [BorelSpace V] {g : Fin (D+1) → V → ℝ}

private theorem angular_test (hg : ∀ i, HarmonicLayer i.val (g i)) (x : V) (hx : ‖x‖ = 1)
    (s : ℝ) (h : ∀ j, IsLocalMin (fun t => ∑ i, s^i.val * g i (turn dim j t x)) 0) :
    (∑ i, i.val * (i.val+1 : ℝ) * s^i.val * g i x) ≤ 0 := by
  have test (j : Fin 3) : 0 ≤ ∑ i, s^i.val * X dim j (X dim j (g i)) x := by
    let d (t : ℝ) := ∑ i, s^i.val * X dim j (g i) (turn dim j t x)
    have hd (t : ℝ) : HasDerivAt (fun u => ∑ i, s^i.val * g i (turn dim j u x)) (d t) t :=
      HasDerivAt.fun_sum fun i _ =>
        (orbit_deriv dim j (hg i).mem x t).const_mul (s^i.val)
    apply second_nonneg (h j) hd
    exact HasDerivAt.fun_sum fun i _ =>
      (Rotation.hasDerivAt dim j (Rotation.mem dim j (hg i).mem) x).const_mul (s^i.val)
  have pos := sum_nonneg (s := univ) fun j _ => test j
  rw [sum_comm] at pos
  apply neg_nonneg.mp
  refine pos.trans_eq ?_
  rw [← sum_neg_distrib]
  refine sum_congr rfl fun i _ => ?_
  rw [← mul_sum, eigen dim (hg i) x hx]
  ring

include dim in
private theorem center (hg : ∀ i, HarmonicLayer i.val (g i))
    (boundary : ∀ x : UnitNode V, 0 ≤ ∑ i, g i x.val) (z : V) : 0 ≤ g 0 z := by
  obtain ⟨k, _, p, _, hp, _, _, w, hw, mass, rule⟩ := exists_area_quadrature (basis dim) 0 D
  have hz (i : Fin D) : ∑ j, w j * g i.succ (p j) = 0 := by
    have hi : Band.Layer i.val (g i.succ) := hg i.succ
    rw [rule _ (mono i.isLt hi.1)]
    simpa only [Band.pair, mul_one] using hi.2 (fun _ => 1) (const_mem 1)
  have hz₀ (y : V) : g 0 y = g 0 z := by
    have h₀ : g 0 ∈ space V 0 := hg 0
    rw [space, pow_zero] at h₀
    obtain ⟨c, eq⟩ := Submodule.mem_one.mp h₀
    rw [← eq]
    rfl
  have h : 0 ≤ ∑ j, w j * ∑ i, g i (p j) :=
    sum_nonneg fun j _ => mul_nonneg (hw j).le (boundary ⟨p j,hp j⟩)
  simp only [mul_sum] at h
  rw [sum_comm, Fin.sum_univ_succ] at h
  simpa only [hz, sum_const_zero, add_zero, hz₀, ← sum_mul, mass, one_mul] using h

end RadialMaximum

open RadialMaximum

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V]

/-- Finite harmonic extension preserves nonnegativity throughout the ball. -/
theorem extension_nonneg (dim : finrank ℝ V = 3) {D : ℕ} (g : Fin (D+1) → V → ℝ)
    (hg : ∀ i, HarmonicLayer i.val (g i))
    (boundary : ∀ x : UnitNode V, 0 ≤ ∑ i, g i x.val)
    {r : ℝ} (hr : 0 < r ∧ r ≤ 1) (x : UnitNode V) :
    0 ≤ ∑ i, r^i.val * g i x.val := by
  by_contra! neg
  let ε := -(∑ i, r^i.val * g i x.val) / 2
  have pos : 0 < ε := by unfold ε; linarith
  let F (p : ℝ × V) := (∑ i, p.1^i.val * g i p.2) - ε * p.1
  have cont : Continuous F :=
    (continuous_finsetSum _ fun i _ =>
      (continuous_fst.pow i.val).mul ((continuous_of_mem (hg i).mem).comp continuous_snd)).sub
        (continuous_const.mul continuous_fst)
  have hc := (isCompact_Icc (a := (0 : ℝ)) (b := 1)).prod (isCompact_sphere (0 : V) 1)
  have mem : (r, x.val) ∈ Set.Icc (0 : ℝ) 1 ×ˢ Metric.sphere (0 : V) 1 :=
    ⟨⟨hr.1.le, hr.2⟩, by simpa [Metric.mem_sphere] using x.property⟩
  obtain ⟨⟨s,y⟩, ⟨hs,hy⟩, h⟩ := hc.exists_isMinOn ⟨_,mem⟩ cont.continuousOn
  change s ∈ Set.Icc (0 : ℝ) 1 at hs
  have yn : ‖y‖ = 1 := by simpa [Metric.mem_sphere] using hy
  have lt : F (s,y) < -ε := by
    refine (h mem).trans_lt ?_
    change (∑ i, r^i.val * g i x.val) - ε*r < -ε
    have small : (∑ i, r^i.val * g i x.val) < -ε := by unfold ε; linarith
    exact (sub_lt_self _ (mul_pos pos hr.1)).trans small
  have lo : 0 < s := by
    refine lt_of_le_of_ne hs.1 fun z => ?_
    have ce := center dim hg boundary y
    rw [← z] at lt
    simp [F, Fin.sum_univ_succ] at lt
    linarith
  have hi : s < 1 := by
    refine lt_of_le_of_ne hs.2 fun z => ?_
    rw [z] at lt
    simp [F] at lt
    have b : 0 ≤ ∑ i, g i y := boundary ⟨y,yn⟩
    linarith
  have radial : IsLocalMin (fun t => (∑ i, t^i.val * g i y) - ε*t) s := by
    filter_upwards [Ioo_mem_nhds lo hi] with t ht
    exact h (a := (t,y)) ⟨⟨ht.1.le, ht.2.le⟩,hy⟩
  have angular (j : Fin 3) :
      IsLocalMin (fun t => ∑ i, s^i.val * g i (Rotation.turn dim j t y)) 0 := by
    apply Eventually.of_forall
    intro t
    simp only [Rotation.turn_zero]
    exact (sub_le_sub_iff_right (ε*s)).mp
      (h (a := (s,Rotation.turn dim j t y)) ⟨hs, by simp [yn]⟩)
  have le := (radial_test (fun i => g i y) radial).trans (angular_test dim hg y yn s angular)
  exact (mul_pos (mul_pos two_pos pos) lo).not_ge le

end
end Max.Hypotheses.Electrostatics.SpherePolynomial.RepresentedKernel

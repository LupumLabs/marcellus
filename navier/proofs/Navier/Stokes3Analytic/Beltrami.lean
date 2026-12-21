import Navier.Stokes3Analytic.Moment
import Navier.Stokes3Analytic.Energy

/-! Beltrami fields do not advect themselves.

`curl L z` has the coefficients `i kappa_l × z_l`. A field with `curl z = λ z` has
`(z · ∇) z = ∇(z · z/2) - z × curl z = ∇(z · z/2)`, with the bilinear `z · z` (`|z|²` for a real
field), a gradient, which the Leray projection kills.
At the coefficient level: with `kappa_l × z_l = μ z_l` at every mode (`μ = -i λ`), the two
summands `i (kappa_m · z_(l - m)) z_m` and `i (kappa_(l - m) · z_m) z_(l - m)` of the convolution
at `l` add up to `i (z_(l - m) · z_m) kappa_l` (`term_add_term`), by
`a × (q × b) + b × (p × a) = μ (a × b + b × a) = 0` and `a × (q × b) = q (a · b) - b (a · q)`
for the bilinear dot product. Reindexing `m ↦ l - m` turns the convolution into half the sum of
the pairs, a multiple of `kappa_l` (`convolve_eq_smul`), and the Leray projection of a multiple of
`kappa_l` vanishes (`leray_smul_kappaC`). Neither reality, solenoidality nor a single shell is
needed: finite support and the eigen-relation suffice (`B_eq_zero_of_curl`). -/

namespace Navier.Stokes3Analytic.Beltrami

open Bilinear

/-- The cross product `kappa_l × v` of the wave vector of `l` with a complex vector. -/
noncomputable def kcross (L : Lengths) (l : Mode) (v : EuclideanSpace ℂ (Fin 3)) :
    EuclideanSpace ℂ (Fin 3) :=
  WithLp.toLp 2 ![((kappa L l 1 : ℝ) : ℂ) * v 2 - ((kappa L l 2 : ℝ) : ℂ) * v 1,
    ((kappa L l 2 : ℝ) : ℂ) * v 0 - ((kappa L l 0 : ℝ) : ℂ) * v 2,
    ((kappa L l 0 : ℝ) : ℂ) * v 1 - ((kappa L l 1 : ℝ) : ℂ) * v 0]

/-- The coefficients `i kappa_l × z_l` of `curl z`. -/
noncomputable def curl (L : Lengths) (z : Coeff) : Coeff := fun l => Complex.I • kcross L l (z l)

/-- The bilinear dot product `a · b = ∑ a_i b_i`, without conjugation. -/
noncomputable def bdot (a b : EuclideanSpace ℂ (Fin 3)) : ℂ := ∑ i, a i * b i

/-- The pair identity: with `kappa_k × z_k = μ z_k` at every mode `k` (it is used at `k = l - m`
and `k = m`), the summands of the convolution at `m` and at `l - m` add up to
`i (z_(l - m) · z_m) kappa_l`. -/
theorem term_add_term {L : Lengths} {z : Coeff} {μ : ℂ}
    (eigen : ∀ k, kcross L k (z k) = μ • z k) (l m : Mode) :
    term L z z l m + term L z z l (l - m) =
      (Complex.I * bdot (z (l - m)) (z m)) • kappaC L l := by
  have split : kappa L l = kappa L (l - m) + kappa L m := by rw [← kappa_add, sub_add_cancel]
  have ha := eigen (l - m)
  have hb := eigen m
  have ha0 := congrArg (fun v : EuclideanSpace ℂ (Fin 3) => v 0) ha
  have ha1 := congrArg (fun v : EuclideanSpace ℂ (Fin 3) => v 1) ha
  have ha2 := congrArg (fun v : EuclideanSpace ℂ (Fin 3) => v 2) ha
  have hb0 := congrArg (fun v : EuclideanSpace ℂ (Fin 3) => v 0) hb
  have hb1 := congrArg (fun v : EuclideanSpace ℂ (Fin 3) => v 1) hb
  have hb2 := congrArg (fun v : EuclideanSpace ℂ (Fin 3) => v 2) hb
  simp only [kcross, PiLp.smul_apply, smul_eq_mul, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons] at ha0 ha1 ha2 hb0 hb1 hb2
  have k0 := congrArg (fun v : EuclideanSpace ℝ (Fin 3) => ((v 0 : ℝ) : ℂ)) split
  have k1 := congrArg (fun v : EuclideanSpace ℝ (Fin 3) => ((v 1 : ℝ) : ℂ)) split
  have k2 := congrArg (fun v : EuclideanSpace ℝ (Fin 3) => ((v 2 : ℝ) : ℂ)) split
  simp only [PiLp.add_apply, Complex.ofReal_add] at k0 k1 k2
  ext j
  fin_cases j
  · simp only [term, dot, bdot, kappaC, Fin.sum_univ_three, sub_sub_cancel, PiLp.add_apply,
      PiLp.smul_apply, smul_eq_mul, Fin.zero_eta, Fin.isValue]
    rw [k0]
    linear_combination Complex.I * (-(z (l - m) 1) * hb2 + z (l - m) 2 * hb1 - z m 1 * ha2 +
      z m 2 * ha1)
  · simp only [term, dot, bdot, kappaC, Fin.sum_univ_three, sub_sub_cancel, PiLp.add_apply,
      PiLp.smul_apply, smul_eq_mul, Fin.mk_one, Fin.isValue]
    rw [k1]
    linear_combination Complex.I * (-(z (l - m) 2) * hb0 + z (l - m) 0 * hb2 - z m 2 * ha0 +
      z m 0 * ha2)
  · simp only [term, dot, bdot, kappaC, Fin.sum_univ_three, sub_sub_cancel, PiLp.add_apply,
      PiLp.smul_apply, smul_eq_mul, Fin.reduceFinMk, Fin.isValue]
    rw [k2]
    linear_combination Complex.I * (-(z (l - m) 0) * hb1 + z (l - m) 1 * hb0 - z m 0 * ha1 +
      z m 1 * ha0)

/-- With finite support and `kappa_k × z_k = μ z_k` at every mode, the convolution at `l` is the
multiple `(1/2) ∑_m i (z_(l - m) · z_m)` of `kappa_l`. -/
theorem convolve_eq_smul {L : Lengths} {s : Finset Mode} {z : Coeff} {μ : ℂ}
    (finite : Energy.FiniteSupport s z) (eigen : ∀ k, kcross L k (z k) = μ • z k) (l : Mode) :
    convolve L z z l =
      ((1 / 2 : ℂ) * ∑' m, Complex.I * bdot (z (l - m)) (z m)) • kappaC L l := by
  have s1 : Summable fun m => term L z z l m :=
    summable_of_ne_finset_zero (s := s) fun m hm => by simp [term, finite m hm]
  have s2 : Summable fun m => term L z z l (l - m) := by
    have := (Equiv.subLeft l).summable_iff.mpr s1
    simpa only [Function.comp_def, Equiv.subLeft_apply] using this
  have sc : Summable fun m => Complex.I * bdot (z (l - m)) (z m) :=
    summable_of_ne_finset_zero (s := s) fun m hm => by simp [bdot, finite m hm]
  have flip : ∑' m, term L z z l (l - m) = ∑' m, term L z z l m := by
    have := (Equiv.subLeft l).tsum_eq fun m => term L z z l m
    simpa only [Equiv.subLeft_apply] using this
  have twice : convolve L z z l + convolve L z z l =
      (∑' m, Complex.I * bdot (z (l - m)) (z m)) • kappaC L l := by
    calc convolve L z z l + convolve L z z l =
          ∑' m, term L z z l m + ∑' m, term L z z l (l - m) := by rw [flip]; rfl
      _ = ∑' m, (term L z z l m + term L z z l (l - m)) := (Summable.tsum_add s1 s2).symm
      _ = ∑' m, (Complex.I * bdot (z (l - m)) (z m)) • kappaC L l :=
          tsum_congr fun m => term_add_term eigen l m
      _ = _ := sc.tsum_smul_const _
  rw [mul_smul, ← twice, ← two_smul ℂ (convolve L z z l), smul_smul]
  norm_num

/-- The Leray projection of a multiple of `kappa_l` vanishes. -/
theorem leray_smul_kappaC (L : Lengths) (l : Mode) (c : ℂ) : leray L l (c • kappaC L l) = 0 := by
  by_cases zero : l = 0
  · simp [leray, zero]
  · rw [leray_eq_starProjection L zero, Submodule.starProjection_apply_eq_zero_iff,
      Submodule.orthogonal_orthogonal]
    exact Submodule.smul_mem _ c (Submodule.mem_span_singleton_self _)

/-- A finitely supported field with `kappa_l × z_l = μ z_l` at every mode does not advect
itself: `B(z, z) = 0`. -/
theorem B_eq_zero_of_kcross {L : Lengths} {s : Finset Mode} {z : Coeff} {μ : ℂ}
    (finite : Energy.FiniteSupport s z) (eigen : ∀ k, kcross L k (z k) = μ • z k) :
    B L z z = 0 := by
  funext l
  rw [B, convolve_eq_smul finite eigen l, leray_smul_kappaC]
  rfl

/-- The Beltrami lemma: a finitely supported field with `curl z = λ z`, that is
`i kappa_l × z_l = λ z_l` at every mode, has `B(z, z) = 0`. -/
theorem B_eq_zero_of_curl {L : Lengths} {s : Finset Mode} {z : Coeff} {lam : ℂ}
    (finite : Energy.FiniteSupport s z) (beltrami : curl L z = lam • z) : B L z z = 0 := by
  refine B_eq_zero_of_kcross (μ := -(Complex.I * lam)) finite fun k => ?_
  have h := congrFun beltrami k
  simp only [curl, Pi.smul_apply] at h
  calc kcross L k (z k) = (-Complex.I) • (Complex.I • kcross L k (z k)) := by
        rw [smul_smul, neg_mul, Complex.I_mul_I, neg_neg, one_smul]
    _ = (-(Complex.I * lam)) • z k := by rw [h, smul_smul, neg_mul]

end Navier.Stokes3Analytic.Beltrami

/-! ### Axiom guards -/

/-- info: 'Navier.Stokes3Analytic.Beltrami.kcross' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Stokes3Analytic.Beltrami.kcross

/-- info: 'Navier.Stokes3Analytic.Beltrami.curl' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Stokes3Analytic.Beltrami.curl

/-- info: 'Navier.Stokes3Analytic.Beltrami.bdot' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Stokes3Analytic.Beltrami.bdot

/-- info: 'Navier.Stokes3Analytic.Beltrami.term_add_term' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Stokes3Analytic.Beltrami.term_add_term

/-- info: 'Navier.Stokes3Analytic.Beltrami.convolve_eq_smul' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Stokes3Analytic.Beltrami.convolve_eq_smul

/-- info: 'Navier.Stokes3Analytic.Beltrami.leray_smul_kappaC' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Stokes3Analytic.Beltrami.leray_smul_kappaC

/-- info: 'Navier.Stokes3Analytic.Beltrami.B_eq_zero_of_kcross' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Stokes3Analytic.Beltrami.B_eq_zero_of_kcross

/-- info: 'Navier.Stokes3Analytic.Beltrami.B_eq_zero_of_curl' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Stokes3Analytic.Beltrami.B_eq_zero_of_curl

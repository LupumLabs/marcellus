import Navier.Stokes3Analytic.TransientGain.PhysicalRepeated
import Navier.Stokes3Analytic.Momentum

/-! The ordinary projected action on the full repeated-torus Fourier `H²` domain. -/

set_option autoImplicit false

namespace Navier.Stokes3Analytic.TransientGain

open Set

noncomputable section

/-- Indices of repeated-cell base coefficients, which have zero Bloch shift. -/
def repeatedBaseMode : Mode ↪ Mode where
  toFun l := ![64 * l 0, l 1, l 2]
  inj' := by
    intro l m h
    funext j
    have hj := congrFun h j
    fin_cases j <;> simp at hj ⊢ <;> omega

theorem repeatedBase_frequency (l : Mode) (j : Fin 3) :
    kappa repeatedEquilibriumLengths (repeatedBaseMode l) j = kappa equilibriumLengths l j := by
  fin_cases j <;> simp [repeatedBaseMode, kappa_apply, repeatedEquilibriumLengths,
    equilibriumLengths, Lattice.fixtureLengths]; ring

private theorem repeatedBaseMode_neg (l : Mode) : repeatedBaseMode (-l) = -repeatedBaseMode l := by
  funext j
  fin_cases j <;> simp [repeatedBaseMode, Pi.neg_apply]

/-- Repeated Fourier coefficients of the exact equilibrium. -/
def repeatedEquilibrium (z : SelectedEquilibrium) : Coeff := Function.extend repeatedBaseMode z.coefficients 0

theorem repeatedEquilibrium_apply (z : SelectedEquilibrium) (l : Mode) :
    repeatedEquilibrium z (repeatedBaseMode l) = z.coefficients l :=
  repeatedBaseMode.injective.extend_apply _ _ _

theorem repeatedEquilibrium_off (z : SelectedEquilibrium) {l : Mode}
    (h : l ∉ range repeatedBaseMode) : repeatedEquilibrium z l = 0 :=
  Function.extend_apply' _ _ _ h

theorem repeatedEquilibrium_isReal (z : SelectedEquilibrium) : IsReal (repeatedEquilibrium z) := by
  intro l j
  by_cases h : l ∈ range repeatedBaseMode
  · obtain ⟨m, rfl⟩ := h
    rw [← repeatedBaseMode_neg, repeatedEquilibrium_apply, repeatedEquilibrium_apply]
    exact z.real m j
  · have hn : -l ∉ range repeatedBaseMode := by
      rintro ⟨m, hm⟩
      exact h ⟨-m, by rw [repeatedBaseMode_neg, hm, neg_neg]⟩
    rw [repeatedEquilibrium_off z h, repeatedEquilibrium_off z hn, PiLp.zero_apply, map_zero]

private def lap : FourierL2 →ₗ[ℂ] Coeff where
  toFun v := Momentum.lapCoeff repeatedEquilibriumLengths v
  map_add' u v := funext fun l => by
    simp only [Momentum.lapCoeff, lp.coeFn_add, Pi.add_apply, smul_add]
  map_smul' c v := funext fun l => by
    simp only [Momentum.lapCoeff, lp.coeFn_smul, Pi.smul_apply, smul_smul, RingHom.id_apply]
    rw [mul_comm]

/-- All repeated-torus Fourier `L²` states with two spatial derivatives in `L²`. -/
def repeatedStrongDomain : Submodule ℂ FourierL2 :=
  (lpSubmodule ℂ (fun _ : Mode => VelocityRow) 2).comap lap

theorem mem_repeatedStrongDomain (v : FourierL2) : v ∈ repeatedStrongDomain ↔
    Memℓp (Momentum.lapCoeff repeatedEquilibriumLengths v) 2 := Iff.rfl

private theorem repeated_gradient_squares (v : repeatedStrongDomain) :
    Summable fun l => (‖kappa repeatedEquilibriumLengths l‖ * ‖v.val l‖) ^ 2 := by
  have hd := summable_sq_of_memℓp_two ((mem_repeatedStrongDomain v.val).mp v.property)
  have hs := hd.add (summable_sq_of_memℓp_two v.val.property)
  refine hs.of_nonneg_of_le (fun _ => sq_nonneg _) fun l => ?_
  rw [Momentum.norm_lapCoeff, mul_pow, mul_pow]
  let k := ‖kappa repeatedEquilibriumLengths l‖ ^ 2
  let x := ‖v.val l‖ ^ 2
  change k * x ≤ k ^ 2 * x + x
  calc
    k * x ≤ (k ^ 2 + 1) * x :=
      mul_le_mul_of_nonneg_right (by nlinarith [sq_nonneg (k - 1)]) (sq_nonneg _)
    _ = _ := by rw [add_mul, one_mul]

private abbrev IntegerLattice := Submodule.span ℤ (range (Pi.basisFun ℝ (Fin 3)))

private def repeatedIntegerPoint (l : Mode) : IntegerLattice :=
  ⟨fun j => (l j : ℝ),
    ((Pi.basisFun ℝ (Fin 3)).mem_span_iff_repr_mem ℤ _).mpr fun j => ⟨l j, by simp⟩⟩

private theorem repeatedIntegerPoint_injective : Function.Injective repeatedIntegerPoint := by
  intro l m h
  funext j
  have hj : (l j : ℝ) = (m j : ℝ) := congrArg (fun p : IntegerLattice => p.val j) h
  exact_mod_cast hj

private theorem repeatedIntegerPoint_zero : repeatedIntegerPoint 0 = 0 :=
  Subtype.ext (funext fun j => by simp [repeatedIntegerPoint])

private theorem norm_integerPoint_le (l : Mode) :
    ‖repeatedIntegerPoint l‖ ≤ (64 / Real.pi) * ‖kappa repeatedEquilibriumLengths l‖ := by
  change ‖(repeatedIntegerPoint l).val‖ ≤ _
  rw [pi_norm_le_iff_of_nonneg (by positivity)]
  intro j
  have h := Physical.norm_kappa_apply_le repeatedEquilibriumLengths l j
  have hscale : ‖(l j : ℝ)‖ =
      (repeatedEquilibriumLengths.L j / (2 * Real.pi)) * |kappa repeatedEquilibriumLengths l j| := by
    have hL := repeatedEquilibriumLengths.positive j
    rw [kappa_apply, abs_div, abs_of_pos hL, abs_mul, abs_of_pos (by positivity : 0 < 2 * Real.pi),
      Real.norm_eq_abs]
    field_simp [Real.pi_ne_zero, hL.ne']
  have hlength : repeatedEquilibriumLengths.L j ≤ 128 := by
    fin_cases j <;> norm_num [repeatedEquilibriumLengths]
  have hbound : repeatedEquilibriumLengths.L j / (2 * Real.pi) ≤ 64 / Real.pi := calc
    _ ≤ 128 / (2 * Real.pi) := div_le_div_of_nonneg_right hlength (by positivity)
    _ = _ := by ring
  change ‖(l j : ℝ)‖ ≤ _
  rw [hscale]
  exact (mul_le_mul_of_nonneg_left h (div_nonneg (repeatedEquilibriumLengths.positive j).le (by positivity))).trans
    (mul_le_mul_of_nonneg_right hbound (norm_nonneg _))

private theorem repeated_kappa_norm_pos {l : Mode} (hl : l ≠ 0) :
    0 < ‖kappa repeatedEquilibriumLengths l‖ := by
  have hℤ : repeatedIntegerPoint l ≠ 0 := fun h =>
    hl (repeatedIntegerPoint_injective (h.trans repeatedIntegerPoint_zero.symm))
  by_contra! h
  have hz := le_antisymm h (norm_nonneg _)
  have hb := norm_integerPoint_le l
  rw [hz, mul_zero] at hb
  exact (norm_pos_iff.mpr hℤ).not_ge hb

private theorem summable_repeated_inverse_fourth :
    Summable fun l : Mode => (‖kappa repeatedEquilibriumLengths l‖⁻¹) ^ 4 := by
  have hr : Module.finrank ℤ IntegerLattice < 4 := by
    rw [ZLattice.rank ℝ, Module.finrank_fintype_fun_eq_card]
    decide
  have hs := (ZLattice.summable_norm_pow_inv IntegerLattice 4 hr).comp_injective
    repeatedIntegerPoint_injective
  refine (hs.mul_left ((64 / Real.pi) ^ 4)).of_nonneg_of_le (fun _ => by positivity) fun l => ?_
  change ‖kappa repeatedEquilibriumLengths l‖⁻¹ ^ 4 ≤
    (64 / Real.pi) ^ 4 * ‖repeatedIntegerPoint l‖⁻¹ ^ 4
  by_cases hl : l = 0
  · subst l
    simp [kappa_zero, repeatedIntegerPoint_zero]
  have hℤ : repeatedIntegerPoint l ≠ 0 := fun h =>
    hl (repeatedIntegerPoint_injective (h.trans repeatedIntegerPoint_zero.symm))
  have hp := norm_pos_iff.mpr hℤ
  have hk := repeated_kappa_norm_pos hl
  have hbound : ‖kappa repeatedEquilibriumLengths l‖⁻¹ ≤ (64 / Real.pi) * ‖repeatedIntegerPoint l‖⁻¹ :=
    (inv_le_iff_one_le_mul₀ hk).mpr <| by
      calc
        1 = ‖repeatedIntegerPoint l‖ / ‖repeatedIntegerPoint l‖ := (div_self hp.ne').symm
        _ ≤ (64 / Real.pi) * ‖kappa repeatedEquilibriumLengths l‖ / ‖repeatedIntegerPoint l‖ :=
          div_le_div_of_nonneg_right (norm_integerPoint_le l) hp.le
        _ = _ := by ring
  rw [← mul_pow]
  exact pow_le_pow_left₀ (by positivity) hbound _

private theorem repeatedStrongDomain_summable (v : repeatedStrongDomain) :
    Summable fun l => ‖v.val l‖ := by
  let a : ScalarL2 := ⟨fun l => ‖Momentum.lapCoeff repeatedEquilibriumLengths v.val l‖,
    memℓp_gen (by simpa only [ENNReal.toReal_ofNat, Real.rpow_two,
      Real.norm_eq_abs, sq_abs] using
        summable_sq_of_memℓp_two ((mem_repeatedStrongDomain v.val).mp v.property))⟩
  let b : ScalarL2 := ⟨fun l => (‖kappa repeatedEquilibriumLengths l‖⁻¹) ^ 2,
    memℓp_gen (by simpa only [ENNReal.toReal_ofNat, Real.rpow_two,
      Real.norm_eq_abs, sq_abs, ← pow_mul] using summable_repeated_inverse_fourth)⟩
  have hp : (2 : ℝ).HolderConjugate 2 := Real.HolderConjugate.two_two
  have hs := lp.summable_mul (p := 2) (q := 2) (by simpa using hp) a b
  apply (summable_congr_cofinite (f := fun l => ‖a l‖ * ‖b l‖) (g := fun l => ‖v.val l‖) ?_).mp hs
  filter_upwards [Filter.eventually_cofinite_ne (0 : Mode)] with l hl
  have hk := (repeated_kappa_norm_pos hl).ne'
  change ‖‖Momentum.lapCoeff repeatedEquilibriumLengths v.val l‖‖ *
    ‖(‖kappa repeatedEquilibriumLengths l‖⁻¹) ^ 2‖ = _
  rw [Real.norm_of_nonneg (norm_nonneg _), Real.norm_of_nonneg (sq_nonneg _), Momentum.norm_lapCoeff]
  field_simp [hk]

private theorem repeatedEquilibrium_summable (z : SelectedEquilibrium)
    (f : ℝ → VelocityRow → ℝ) (hzero : ∀ s, f s 0 = 0)
    (hs : Summable fun l => f ‖kappa equilibriumLengths l‖ (z.coefficients l)) :
    Summable fun l => f ‖kappa repeatedEquilibriumLengths l‖ (repeatedEquilibrium z l) := by
  let g (l : Mode) := f ‖kappa repeatedEquilibriumLengths l‖ (repeatedEquilibrium z l)
  refine (repeatedBaseMode.injective.summable_iff (f := g) (fun l h => by
    simp only [g, repeatedEquilibrium_off z h, hzero])).mp ?_
  have hκ (l : Mode) : kappa repeatedEquilibriumLengths (repeatedBaseMode l) = kappa equilibriumLengths l := by
    ext j
    exact repeatedBase_frequency l j
  change Summable (fun l => f ‖kappa repeatedEquilibriumLengths (repeatedBaseMode l)‖
    (repeatedEquilibrium z (repeatedBaseMode l)))
  simpa only [hκ, repeatedEquilibrium_apply] using hs

private def repeatedEquilibriumStrong (z : SelectedEquilibrium) : repeatedStrongDomain := by
  have h₁ : Summable fun l => ‖z.coefficients l‖ := by simpa [InX, weight] using z.inX
  let A := ∑' l, ‖z.coefficients l‖
  have hs : Summable (fun l => ‖z.coefficients l‖ ^ 2) :=
    (h₁.mul_left A).of_nonneg_of_le (fun l => sq_nonneg ‖z.coefficients l‖) fun l => by
    rw [sq]
    exact mul_le_mul_of_nonneg_right (h₁.le_tsum l (fun _ _ => norm_nonneg _)) (norm_nonneg _)
  let p : FourierL2 := ⟨repeatedEquilibrium z, memℓp_two_of_summable_sq
    (repeatedEquilibrium_summable z (fun _ v => ‖v‖ ^ 2) (fun _ => by simp) hs)⟩
  refine ⟨p, (mem_repeatedStrongDomain p).mpr (memℓp_two_of_summable_sq ?_)⟩
  change Summable (fun l => ‖Momentum.lapCoeff repeatedEquilibriumLengths (repeatedEquilibrium z) l‖ ^ 2)
  simpa only [Momentum.norm_lapCoeff, mul_pow, ← pow_mul] using
    repeatedEquilibrium_summable z (fun k v => k ^ 4 * ‖v‖ ^ 2) (fun _ => by simp) z.h2

private theorem repeated_convolution (a b : repeatedStrongDomain) :
    (∀ l, Summable fun m => ‖Bilinear.term repeatedEquilibriumLengths a.val b.val l m‖) ∧
    Memℓp (Bilinear.B repeatedEquilibriumLengths a.val b.val) 2 := by
  let g (p l : Mode) := Bilinear.term repeatedEquilibriumLengths a.val b.val l (l - p)
  have hg := fourier_convolution_memℓp (g := g)
    (repeatedStrongDomain_summable a) (fun _ => norm_nonneg _)
    (fun _ => mul_nonneg (norm_nonneg _) (norm_nonneg _)) (repeated_gradient_squares b)
    (fun p l => by
      refine (Bilinear.norm_term_le repeatedEquilibriumLengths a.val b.val l (l - p)).trans_eq ?_
      rw [sub_sub_cancel, mul_right_comm, mul_comm])
  refine ⟨fun l => (Equiv.subLeft l).summable_iff.mp (hg.1 l), memℓp_two_of_summable_sq ?_⟩
  refine (summable_sq_of_memℓp_two hg.2).of_nonneg_of_le (fun _ => sq_nonneg _) fun l => ?_
  rw [show (∑' p, g p l) = Bilinear.convolve repeatedEquilibriumLengths a.val b.val l from
    (Equiv.subLeft l).tsum_eq fun m => Bilinear.term repeatedEquilibriumLengths a.val b.val l m]
  exact pow_le_pow_left₀ (norm_nonneg _) (Bilinear.norm_leray_le _ _ _) _

/-- The ordinary repeated-cell expression `νΔv − B(z,v) − B(v,z)`. -/
def repeatedLinearizedAction (z : SelectedEquilibrium) (v : Coeff) : Coeff :=
  (1 / 20 : ℂ) • Momentum.lapCoeff repeatedEquilibriumLengths v -
    (Bilinear.B repeatedEquilibriumLengths (repeatedEquilibrium z) v +
      Bilinear.B repeatedEquilibriumLengths v (repeatedEquilibrium z))

private theorem repeatedLinearizedAction_memℓp (z : SelectedEquilibrium) (v : repeatedStrongDomain) :
    Memℓp (repeatedLinearizedAction z v.val) 2 :=
  (((mem_repeatedStrongDomain v.val).mp v.property).const_smul _).sub
    ((repeated_convolution (repeatedEquilibriumStrong z) v).2.add
      (repeated_convolution v (repeatedEquilibriumStrong z)).2)

private def lerayMap (l : Mode) : VelocityRow →ₗ[ℂ] VelocityRow :=
  if l = 0 then 0 else (ℂ ∙ Bilinear.kappaC repeatedEquilibriumLengths l)ᗮ.starProjection.toLinearMap

private theorem lerayMap_apply (l : Mode) (v : VelocityRow) :
    lerayMap l v = Bilinear.leray repeatedEquilibriumLengths l v := by
  by_cases h : l = 0
  · simp [lerayMap, Bilinear.leray, h]
  · simp [lerayMap, h, Bilinear.leray_eq_starProjection _ h]

private theorem convection_add_right (a u v : repeatedStrongDomain) (l : Mode) :
    Bilinear.B repeatedEquilibriumLengths a.val (u + v : repeatedStrongDomain).val l =
      Bilinear.B repeatedEquilibriumLengths a.val u.val l + Bilinear.B repeatedEquilibriumLengths a.val v.val l := by
  have ht (m : Mode) : Bilinear.term repeatedEquilibriumLengths a.val (u + v : repeatedStrongDomain).val l m =
      Bilinear.term repeatedEquilibriumLengths a.val u.val l m + Bilinear.term repeatedEquilibriumLengths a.val v.val l m := by
    simp only [Bilinear.term, Submodule.coe_add, lp.coeFn_add, Pi.add_apply, smul_add]
  simp only [Bilinear.B, ← lerayMap_apply, Bilinear.convolve, ht]
  rw [((repeated_convolution a u).1 l).of_norm.tsum_add ((repeated_convolution a v).1 l).of_norm, map_add]

private theorem convection_add_left (u v a : repeatedStrongDomain) (l : Mode) :
    Bilinear.B repeatedEquilibriumLengths (u + v : repeatedStrongDomain).val a.val l =
      Bilinear.B repeatedEquilibriumLengths u.val a.val l + Bilinear.B repeatedEquilibriumLengths v.val a.val l := by
  have ht (m : Mode) : Bilinear.term repeatedEquilibriumLengths (u + v : repeatedStrongDomain).val a.val l m =
      Bilinear.term repeatedEquilibriumLengths u.val a.val l m + Bilinear.term repeatedEquilibriumLengths v.val a.val l m := by
    simp only [Bilinear.term, Submodule.coe_add, lp.coeFn_add, Pi.add_apply,
      Bilinear.dot_eq_inner, inner_add_right, add_smul, smul_add]
  simp only [Bilinear.B, ← lerayMap_apply, Bilinear.convolve, ht]
  rw [((repeated_convolution u a).1 l).of_norm.tsum_add ((repeated_convolution v a).1 l).of_norm, map_add]

private theorem convection_smul_right (c : ℂ) (a v : repeatedStrongDomain) (l : Mode) :
    Bilinear.B repeatedEquilibriumLengths a.val (c • v : repeatedStrongDomain).val l =
      c • Bilinear.B repeatedEquilibriumLengths a.val v.val l := by
  have ht (m : Mode) : Bilinear.term repeatedEquilibriumLengths a.val (c • v : repeatedStrongDomain).val l m =
      c • Bilinear.term repeatedEquilibriumLengths a.val v.val l m := by
    simp only [Bilinear.term, Submodule.coe_smul, lp.coeFn_smul, Pi.smul_apply, smul_smul]
    congr 1
    ring
  simp only [Bilinear.B, ← lerayMap_apply, Bilinear.convolve, ht]
  rw [((repeated_convolution a v).1 l).of_norm.tsum_const_smul c, map_smul]

private theorem convection_smul_left (c : ℂ) (v a : repeatedStrongDomain) (l : Mode) :
    Bilinear.B repeatedEquilibriumLengths (c • v : repeatedStrongDomain).val a.val l =
      c • Bilinear.B repeatedEquilibriumLengths v.val a.val l := by
  have ht (m : Mode) : Bilinear.term repeatedEquilibriumLengths (c • v : repeatedStrongDomain).val a.val l m =
      c • Bilinear.term repeatedEquilibriumLengths v.val a.val l m := by
    simp only [Bilinear.term, Submodule.coe_smul, lp.coeFn_smul, Pi.smul_apply, Bilinear.dot_eq_inner,
      inner_smul_right, smul_smul]
    congr 1
    ring
  simp only [Bilinear.B, ← lerayMap_apply, Bilinear.convolve, ht]
  rw [((repeated_convolution v a).1 l).of_norm.tsum_const_smul c, map_smul]

/-- The ordinary linearized action with its `H²` domain and `L²` codomain. -/
def repeatedLinearizedGenerator (z : SelectedEquilibrium) : repeatedStrongDomain →ₗ[ℂ] FourierL2 where
  toFun v := ⟨repeatedLinearizedAction z v.val, repeatedLinearizedAction_memℓp z v⟩
  map_add' u v := lp.ext (funext fun l => by
    let a := repeatedEquilibriumStrong z
    change repeatedLinearizedAction z (u + v : repeatedStrongDomain).val l =
      repeatedLinearizedAction z u.val l + repeatedLinearizedAction z v.val l
    simp only [repeatedLinearizedAction, Pi.sub_apply, Pi.add_apply, Pi.smul_apply]
    rw [show repeatedEquilibrium z = ⇑a.val from rfl,
      convection_add_right a u v l, convection_add_left u v a l]
    simp only [Momentum.lapCoeff, Submodule.coe_add, lp.coeFn_add, Pi.add_apply, smul_add]
    abel)
  map_smul' c v := lp.ext (funext fun l => by
    let a := repeatedEquilibriumStrong z
    change repeatedLinearizedAction z (c • v : repeatedStrongDomain).val l =
      c • repeatedLinearizedAction z v.val l
    simp only [repeatedLinearizedAction, Pi.sub_apply, Pi.add_apply, Pi.smul_apply]
    rw [show repeatedEquilibrium z = ⇑a.val from rfl,
      convection_smul_right c a v l, convection_smul_left c v a l]
    simp only [Momentum.lapCoeff, Submodule.coe_smul, lp.coeFn_smul, Pi.smul_apply,
      smul_sub, smul_add, smul_smul]
    congr 2
    ring)

theorem repeatedLinearizedGenerator_apply (z : SelectedEquilibrium) (v : repeatedStrongDomain) :
    ⇑(repeatedLinearizedGenerator z v) = repeatedLinearizedAction z v.val := rfl

private def reflected (v : Coeff) (l : Mode) : VelocityRow := Energy.conjVec (v (-l))

private theorem reflected_apply (v : Coeff) (l : Mode) (j : Fin 3) :
    reflected v l j = starRingEnd ℂ (v (-l) j) := rfl

private theorem reflected_repeatedEquilibrium (z : SelectedEquilibrium) :
    reflected (repeatedEquilibrium z) = repeatedEquilibrium z := by
  funext l
  ext j
  rw [reflected_apply, repeatedEquilibrium_isReal z, Complex.conj_conj]

private theorem lapCoeff_reflected (v : Coeff) :
    Momentum.lapCoeff repeatedEquilibriumLengths (reflected v) =
      reflected (Momentum.lapCoeff repeatedEquilibriumLengths v) := by
  funext l
  ext j
  simp only [Momentum.lapCoeff, reflected_apply, PiLp.smul_apply, smul_eq_mul, map_mul,
    Complex.conj_ofReal, kappa_neg, norm_neg]

/-- The conjugate-reflection preserves the full repeated `H²` domain. -/
def repeatedStrongConjugation (v : repeatedStrongDomain) : repeatedStrongDomain := by
  refine ⟨repeatedConjugation v.val, (mem_repeatedStrongDomain _).mpr (memℓp_two_of_summable_sq ?_)⟩
  change Summable (fun l => ‖Momentum.lapCoeff repeatedEquilibriumLengths (reflected v.val) l‖ ^ 2)
  rw [lapCoeff_reflected]
  simp only [reflected, Energy.norm_conjVec]
  exact (Equiv.neg Mode).summable_iff.mpr <|
    summable_sq_of_memℓp_two ((mem_repeatedStrongDomain v.val).mp v.property)

private theorem term_reflected (a b : Coeff) (l m : Mode) (j : Fin 3) :
    Bilinear.term repeatedEquilibriumLengths (reflected a) (reflected b) (-l) (-m) j =
      starRingEnd ℂ (Bilinear.term repeatedEquilibriumLengths a b l m j) := by
  have hidx : -(-l - -m) = l - m := by abel
  have h (i : Fin 3) : reflected a (-l - -m) i = starRingEnd ℂ (a (l - m) i) := by
    rw [reflected_apply, hidx]
  simp only [Bilinear.term, PiLp.smul_apply, smul_eq_mul, Bilinear.dot_neg_conj h,
    reflected_apply, neg_neg, map_mul, Complex.conj_I, neg_mul, mul_neg]

private theorem convection_reflected (a b : repeatedStrongDomain) :
    Bilinear.B repeatedEquilibriumLengths (reflected a.val) (reflected b.val) =
      reflected (Bilinear.B repeatedEquilibriumLengths a.val b.val) := by
  suffices h : ∀ (l : Mode) (j : Fin 3),
      Bilinear.B repeatedEquilibriumLengths (reflected a.val) (reflected b.val) (-l) j =
        starRingEnd ℂ (Bilinear.B repeatedEquilibriumLengths a.val b.val l j) by
    funext l
    ext j
    simpa only [reflected_apply, neg_neg] using h (-l) j
  intro l j
  apply Bilinear.leray_neg_conj _ _ j
  intro i
  have hs : Summable fun m =>
      Bilinear.term repeatedEquilibriumLengths (reflected a.val) (reflected b.val) (-l) m :=
    ((repeated_convolution (repeatedStrongConjugation a) (repeatedStrongConjugation b)).1 (-l)).of_norm
  rw [Bilinear.convolve, Bilinear.convolve,
    Bilinear.tsum_coordinate hs,
    Bilinear.tsum_coordinate ((repeated_convolution a b).1 _).of_norm, Complex.conj_tsum,
    ← (Equiv.neg Mode).tsum_eq (fun m =>
      Bilinear.term repeatedEquilibriumLengths (reflected a.val) (reflected b.val) (-l) m i)]
  exact tsum_congr fun m => term_reflected a.val b.val l m i

/-- Reflection of the reciprocal labels followed by conjugation intertwines the ordinary
projected repeated-torus generator on its entire strong domain. -/
theorem repeatedLinearizedGenerator_conj (z : SelectedEquilibrium) (v : repeatedStrongDomain) :
    repeatedLinearizedGenerator z (repeatedStrongConjugation v) =
      repeatedConjugation (repeatedLinearizedGenerator z v) := by
  refine lp.ext (funext fun l => ?_)
  change repeatedLinearizedAction z (reflected v.val) l =
    reflected (repeatedLinearizedAction z v.val) l
  let a := repeatedEquilibriumStrong z
  have h₁ : Bilinear.B repeatedEquilibriumLengths (repeatedEquilibrium z) (reflected v.val) =
      reflected (Bilinear.B repeatedEquilibriumLengths (repeatedEquilibrium z) v.val) := by
    simpa only [a, repeatedEquilibriumStrong, reflected_repeatedEquilibrium] using convection_reflected a v
  have h₂ : Bilinear.B repeatedEquilibriumLengths (reflected v.val) (repeatedEquilibrium z) =
      reflected (Bilinear.B repeatedEquilibriumLengths v.val (repeatedEquilibrium z)) := by
    simpa only [a, repeatedEquilibriumStrong, reflected_repeatedEquilibrium] using convection_reflected v a
  ext j
  simp only [repeatedLinearizedAction, Pi.sub_apply, Pi.add_apply, Pi.smul_apply, h₁, h₂,
    lapCoeff_reflected, reflected_apply, PiLp.sub_apply, PiLp.add_apply, PiLp.smul_apply,
    smul_eq_mul, map_sub, map_add, map_mul, map_div₀, map_one, map_ofNat]

end

end Navier.Stokes3Analytic.TransientGain

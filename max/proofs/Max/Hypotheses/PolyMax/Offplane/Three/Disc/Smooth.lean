import Max.Hypotheses.PolyMax.Offplane.Three.Disc.Onto
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.Complex.Log
import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-! # The map of a triangle to the disc is smooth, and so is its inverse

Three sites p of the complex plane and Ξ = `Disc.map p`. "Cⁿ" below means n times continuously
differentiable, for every order n.

* At a parameter x whose point is none of the sites, Ξ is Cⁿ (`Disc.contDiffAt`) with
  derivative `linear p x` (`Disc.fderiv_eq`).

From now on the sites are not on one line (`area p ≠ 0`). At a parameter x with positive
weights `linear p x` is injective (`Disc.linear_injective`), hence onto ℂ
(`Disc.linear_surjective`). Ξ is a bijection of the open triangle onto the open unit disc
(`Disc.bijOn`); write Ξ⁻¹ for its inverse `Function.invFunOn (map p) inside`, which takes the
disc into the open triangle (`Disc.inverse_mem`, `Disc.map_inverse`).

* Ξ⁻¹ is Cⁿ at each point w of the open unit disc (`Disc.inverse_contDiffAt`) and has at w a
  derivative L with `linear p (Ξ⁻¹ w) (L v) = v` for every v (`Disc.inverse_hasFDerivAt`).
  By the inverse function theorem at Ξ⁻¹ w, Ξ restricts to an open partial homeomorphism whose
  inverse is Cⁿ at w; it agrees with Ξ⁻¹ near w since Ξ is injective on the open triangle.
* The level curve `Disc.curve p ρ ψ` is Ξ⁻¹ (ρ e^{iψ}). It has period 2π in ψ
  (`Disc.curve_periodic`). For 0 ≤ ρ < 1 it has positive weights and Ξ = ρ e^{iψ} on it
  (`Disc.curve_mem`, `Disc.map_curve`), it is Cⁿ in ψ (`Disc.curve_contDiff`), it has a
  derivative at each ψ which `linear p` takes to i ρ e^{iψ} (`Disc.curve_hasDerivAt`,
  `Disc.curve_deriv`), and its range is the set of parameters with positive weights at which
  ‖Ξ‖ = ρ (`Disc.curve_range`). For 0 < ρ < 1 its velocity never vanishes
  (`Disc.curve_deriv_ne`) and it is injective on [0, 2π) (`Disc.curve_injOn`).
* For three sites of space not on one line, the frontier of the region of the triangle is the
  range of the level curve of radius 1/3 of the map of their copy
  (`Disc.region_frontier_curve`).
* At a parameter x with positive weights, ‖Ξ‖² is Cⁿ (`Disc.normSq_contDiffAt`) and has the
  strict derivative h ↦ 2 Re (conj (Ξ x) · `linear p x` h) (`Disc.normSqLinear`,
  `Disc.normSq_hasStrictFDerivAt`). If moreover Ξ x ≠ 0 this derivative is not zero
  (`Disc.normSq_fderiv_ne`): `linear p x` takes some h to Ξ x, where it is 2 ‖Ξ x‖².
-/

namespace Max.Hypotheses.PolyMax.Offplane.Disc

open Set Metric Triangle Topology ComplexConjugate Function
open scoped Real

set_option autoImplicit false
noncomputable section

variable {p : Fin 3 → ℂ} {x : ℝ × ℝ} {n : WithTop ℕ∞}

/-- Each weight, as a complex number, is smooth in the parameters. -/
private theorem smooth_weight (i : Fin 3) : ContDiff ℝ n fun y : ℝ × ℝ => (weights y i : ℂ) := by
  have c : ContDiff ℝ n fun y : ℝ × ℝ => weights y i := by
    fin_cases i
    · exact (contDiff_const.sub contDiff_fst).sub contDiff_snd
    · exact contDiff_fst
    · exact contDiff_snd
  exact Complex.ofRealCLM.contDiff.comp c

/-- The point is smooth in the parameters. -/
private theorem smooth_point : ContDiff ℝ n (point p) :=
  ContDiff.sum fun i _ => (smooth_weight i).mul contDiff_const

/-- If the point is none of the sites, `map p` is n times continuously differentiable at x, for
every order n. -/
theorem contDiffAt (hP : ∀ i, point p x ≠ p i) : ContDiffAt ℝ n (map p) x := by
  have d (i : Fin 3) : ContDiff ℝ n fun y => point p y - p i := smooth_point.sub contDiff_const
  have c (i : Fin 3) : ContDiff ℝ n fun y => conj (point p y - p i) :=
    Complex.conjCLE.contDiff.comp (d i)
  have e : map p = fun y => ∑ i, (weights y i : ℂ) *
      ((point p y - p i) * (conj (point p y - p i))⁻¹) := by
    funext y
    simp only [map,div_eq_mul_inv]
  rw [e]
  exact ContDiffAt.sum fun i _ => (smooth_weight i).contDiffAt.mul ((d i).contDiffAt.mul
    ((c i).contDiffAt.inv ((map_ne_zero _).mpr (sub_ne_zero.mpr (hP i)))))

/-- If the point is none of the sites, the derivative of `map p` at x is `linear p x`. -/
theorem fderiv_eq (hP : ∀ i, point p x ≠ p i) : fderiv ℝ (map p) x = linear p x :=
  (Disc.deriv hP).hasFDerivAt.fderiv

/-- For sites not on one line and parameters with positive weights, `linear p x` is onto ℂ. -/
theorem linear_surjective (line : area p ≠ 0) (hx : x ∈ inside) :
    Surjective (linear p x) :=
  (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
    (f := (linear p x : ℝ × ℝ →ₗ[ℝ] ℂ)) (by simp [Complex.finrank_real_complex])).mp
      (linear_injective line hx)

/-- `linear p x` as a continuous linear equivalence. -/
private def equiv (line : area p ≠ 0) (hx : x ∈ inside) : (ℝ × ℝ) ≃L[ℝ] ℂ :=
  (LinearEquiv.ofBijective (linear p x : ℝ × ℝ →ₗ[ℝ] ℂ)
    ⟨linear_injective line hx,linear_surjective line hx⟩).toContinuousLinearEquiv

/-- The equivalence is `linear p x`. -/
private theorem equiv_coe (line : area p ≠ 0) (hx : x ∈ inside) :
    (equiv line hx : ℝ × ℝ →L[ℝ] ℂ) = linear p x :=
  ContinuousLinearMap.ext fun _ => rfl

/-- For sites not on one line, the inverse takes the open unit disc into the parameters with
positive weights. -/
theorem inverse_mem (line : area p ≠ 0) {w : ℂ} (hw : w ∈ ball (0 : ℂ) 1) :
    invFunOn (map p) inside w ∈ inside := by
  rw [← image line] at hw
  exact invFunOn_mem hw

/-- For sites not on one line, `map p` takes the inverse of a point of the open unit disc to
that point. -/
theorem map_inverse (line : area p ≠ 0) {w : ℂ} (hw : w ∈ ball (0 : ℂ) 1) :
    map p (invFunOn (map p) inside w) = w := by
  rw [← image line] at hw
  exact invFunOn_eq hw

/-- For sites not on one line and w in the open unit disc, there is an open partial
homeomorphism φ equal to `map p`, with w in its target, whose inverse takes w to the inverse
of w under `map p` on the open triangle and agrees near w with that inverse. -/
private theorem chart (line : area p ≠ 0) {w : ℂ} (hw : w ∈ ball (0 : ℂ) 1) :
    ∃ φ : OpenPartialHomeomorph (ℝ × ℝ) ℂ, (φ : ℝ × ℝ → ℂ) = map p ∧ w ∈ φ.target ∧
      φ.symm w = invFunOn (map p) inside w ∧ invFunOn (map p) inside =ᶠ[𝓝 w] φ.symm := by
  have gw := inverse_mem line hw
  have ew := map_inverse line hw
  have d : HasStrictFDerivAt (map p) (equiv line gw : ℝ × ℝ →L[ℝ] ℂ)
      (invFunOn (map p) inside w) := by
    rw [equiv_coe]
    exact Disc.deriv (away line gw)
  set φ := d.toOpenPartialHomeomorph (map p)
  have hφ : (φ : ℝ × ℝ → ℂ) = map p := d.toOpenPartialHomeomorph_coe
  have src := d.mem_toOpenPartialHomeomorph_source
  have tgt : w ∈ φ.target := by
    have := d.image_mem_toOpenPartialHomeomorph_target
    rwa [ew] at this
  have sw : φ.symm w = invFunOn (map p) inside w := by
    have := φ.left_inv src
    rwa [hφ,ew] at this
  refine ⟨φ,hφ,tgt,sw,?_⟩
  have opn : IsOpen (φ '' (φ.source ∩ inside)) :=
    φ.isOpen_image_of_subset_source (φ.open_source.inter inside_open) inter_subset_left
  have mem : w ∈ φ '' (φ.source ∩ inside) := ⟨_,⟨src,gw⟩,by rw [hφ,ew]⟩
  filter_upwards [opn.mem_nhds mem]
  rintro _ ⟨e,he,rfl⟩
  have im : φ e ∈ map p '' inside := ⟨e,he.2,by rw [hφ]⟩
  rw [φ.left_inv he.1]
  exact injOn line (invFunOn_mem im) he.2 ((invFunOn_eq im).trans (by rw [hφ]))

/-- For sites not on one line, the inverse of `map p` on the open triangle is n times
continuously differentiable at each point of the open unit disc, for every order n. -/
theorem inverse_contDiffAt (line : area p ≠ 0) {w : ℂ} (hw : w ∈ ball (0 : ℂ) 1) :
    ContDiffAt ℝ n (invFunOn (map p) inside) w := by
  obtain ⟨φ,hφ,tgt,sw,ev⟩ := chart line hw
  have gw := inverse_mem line hw
  have d : HasFDerivAt φ (equiv line gw : ℝ × ℝ →L[ℝ] ℂ) (φ.symm w) := by
    rw [hφ,sw,equiv_coe]
    exact (Disc.deriv (away line gw)).hasFDerivAt
  have c : ContDiffAt ℝ n φ (φ.symm w) := by
    rw [hφ,sw]
    exact contDiffAt (away line gw)
  exact (φ.contDiffAt_symm tgt d c).congr_of_eventuallyEq ev

/-- For sites not on one line and w in the open unit disc, the inverse of `map p` on the open
triangle has at w a derivative that is a right inverse of `linear p` at the inverse of w. -/
theorem inverse_hasFDerivAt (line : area p ≠ 0) {w : ℂ} (hw : w ∈ ball (0 : ℂ) 1) :
    ∃ L : ℂ →L[ℝ] ℝ × ℝ, HasFDerivAt (invFunOn (map p) inside) L w ∧
      ∀ v, linear p (invFunOn (map p) inside w) (L v) = v := by
  obtain ⟨φ,hφ,tgt,sw,ev⟩ := chart line hw
  have gw := inverse_mem line hw
  have d : HasFDerivAt φ (equiv line gw : ℝ × ℝ →L[ℝ] ℂ) (φ.symm w) := by
    rw [hφ,sw,equiv_coe]
    exact (Disc.deriv (away line gw)).hasFDerivAt
  refine ⟨(equiv line gw).symm,(φ.hasFDerivAt_symm tgt d).congr_of_eventuallyEq ev,fun v => ?_⟩
  exact (equiv line gw).apply_symm_apply v

/-- The level curve of radius ρ: at ψ, the parameter of the open triangle that `map p` takes to
ρ e^{iψ}, chosen by `Function.invFunOn`. -/
def curve (p : Fin 3 → ℂ) (ρ ψ : ℝ) : ℝ × ℝ :=
  invFunOn (map p) inside ((ρ : ℂ) * Complex.exp (ψ * Complex.I))

variable {ρ : ℝ}

/-- For 0 ≤ ρ < 1, ρ e^{iψ} lies in the open unit disc. -/
private theorem circle_mem (h0 : 0 ≤ ρ) (h1 : ρ < 1) (ψ : ℝ) :
    (ρ : ℂ) * Complex.exp (ψ * Complex.I) ∈ ball (0 : ℂ) 1 := by
  rw [mem_ball_zero_iff,norm_mul,Complex.norm_exp_ofReal_mul_I,mul_one,Complex.norm_of_nonneg h0]
  exact h1

/-- For sites not on one line and 0 ≤ ρ < 1, the level curve has positive weights. -/
theorem curve_mem (line : area p ≠ 0) (h0 : 0 ≤ ρ) (h1 : ρ < 1) (ψ : ℝ) :
    curve p ρ ψ ∈ inside :=
  inverse_mem line (circle_mem h0 h1 ψ)

/-- For sites not on one line and 0 ≤ ρ < 1, `map p` is ρ e^{iψ} on the level curve. -/
theorem map_curve (line : area p ≠ 0) (h0 : 0 ≤ ρ) (h1 : ρ < 1) (ψ : ℝ) :
    map p (curve p ρ ψ) = ρ * Complex.exp (ψ * Complex.I) :=
  map_inverse line (circle_mem h0 h1 ψ)

/-- The level curve has period 2π. -/
theorem curve_periodic (ψ : ℝ) : curve p ρ (ψ + 2 * π) = curve p ρ ψ := by
  have e : Complex.exp (((2 * π : ℝ) : ℂ) * Complex.I) = 1 := by
    push_cast
    exact Complex.exp_two_pi_mul_I
  simp only [curve,Complex.ofReal_add,add_mul,Complex.exp_add,e,mul_one]

/-- For sites not on one line and 0 ≤ ρ < 1, the level curve is n times continuously
differentiable, for every order n. -/
theorem curve_contDiff (line : area p ≠ 0) (h0 : 0 ≤ ρ) (h1 : ρ < 1) :
    ContDiff ℝ n (curve p ρ) := by
  have c : ContDiff ℝ n fun ψ : ℝ => (ρ : ℂ) * Complex.exp (ψ * Complex.I) :=
    contDiff_const.mul ((Complex.ofRealCLM.contDiff.mul contDiff_const).cexp)
  exact contDiff_iff_contDiffAt.mpr fun ψ =>
    (inverse_contDiffAt line (circle_mem h0 h1 ψ)).comp ψ c.contDiffAt

/-- For sites not on one line and 0 ≤ ρ < 1, the level curve has a derivative at each ψ. -/
theorem curve_hasDerivAt (line : area p ≠ 0) (h0 : 0 ≤ ρ) (h1 : ρ < 1) (ψ : ℝ) :
    HasDerivAt (curve p ρ) (_root_.deriv (curve p ρ) ψ) ψ :=
  ((curve_contDiff (n := 1) line h0 h1).differentiable one_ne_zero ψ).hasDerivAt

/-- For sites not on one line and 0 ≤ ρ < 1, `linear p` takes the velocity of the level curve
to i ρ e^{iψ}. -/
theorem curve_deriv (line : area p ≠ 0) (h0 : 0 ≤ ρ) (h1 : ρ < 1) (ψ : ℝ) :
    linear p (curve p ρ ψ) (_root_.deriv (curve p ρ) ψ) =
      Complex.I * (ρ * Complex.exp (ψ * Complex.I)) := by
  have a := (Disc.deriv (away line (curve_mem line h0 h1 ψ))).hasFDerivAt.comp_hasDerivAt ψ
    (curve_hasDerivAt line h0 h1 ψ)
  have e : map p ∘ curve p ρ = fun ψ : ℝ => (ρ : ℂ) * Complex.exp (ψ * Complex.I) :=
    funext (map_curve line h0 h1)
  have b : HasDerivAt (fun ψ : ℝ => (ρ : ℂ) * Complex.exp (ψ * Complex.I))
      (ρ * (Complex.exp (ψ * Complex.I) * (((1 : ℝ) : ℂ) * Complex.I))) ψ :=
    (((hasDerivAt_id ψ).ofReal_comp.mul_const Complex.I).cexp).const_mul (ρ : ℂ)
  rw [e] at a
  rw [a.unique b]
  push_cast
  ring

/-- For sites not on one line and 0 < ρ < 1, the velocity of the level curve is not zero. -/
theorem curve_deriv_ne (line : area p ≠ 0) (h0 : 0 < ρ) (h1 : ρ < 1) (ψ : ℝ) :
    _root_.deriv (curve p ρ) ψ ≠ 0 := by
  intro z
  have k := curve_deriv line h0.le h1 ψ
  rw [z,map_zero] at k
  exact mul_ne_zero Complex.I_ne_zero (mul_ne_zero (Complex.ofReal_ne_zero.mpr h0.ne')
    (Complex.exp_ne_zero _)) k.symm

/-- For sites not on one line and 0 < ρ < 1, the level curve is injective on [0, 2π). -/
theorem curve_injOn (line : area p ≠ 0) (h0 : 0 < ρ) (h1 : ρ < 1) :
    InjOn (curve p ρ) (Ico 0 (2 * π)) := by
  intro a ha b hb e
  have k := congrArg (map p) e
  rw [map_curve line h0.le h1,map_curve line h0.le h1] at k
  obtain ⟨m,hm⟩ := Complex.exp_eq_exp_iff_exists_int.mp
    (mul_left_cancel₀ (Complex.ofReal_ne_zero.mpr h0.ne') k)
  have hi : a = b + m * (2 * π) := by simpa using congrArg Complex.im hm
  have p2 : 0 < 2 * π := by positivity
  have m1 : (m : ℝ) < 1 :=
    lt_of_mul_lt_mul_right (a := 2 * π) (by linarith [ha.2,hb.1]) p2.le
  have m2 : (-1 : ℝ) < m :=
    lt_of_mul_lt_mul_right (a := 2 * π) (by linarith [ha.1,hb.2]) p2.le
  have z : m = 0 := by
    have : m < 1 := by exact_mod_cast m1
    have : -1 < m := by exact_mod_cast m2
    omega
  rw [hi,z,Int.cast_zero,zero_mul,add_zero]

/-- For sites not on one line and 0 ≤ ρ < 1, the range of the level curve is the set of
parameters with positive weights at which `map p` has norm ρ. -/
theorem curve_range (line : area p ≠ 0) (h0 : 0 ≤ ρ) (h1 : ρ < 1) :
    range (curve p ρ) = {x | x ∈ inside ∧ ‖map p x‖ = ρ} := by
  ext x
  constructor
  · rintro ⟨ψ,rfl⟩
    refine ⟨curve_mem line h0 h1 ψ,?_⟩
    rw [map_curve line h0 h1,norm_mul,Complex.norm_exp_ofReal_mul_I,mul_one,
      Complex.norm_of_nonneg h0]
  · rintro ⟨hx,e⟩
    refine ⟨Complex.arg (map p x),?_⟩
    have k : (ρ : ℂ) * Complex.exp (Complex.arg (map p x) * Complex.I) = map p x := by
      rw [← e]
      exact Complex.norm_mul_exp_arg_mul_I _
    rw [curve,k]
    exact (injOn line).leftInvOn_invFunOn hx

/-- For three sites of space not on one line, the frontier of the region of the triangle is
the range of the level curve of radius 1/3 of the map of the copy. -/
theorem region_frontier_curve {s : Fin 3 → Space} (line : ¬Collinear ℝ (Set.range s)) :
    frontier (region s) = range (curve (copy s) (1 / 3)) := by
  rw [region_frontier line,curve_range (area_copy line) (by norm_num) (by norm_num)]

/-- The linear map h ↦ 2 Re (conj (map p x) · linear p x h). -/
def normSqLinear (p : Fin 3 → ℂ) (x : ℝ × ℝ) : ℝ × ℝ →L[ℝ] ℝ :=
  LinearMap.toContinuousLinearMap
    { toFun := fun h => 2 * (conj (map p x) * linear p x h).re
      map_add' := fun h k => by simp only [map_add,mul_add,Complex.add_re]
      map_smul' := fun t h => by
        simp only [map_smul,Complex.real_smul,RingHom.id_apply,smul_eq_mul]
        simp only [Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,Complex.im_ofReal_mul]
        ring }

/-- The value of `normSqLinear p x` at h. -/
theorem normSqLinear_apply (p : Fin 3 → ℂ) (x h : ℝ × ℝ) :
    normSqLinear p x h = 2 * (conj (map p x) * linear p x h).re :=
  rfl

/-- For sites not on one line and parameters with positive weights, ‖map p‖² has the strict
derivative `normSqLinear p x` at x. -/
theorem normSq_hasStrictFDerivAt (line : area p ≠ 0) (hx : x ∈ inside) :
    HasStrictFDerivAt (fun y => ‖map p y‖ ^ 2) (normSqLinear p x) x := by
  refine ((hasStrictFDerivAt_norm_sq (map p x)).comp x (Disc.deriv (away line hx))).congr_fderiv
    (ContinuousLinearMap.ext fun h => ?_)
  simp [normSqLinear_apply,Complex.inner]
  ring

/-- For sites not on one line and parameters with positive weights, ‖map p‖² is n times
continuously differentiable at x, for every order n. -/
theorem normSq_contDiffAt (line : area p ≠ 0) (hx : x ∈ inside) :
    ContDiffAt ℝ n (fun y => ‖map p y‖ ^ 2) x :=
  (contDiffAt (away line hx)).norm_sq ℝ

/-- For sites not on one line, parameters with positive weights and `map p x ≠ 0`, the
derivative of ‖map p‖² at x is not zero. -/
theorem normSq_fderiv_ne (line : area p ≠ 0) (hx : x ∈ inside) (h0 : map p x ≠ 0) :
    fderiv ℝ (fun y => ‖map p y‖ ^ 2) x ≠ 0 := by
  rw [(normSq_hasStrictFDerivAt line hx).hasFDerivAt.fderiv]
  intro z
  obtain ⟨h,hh⟩ := linear_surjective line hx (map p x)
  have k := congrArg (fun L : ℝ × ℝ →L[ℝ] ℝ => L h) z
  simp only [normSqLinear_apply,hh,zero_apply] at k
  rw [mul_comm (conj _),Complex.mul_conj,Complex.ofReal_re] at k
  exact h0 (Complex.normSq_eq_zero.mp (by linarith))

end

end Max.Hypotheses.PolyMax.Offplane.Disc

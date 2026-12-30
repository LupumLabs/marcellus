import Max.Hypotheses.PolyMax.Offplane.Three.Triangle.Caustic
import Max.Hypotheses.PolyMax.Offplane.Three.Disc.Onto
import Mathlib.Analysis.InnerProductSpace.NormPow

/-! # The triangle of three like charges: the kernel of the normalised charges

Three sites s of space, not on one line, and a parameter x with positive weights
(`Disc.inside`). Write p for the copy of the sites in the complex plane (`Disc.copy`), z for
the point of the copy, Pᵢ = z − pᵢ, rᵢ = |Pᵢ|, λ for the weights and Ξ = `Disc.map p x`. For a
vector a of parameters let ℓ = `Disc.rate a` and δ = Σ ℓⱼ pⱼ (`Triangle.shift`), the
displacement of the point along a.

The charges are mᵢ = λᵢ rᵢ³ divided by the power, since the copy has the distances of the
sites (`Disc.dist_copy`). So near x the normalised charges (`Triangle.normal`) are
(m₁/S, m₂/S) with S = m₀ + m₁ + m₂, and they are twice continuously differentiable at x
(`Triangle.normal_contDiffAt`).

By the quotient rule the derivative at x kills a exactly when the derivative of m along a is
a multiple of m, that is when Vᵢ = ℓᵢ rᵢ² + 3 λᵢ Re(δ conj Pᵢ) equals μ λᵢ rᵢ² for one real
μ. Now Σ Vᵢ / conj Pᵢ = (δ + 3Ξ conj δ)/2, because Σ ℓᵢ Pᵢ = −δ and Σ λᵢ = 1, and the real
w with Σ wᵢ Pᵢ = 0 are the multiples of λ, because the sites are not on one line. Hence the
derivative kills a exactly when δ + 3Ξ conj δ = 0 (`Triangle.kernel_eq`). As δ takes every
complex value, this says Re(δ conj δ') + 3 Re(δ δ' conj Ξ) = 0 for the displacement δ' along
every b (`Triangle.kernel_form`). Up to the factor 1/(2Π), with Π the power, this form is the
second derivative of the potential of the charges on the plane; that is neither used nor
proved here.

On the frontier of the region |Ξ| = 1/3 (`Disc.region_frontier`), so
|δ + 3Ξ conj δ|² = 2 (|δ|² + 3 Re(δ² conj Ξ)) and the derivative kills a exactly when
|δ|² + 3 Re(δ² conj Ξ) = 0 (`Triangle.kernel_iff`). There it kills a nonzero vector
(`Triangle.kernel_exists`), the one with δ = 1 − 3Ξ, or δ = i when 3Ξ = 1. It is not zero
(`Triangle.fderiv_ne_zero`): δ = 1 and δ = i would give 3Ξ = −1 and 3Ξ = 1. Two vectors it
kills, the first nonzero, are proportional (`Triangle.kernel_line`): both displacements satisfy
conj δ = −3 conj Ξ δ, so one times the conjugate of the other is real.

For sites not on one line every complex number z is the displacement along one vector,
`Triangle.lift s z` (`Triangle.shift_lift`), and a vector with displacement zero is zero
(`Triangle.shift_eq_zero`). The displacement is linear (`Triangle.shift_add`,
`Triangle.shift_smul`); for sites p of the plane it is `Triangle.disp p`.
-/

namespace Max.Hypotheses.PolyMax.Offplane.Triangle

open ComplexConjugate Filter Topology
open scoped RealInnerProductSpace

set_option autoImplicit false
noncomputable section

/-- The displacement Σ ℓⱼ pⱼ of the point of the copy p of the sites along a vector a of
parameters, with ℓ = `Disc.rate a`. -/
def shift (s : Fin 3 → Space) (a : ℝ × ℝ) : ℂ :=
  ∑ j, (Disc.rate a j : ℂ) * Disc.copy s j

section Plane

variable {p : Fin 3 → ℂ} {x : ℝ × ℝ}

/-- The displacement a ↦ Σ ℓⱼ pⱼ, with ℓ = `Disc.rate a`, as a continuous linear map. -/
def disp (p : Fin 3 → ℂ) : ℝ × ℝ →L[ℝ] ℂ :=
  LinearMap.toContinuousLinearMap
    { toFun := fun a => ∑ j, (Disc.rate a j : ℂ) * p j
      map_add' := fun a b => by simp [Disc.rate,Fin.sum_univ_three]; ring
      map_smul' := fun t a => by simp [Disc.rate,Fin.sum_univ_three]; ring }

/-- The value of `disp p` at a. -/
theorem disp_apply (a : ℝ × ℝ) : disp p a = ∑ j, (Disc.rate a j : ℂ) * p j :=
  rfl

/-- The displacement is a.1 (p₁ − p₀) + a.2 (p₂ − p₀). -/
theorem disp_eq (a : ℝ × ℝ) :
    disp p a = (a.1 : ℂ) * (p 1 - p 0) + (a.2 : ℂ) * (p 2 - p 0) := by
  simp [disp_apply,Disc.rate,Fin.sum_univ_three]
  ring

/-- The point minus site i is p₀ − pᵢ plus the displacement. -/
private theorem sub_eq (i : Fin 3) :
    (fun w => Disc.point p w - p i) = fun w => p 0 - p i + disp p w := by
  funext w
  simp [Disc.point,disp_apply,weights,Disc.rate,Fin.sum_univ_three]
  ring

/-- For sites not on one line, c (p₁ − p₀) + d (p₂ − p₀) = 0 with real c and d forces
c = d = 0. -/
private theorem indep (line : Disc.area p ≠ 0) {c d : ℝ}
    (h : (c : ℂ) * (p 1 - p 0) + (d : ℂ) * (p 2 - p 0) = 0) : c = 0 ∧ d = 0 := by
  have hr := congrArg Complex.re h
  have hi := congrArg Complex.im h
  simp at hr hi
  have e : Disc.area p = ((p 1).re - (p 0).re) * ((p 2).im - (p 0).im) -
      ((p 1).im - (p 0).im) * ((p 2).re - (p 0).re) := by
    simp [Disc.area]
    ring
  rw [e] at line
  constructor
  · refine (mul_eq_zero.mp ?_).resolve_right line
    linear_combination ((p 2).im - (p 0).im) * hr - ((p 2).re - (p 0).re) * hi
  · refine (mul_eq_zero.mp ?_).resolve_right line
    linear_combination ((p 1).re - (p 0).re) * hi - ((p 1).im - (p 0).im) * hr

/-- For sites not on one line the displacement vanishes only at 0. -/
private theorem disp_injective (line : Disc.area p ≠ 0) {v : ℝ × ℝ} (h : disp p v = 0) :
    v = 0 := by
  rw [disp_eq] at h
  obtain ⟨h1,h2⟩ := indep line h
  exact Prod.ext h1 h2

/-- For sites not on one line the displacement takes every complex value. -/
private theorem disp_surjective (line : Disc.area p ≠ 0) (z : ℂ) : ∃ b, disp p b = z := by
  obtain ⟨A,hA⟩ : ∃ A, p 1 - p 0 = A := ⟨_,rfl⟩
  obtain ⟨B,hB⟩ : ∃ B, p 2 - p 0 = B := ⟨_,rfl⟩
  have e : Disc.area p = A.re * B.im - A.im * B.re := by
    rw [Disc.area,hA,hB]
    simp
    ring
  generalize Disc.area p = D at line e
  refine ⟨((z.re * B.im - z.im * B.re) / D,(A.re * z.im - A.im * z.re) / D),?_⟩
  rw [disp_eq,hA,hB]
  apply Complex.ext <;>
    simp only [Complex.add_re,Complex.add_im,Complex.re_ofReal_mul,Complex.im_ofReal_mul] <;>
    field_simp
  · linear_combination (-z.re) * e
  · linear_combination (-z.im) * e

/-- With P = z − pᵢ and δ the displacement, (ℓᵢ |P|² + 3 λᵢ Re(δ conj P)) / conj P is
ℓᵢ P + 3/2 λᵢ (δ + (P / conj P) conj δ). -/
private theorem term {i : Fin 3} (hP : Disc.point p x ≠ p i) (a : ℝ × ℝ) :
    ((Disc.rate a i * ‖Disc.point p x - p i‖ ^ 2 +
      3 * weights x i * (disp p a * conj (Disc.point p x - p i)).re : ℝ) : ℂ) /
        conj (Disc.point p x - p i) =
      (Disc.rate a i : ℂ) * (Disc.point p x - p i) + 3 / 2 * (weights x i : ℂ) *
        (disp p a + (Disc.point p x - p i) / conj (Disc.point p x - p i) * conj (disp p a)) := by
  have hc : conj (Disc.point p x - p i) ≠ 0 := (map_ne_zero _).mpr (sub_ne_zero.mpr hP)
  have hc' : Disc.point p x - p i ≠ 0 := sub_ne_zero.mpr hP
  push_cast
  rw [Complex.re_eq_add_conj,← Complex.mul_conj']
  simp only [map_mul,Complex.conj_conj]
  field_simp

/-- For positive weights, Σ (ℓᵢ rᵢ² + 3 λᵢ Re(δ conj Pᵢ)) / conj Pᵢ = (δ + 3Ξ conj δ)/2. -/
private theorem key (line : Disc.area p ≠ 0) (hx : x ∈ Disc.inside) (a : ℝ × ℝ) :
    ∑ i, ((Disc.rate a i * ‖Disc.point p x - p i‖ ^ 2 +
      3 * weights x i * (disp p a * conj (Disc.point p x - p i)).re : ℝ) : ℂ) /
        conj (Disc.point p x - p i) =
      (disp p a + 3 * Disc.map p x * conj (disp p a)) / 2 := by
  simp only [term (Disc.away line hx _)]
  have hl : ∑ i, (Disc.rate a i : ℂ) * (Disc.point p x - p i) = -disp p a := by
    rw [disp_apply]
    simp [Disc.rate,Fin.sum_univ_three]
    ring
  have hw : ∑ i, (weights x i : ℂ) = 1 := by
    rw [← Complex.ofReal_sum,weights_sum,Complex.ofReal_one]
  simp only [Fin.sum_univ_three,Disc.map] at hl hw ⊢
  linear_combination hl + 3 / 2 * disp p a * hw

/-- For sites not on one line, real w with Σ wᵢ Pᵢ = 0 are (Σ wⱼ) times the weights. -/
theorem relation (line : Disc.area p ≠ 0) {w : Fin 3 → ℝ}
    (h : ∑ i, (w i : ℂ) * (Disc.point p x - p i) = 0) (i : Fin 3) :
    w i = (∑ j, w j) * weights x i := by
  have ps := Disc.point_sub p x
  simp only [Fin.sum_univ_three] at h ps ⊢
  obtain ⟨c,d⟩ := indep line (c := w 1 - (w 0 + w 1 + w 2) * x.1)
    (d := w 2 - (w 0 + w 1 + w 2) * x.2) (by
      simp only [weights,Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_two,
        Matrix.tail_cons,Matrix.head_cons] at ps
      push_cast at ps ⊢
      linear_combination ((w 0 : ℂ) + w 1 + w 2) * ps - h)
  fin_cases i <;>
    simp [weights] <;> linarith

/-- For sites not on one line and positive weights, ℓᵢ rᵢ² + 3 λᵢ Re(δ conj Pᵢ) = μ λᵢ rᵢ²
for one real μ and all i exactly when δ + 3Ξ conj δ = 0. -/
private theorem alg (line : Disc.area p ≠ 0) (hx : x ∈ Disc.inside) (a : ℝ × ℝ) :
    (∃ μ : ℝ, ∀ i, Disc.rate a i * ‖Disc.point p x - p i‖ ^ 2 +
        3 * weights x i * (disp p a * conj (Disc.point p x - p i)).re =
        μ * (weights x i * ‖Disc.point p x - p i‖ ^ 2)) ↔
      disp p a + 3 * Disc.map p x * conj (disp p a) = 0 := by
  have K := key line hx a
  have hc (i : Fin 3) : Disc.point p x - p i ≠ 0 := sub_ne_zero.mpr (Disc.away line hx i)
  have hc' (i : Fin 3) : conj (Disc.point p x - p i) ≠ 0 := (map_ne_zero _).mpr (hc i)
  constructor
  · rintro ⟨μ,hμ⟩
    have t (i : Fin 3) : ((μ * (weights x i * ‖Disc.point p x - p i‖ ^ 2) : ℝ) : ℂ) /
        conj (Disc.point p x - p i) = μ * ((weights x i : ℂ) * (Disc.point p x - p i)) := by
      push_cast
      rw [← Complex.mul_conj',← mul_assoc,← mul_assoc]
      rw [mul_div_cancel_right₀ _ (hc' i),mul_assoc]
    simp only [hμ,t,← Finset.mul_sum,Disc.point_sub,mul_zero] at K
    linear_combination -2 * K
  · intro hE
    rw [hE,zero_div] at K
    obtain ⟨w,hw⟩ : ∃ w : Fin 3 → ℝ, ∀ i, w i = (Disc.rate a i * ‖Disc.point p x - p i‖ ^ 2 +
        3 * weights x i * (disp p a * conj (Disc.point p x - p i)).re) /
          ‖Disc.point p x - p i‖ ^ 2 := ⟨_,fun i => rfl⟩
    have t (i : Fin 3) : ((Disc.rate a i * ‖Disc.point p x - p i‖ ^ 2 +
        3 * weights x i * (disp p a * conj (Disc.point p x - p i)).re : ℝ) : ℂ) /
          conj (Disc.point p x - p i) = (w i : ℂ) * (Disc.point p x - p i) := by
      rw [hw i]
      have := norm_ne_zero_iff.mpr (hc i)
      push_cast
      rw [← Complex.mul_conj']
      field_simp [hc i,hc' i]
    simp only [t] at K
    refine ⟨∑ j, w j,fun i => ?_⟩
    have e := relation line K i
    rw [hw i] at e
    have := pow_ne_zero 2 (norm_ne_zero_iff.mpr (hc i))
    rw [div_eq_iff this] at e
    linear_combination e

/-- The derivative of one weight, as a continuous linear map. -/
private def rateR (i : Fin 3) : ℝ × ℝ →L[ℝ] ℝ :=
  LinearMap.toContinuousLinearMap
    { toFun := fun h => Disc.rate h i
      map_add' := fun h k => by fin_cases i <;> simp [Disc.rate]; ring
      map_smul' := fun t h => by fin_cases i <;> simp [Disc.rate]; ring }

/-- Each weight has the derivative `rateR i`. -/
private theorem hasFDerivAt_weights (i : Fin 3) (w : ℝ × ℝ) :
    HasFDerivAt (fun w : ℝ × ℝ => weights w i) (rateR i) w := by
  have e : (fun w : ℝ × ℝ => weights w i) = fun w => weights 0 i + rateR i w := by
    funext w
    fin_cases i <;> simp [rateR,weights,Disc.rate]
    ring
  rw [e]
  exact (rateR i).hasFDerivAt.const_add _

/-- Each weight is twice continuously differentiable. -/
private theorem smooth_weights (i : Fin 3) : ContDiff ℝ 2 fun w : ℝ × ℝ => weights w i := by
  fin_cases i <;> simp [weights] <;> fun_prop

/-- The point minus a site is twice continuously differentiable. -/
private theorem smooth_sub (i : Fin 3) : ContDiff ℝ 2 fun w => Disc.point p w - p i := by
  rw [sub_eq]
  exact contDiff_const.add (disp p).contDiff

/-- The point minus a site has the derivative `disp p`. -/
private theorem hasFDerivAt_sub (i : Fin 3) (w : ℝ × ℝ) :
    HasFDerivAt (fun w => Disc.point p w - p i) (disp p) w := by
  rw [sub_eq]
  exact (disp p).hasFDerivAt.const_add _

/-- The weight of site i times the cube of the distance of the point from site i. -/
def cube (p : Fin 3 → ℂ) (i : Fin 3) (w : ℝ × ℝ) : ℝ :=
  weights w i * ‖Disc.point p w - p i‖ ^ 3

/-- The derivative of λᵢ rᵢ³ along a is rᵢ (ℓᵢ rᵢ² + 3 λᵢ Re(δ conj Pᵢ)). -/
theorem cube_hasFDerivAt (x : ℝ × ℝ) (i : Fin 3) :
    ∃ M : ℝ × ℝ →L[ℝ] ℝ, HasFDerivAt (cube p i) M x ∧ ∀ a, M a =
      ‖Disc.point p x - p i‖ * (Disc.rate a i * ‖Disc.point p x - p i‖ ^ 2 +
        3 * weights x i * (disp p a * conj (Disc.point p x - p i)).re) := by
  have h3 := (hasFDerivAt_norm_rpow (Disc.point p x - p i) (p := 3) (by norm_num)).comp x
    (hasFDerivAt_sub i x)
  have h3' : HasFDerivAt (fun w => ‖Disc.point p w - p i‖ ^ 3)
      (((3 * ‖Disc.point p x - p i‖ ^ ((3 : ℝ) - 2)) •
        innerSL ℝ (Disc.point p x - p i)).comp (disp p)) x := by
    have e : (fun w => ‖Disc.point p w - p i‖ ^ 3) =
        (fun v : ℂ => ‖v‖ ^ (3 : ℝ)) ∘ fun w => Disc.point p w - p i := by
      funext w
      simp
    rw [e]
    exact h3
  refine ⟨_,(hasFDerivAt_weights i x).mul h3',fun a => ?_⟩
  norm_num [rateR,Complex.inner,Real.rpow_one]
  ring

/-- The quotient rule for (m₁/Σm, m₂/Σm): its derivative kills a exactly when the derivatives
of the mᵢ along a are a common multiple of the mᵢ. -/
private theorem quotient {m : Fin 3 → ℝ × ℝ → ℝ} {M : Fin 3 → ℝ × ℝ →L[ℝ] ℝ} {x : ℝ × ℝ}
    (hm : ∀ i, HasFDerivAt (m i) (M i) x) (hS : ∑ i, m i x ≠ 0) :
    ∃ G : ℝ × ℝ →L[ℝ] ℝ × ℝ,
      HasFDerivAt (fun w => (m 1 w / ∑ i, m i w, m 2 w / ∑ i, m i w)) G x ∧
      ∀ a, G a = 0 ↔ ∃ μ : ℝ, ∀ i, M i a = μ * m i x := by
  have hσ : HasFDerivAt (fun w => ∑ i, m i w) (∑ i, M i) x :=
    HasFDerivAt.fun_sum fun i _ => hm i
  have hinv := (hasFDerivAt_inv hS).comp x hσ
  have hn (k : Fin 3) := (hm k).fun_mul hinv
  have e : (fun w => (m 1 w / ∑ i, m i w, m 2 w / ∑ i, m i w)) = fun w =>
      (m 1 w * ((fun x => x⁻¹) ∘ fun w => ∑ i, m i w) w,
        m 2 w * ((fun x => x⁻¹) ∘ fun w => ∑ i, m i w) w) := by
    funext w
    simp [div_eq_mul_inv]
  rw [e]
  refine ⟨_,(hn 1).prodMk (hn 2),fun a => ?_⟩
  simp [Prod.ext_iff]
  simp only [Fin.sum_univ_three] at hS ⊢
  constructor
  · rintro ⟨h1,h2⟩
    field_simp at h1 h2
    refine ⟨(M 0 a + M 1 a + M 2 a) / (m 0 x + m 1 x + m 2 x),fun i => ?_⟩
    rw [div_mul_eq_mul_div,eq_div_iff hS]
    fin_cases i
    · simp only [Fin.zero_eta,Fin.isValue]
      linear_combination -h1 - h2
    · simp only [Fin.mk_one,Fin.isValue]
      linear_combination h1
    · simp only [Fin.reduceFinMk,Fin.isValue]
      linear_combination h2
  · rintro ⟨μ,hμ⟩
    simp only [hμ]
    field_simp
    constructor <;> ring

end Plane

section Sites

variable {s : Fin 3 → Space} {x : ℝ × ℝ}

/-- `shift s` is the displacement map of the copy. -/
theorem shift_eq (a : ℝ × ℝ) : shift s a = disp (Disc.copy s) a :=
  rfl

/-- The vector of parameters whose displacement is z, when the sites are not on one line:
the solution a of a.1 (p₁ − p₀) + a.2 (p₂ − p₀) = z by Cramer's rule, with p the copy. -/
def lift (s : Fin 3 → Space) (z : ℂ) : ℝ × ℝ :=
  ((z.re * (Disc.copy s 2 - Disc.copy s 0).im - z.im * (Disc.copy s 2 - Disc.copy s 0).re) /
      Disc.area (Disc.copy s),
    ((Disc.copy s 1 - Disc.copy s 0).re * z.im - (Disc.copy s 1 - Disc.copy s 0).im * z.re) /
      Disc.area (Disc.copy s))

/-- For sites not on one line the displacement of `lift s z` is z. -/
theorem shift_lift (line : ¬Collinear ℝ (Set.range s)) (z : ℂ) : shift s (lift s z) = z := by
  have ar := Disc.area_copy line
  obtain ⟨A,hA⟩ : ∃ A, Disc.copy s 1 - Disc.copy s 0 = A := ⟨_,rfl⟩
  obtain ⟨B,hB⟩ : ∃ B, Disc.copy s 2 - Disc.copy s 0 = B := ⟨_,rfl⟩
  have e : Disc.area (Disc.copy s) = A.re * B.im - A.im * B.re := by
    rw [Disc.area,hA,hB]
    simp
    ring
  rw [shift_eq,disp_eq,lift,hA,hB]
  generalize Disc.area (Disc.copy s) = D at ar e
  apply Complex.ext <;>
    simp only [Complex.add_re,Complex.add_im,Complex.re_ofReal_mul,Complex.im_ofReal_mul] <;>
    field_simp
  · linear_combination (-z.re) * e
  · linear_combination (-z.im) * e

/-- For sites not on one line a vector of parameters with displacement zero is zero. -/
theorem shift_eq_zero (line : ¬Collinear ℝ (Set.range s)) {a : ℝ × ℝ} (h : shift s a = 0) :
    a = 0 :=
  disp_injective (Disc.area_copy line) h

/-- The displacement is additive. -/
theorem shift_add (s : Fin 3 → Space) (a b : ℝ × ℝ) : shift s (a + b) = shift s a + shift s b :=
  map_add (disp (Disc.copy s)) a b

/-- The displacement commutes with real multiples. -/
theorem shift_smul (s : Fin 3 → Space) (t : ℝ) (a : ℝ × ℝ) :
    shift s (t • a) = (t : ℂ) * shift s a := by
  have h := map_smul (disp (Disc.copy s)) t a
  rw [Complex.real_smul] at h
  exact h

/-- For sites not on one line and positive weights, near x the normalised charges are
(m₁/S, m₂/S) with mᵢ = λᵢ rᵢ³ for the copy and S = m₀ + m₁ + m₂. -/
theorem normal_near (line : ¬Collinear ℝ (Set.range s)) (hx : x ∈ Disc.inside) :
    normal s =ᶠ[𝓝 x] fun w => (cube (Disc.copy s) 1 w / ∑ i, cube (Disc.copy s) i w,
      cube (Disc.copy s) 2 w / ∑ i, cube (Disc.copy s) i w) := by
  filter_upwards [Disc.inside_open.mem_nhds hx] with w hw
  have hP := (power_pos_of_pos line hw).ne'
  have e (i : Fin 3) : charge s w i = cube (Disc.copy s) i w / power s w := by
    rw [charge,cube,Disc.dist_copy line]
  simp only [normal,e,← Finset.sum_div,div_div_div_cancel_right₀ hP]

/-- For sites not on one line and positive weights, S = m₀ + m₁ + m₂ is positive. -/
theorem cube_pos (line : ¬Collinear ℝ (Set.range s)) (hx : x ∈ Disc.inside) :
    0 < ∑ i, cube (Disc.copy s) i x :=
  Finset.sum_pos (fun i _ => mul_pos (hx i) (pow_pos (norm_pos_iff.mpr
    (sub_ne_zero.mpr (Disc.away (Disc.area_copy line) hx i))) 3)) Finset.univ_nonempty

/-- For sites not on one line, the normalised charges are twice continuously differentiable
at each parameter with positive weights. -/
theorem normal_contDiffAt (line : ¬Collinear ℝ (Set.range s)) (hx : x ∈ Disc.inside) :
    ContDiffAt ℝ 2 (normal s) x := by
  have hc (i : Fin 3) : ContDiffAt ℝ 2 (cube (Disc.copy s) i) x :=
    (smooth_weights i).contDiffAt.mul (((smooth_sub i).contDiffAt.norm ℝ
      (sub_ne_zero.mpr (Disc.away (Disc.area_copy line) hx i))).pow 3)
  have hS : ContDiffAt ℝ 2 (fun w => ∑ i, cube (Disc.copy s) i w) x :=
    ContDiffAt.sum fun i _ => hc i
  have S0 := (cube_pos line hx).ne'
  exact (((hc 1).div hS S0).prodMk ((hc 2).div hS S0)).congr_of_eventuallyEq (normal_near line hx)

/-- For sites not on one line and a parameter x with positive weights, the derivative at x of
the normalised charges kills a exactly when δ + 3Ξ conj δ = 0, with δ the displacement along
a and Ξ the map to the disc of the copy at x. -/
theorem kernel_eq (line : ¬Collinear ℝ (Set.range s)) (hx : x ∈ Disc.inside) (a : ℝ × ℝ) :
    fderiv ℝ (normal s) x a = 0 ↔
      shift s a + 3 * Disc.map (Disc.copy s) x * conj (shift s a) = 0 := by
  have ar := Disc.area_copy line
  choose M hM hMa using fun i => cube_hasFDerivAt (p := Disc.copy s) x i
  obtain ⟨G,hG,hGa⟩ := quotient hM (cube_pos line hx).ne'
  rw [(normal_near line hx).fderiv_eq,hG.fderiv,hGa,shift_eq,← alg ar hx a]
  refine exists_congr fun μ => forall_congr' fun i => ?_
  have r := norm_pos_iff.mpr (sub_ne_zero.mpr (Disc.away ar hx i))
  rw [hMa,cube]
  constructor
  · intro h
    refine mul_left_cancel₀ r.ne' ?_
    linear_combination h
  · intro h
    rw [h]
    ring

/-- For sites not on one line and a parameter x with positive weights, the derivative at x of
the normalised charges kills a exactly when Re(δ conj δ') + 3 Re(δ δ' conj Ξ) = 0 for the
displacements δ along a and δ' along every b, with Ξ the map to the disc of the copy at x. -/
theorem kernel_form (line : ¬Collinear ℝ (Set.range s)) (hx : x ∈ Disc.inside) (a : ℝ × ℝ) :
    fderiv ℝ (normal s) x a = 0 ↔ ∀ b : ℝ × ℝ, (shift s a * conj (shift s b)).re +
      3 * (shift s a * shift s b * conj (Disc.map (Disc.copy s) x)).re = 0 := by
  rw [kernel_eq line hx]
  set δ := shift s a
  set Ξ := Disc.map (Disc.copy s) x
  have id (w : ℂ) : (δ * conj w).re + 3 * (δ * w * conj Ξ).re =
      (conj w * (δ + 3 * Ξ * conj δ)).re := by
    simp [Complex.mul_re,Complex.mul_im]
    ring
  constructor
  · intro h b
    rw [id,h,mul_zero,Complex.zero_re]
  · intro h
    obtain ⟨b,hb⟩ := disp_surjective (Disc.area_copy line) (δ + 3 * Ξ * conj δ)
    have k := h b
    rw [id,shift_eq,hb,← Complex.normSq_eq_conj_mul_self,Complex.ofReal_re] at k
    exact Complex.normSq_eq_zero.mp k

/-- On the frontier of the region the weights are positive and the map to the disc of the
copy has norm 1/3. -/
private theorem frontier_mem (line : ¬Collinear ℝ (Set.range s))
    (hx : x ∈ frontier (region s)) : x ∈ Disc.inside ∧ ‖Disc.map (Disc.copy s) x‖ = 1 / 3 := by
  rw [Disc.region_frontier line] at hx
  exact hx

/-- For sites not on one line and x on the frontier of the region, the derivative at x of the
normalised charges kills a exactly when |δ|² + 3 Re(δ² conj Ξ) = 0, with δ the displacement
along a and Ξ the map to the disc of the copy at x. -/
theorem kernel_iff (line : ¬Collinear ℝ (Set.range s)) (hx : x ∈ frontier (region s))
    (a : ℝ × ℝ) : fderiv ℝ (normal s) x a = 0 ↔
      ‖shift s a‖ ^ 2 + 3 * (shift s a ^ 2 * conj (Disc.map (Disc.copy s) x)).re = 0 := by
  obtain ⟨hin,hn⟩ := frontier_mem line hx
  rw [kernel_eq line hin]
  set δ := shift s a
  set Ξ := Disc.map (Disc.copy s) x
  have h9 : Ξ.re * Ξ.re + Ξ.im * Ξ.im = 1 / 9 := by
    rw [← Complex.normSq_apply,← Complex.sq_norm,hn]
    norm_num
  have id : Complex.normSq (δ + 3 * Ξ * conj δ) =
      2 * (‖δ‖ ^ 2 + 3 * (δ ^ 2 * conj Ξ).re) := by
    rw [Complex.sq_norm,Complex.normSq_apply,Complex.normSq_apply]
    simp [Complex.mul_re,Complex.mul_im,pow_two]
    linear_combination 9 * (δ.re * δ.re + δ.im * δ.im) * h9
  rw [← Complex.normSq_eq_zero,id]
  constructor <;> intro h <;> linarith

/-- For sites not on one line and x on the frontier of the region, the derivative at x of the
normalised charges kills a nonzero vector. -/
theorem kernel_exists (line : ¬Collinear ℝ (Set.range s)) (hx : x ∈ frontier (region s)) :
    ∃ a : ℝ × ℝ, a ≠ 0 ∧ fderiv ℝ (normal s) x a = 0 := by
  obtain ⟨hin,hn⟩ := frontier_mem line hx
  set Ξ := Disc.map (Disc.copy s) x
  have h9 : Ξ * conj Ξ = 1 / 9 := by
    rw [Complex.mul_conj',hn]
    norm_num
  obtain ⟨δ,δ0,hδ⟩ : ∃ δ : ℂ, δ ≠ 0 ∧ δ + 3 * Ξ * conj δ = 0 := by
    by_cases h : 3 * Ξ = 1
    · refine ⟨Complex.I,Complex.I_ne_zero,?_⟩
      rw [h,Complex.conj_I]
      ring
    · refine ⟨1 - 3 * Ξ,sub_ne_zero.mpr (Ne.symm h),?_⟩
      simp only [map_sub,map_one,map_mul,map_ofNat]
      linear_combination -9 * h9
  obtain ⟨a,ha⟩ := disp_surjective (Disc.area_copy line) δ
  refine ⟨a,fun h => δ0 ?_,(kernel_eq line hin a).mpr ?_⟩
  · rw [← ha,h,map_zero]
  · rw [shift_eq,ha]
    exact hδ

/-- For sites not on one line and x on the frontier of the region, the derivative at x of the
normalised charges is not zero. -/
theorem fderiv_ne_zero (line : ¬Collinear ℝ (Set.range s)) (hx : x ∈ frontier (region s)) :
    fderiv ℝ (normal s) x ≠ 0 := by
  obtain ⟨hin,-⟩ := frontier_mem line hx
  intro h
  have k (z : ℂ) : z + 3 * Disc.map (Disc.copy s) x * conj z = 0 := by
    obtain ⟨a,ha⟩ := disp_surjective (Disc.area_copy line) z
    have := (kernel_eq line hin a).mp (by simp [h])
    rwa [shift_eq,ha] at this
  have k1 := k 1
  have kI := k Complex.I
  rw [map_one] at k1
  rw [Complex.conj_I] at kI
  exact mul_ne_zero two_ne_zero Complex.I_ne_zero (by linear_combination Complex.I * k1 + kI)

/-- For sites not on one line and x on the frontier of the region, if the derivative at x of
the normalised charges kills a nonzero a and kills b, then b is a real multiple of a. -/
theorem kernel_line (line : ¬Collinear ℝ (Set.range s)) (hx : x ∈ frontier (region s))
    {a b : ℝ × ℝ} (ha : a ≠ 0) (ka : fderiv ℝ (normal s) x a = 0)
    (kb : fderiv ℝ (normal s) x b = 0) : ∃ t : ℝ, b = t • a := by
  obtain ⟨hin,-⟩ := frontier_mem line hx
  have ar := Disc.area_copy line
  rw [kernel_eq line hin,shift_eq] at ka kb
  set Ξ := Disc.map (Disc.copy s) x
  set u := disp (Disc.copy s) a with hu
  set v := disp (Disc.copy s) b with hv
  have u0 : u ≠ 0 := fun h => ha (disp_injective ar h)
  have cu0 : conj u ≠ 0 := (map_ne_zero _).mpr u0
  have cu : conj u = -(3 * conj Ξ * u) := by
    have k := congrArg conj ka
    simp only [map_add,map_mul,map_zero,Complex.conj_conj,map_ofNat] at k
    linear_combination k
  have cv : conj v = -(3 * conj Ξ * v) := by
    have k := congrArg conj kb
    simp only [map_add,map_mul,map_zero,Complex.conj_conj,map_ofNat] at k
    linear_combination k
  have real : (v * conj u).im = 0 := by
    have e : v * conj u = conj (v * conj u) := by
      rw [map_mul,Complex.conj_conj,cu,cv]
      ring
    have k := congrArg Complex.im e
    rw [Complex.conj_im] at k
    linarith
  refine ⟨(v * conj u).re / Complex.normSq u,sub_eq_zero.mp (disp_injective ar ?_)⟩
  rw [map_sub,map_smul,← hu,← hv,Complex.real_smul]
  have r : ((v * conj u).re : ℂ) = v * conj u := Complex.ext (by simp) (by simp [real])
  push_cast
  rw [r,Complex.normSq_eq_conj_mul_self]
  field_simp
  ring

end Sites

end

end Max.Hypotheses.PolyMax.Offplane.Triangle

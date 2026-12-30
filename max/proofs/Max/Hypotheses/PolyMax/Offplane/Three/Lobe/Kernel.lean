import Max.Hypotheses.PolyMax.Offplane.Three.Lobe

/-! # The lobe of a triangle: the kernel of the charge map beyond an edge

Three sites s of space, not on one line, with copy p = `Disc.copy s`, and a parameter x of the
far region (`Disc.far p`): λ₀, λ₁ > 0 > λ₂ and power Π < 0. Write z for the point of the copy,
Pᵢ = z − pᵢ, rᵢ = |Pᵢ|, λ for the weights and Ξ = `Disc.map p x`. For a vector a of parameters
let ℓ = `Disc.rate a` and δ = `Triangle.shift s a`, the displacement of the point along a.

The charges are mᵢ = λᵢ rᵢ³ (`Triangle.cube p i`) divided by Π, since the copy has the
distances of the sites (`Disc.dist_copy`). For sites not on one line:

* `Lobe.beyond_near`: near a parameter of the far region the charge map beyond the edge
  (`Triangle.beyond`) is (m₀/m₂, m₁/m₂).
* `Lobe.cube_two_neg`: m₂ < 0 at a parameter of the far region.
* `Lobe.beyond_contDiffAt`, `Lobe.beyond_continuousOn`: the charge map beyond the edge is twice
  continuously differentiable at each parameter of the far region, and continuous on the far
  region.
* `Lobe.kernel_eq`: at a parameter of the far region its derivative kills a exactly when
  δ + 3Ξ conj δ = 0.
* `Lobe.kernel_form`: at a parameter of the far region its derivative kills a exactly when
  Re(δ conj δ') + 3 Re(δ δ' conj Ξ) = 0 for the displacement δ' along every b.
* `Lobe.fderiv_ne_zero`: at a parameter of the far region its derivative is not zero.
* `Lobe.kernel_ker`: for a nonempty lobe its derivative at the loop at ψ kills
  `Triangle.kernel s ψ`.
* `Lobe.beyond_local`: at a parameter of the lobe it is the map of an open partial
  homeomorphism whose source holds the parameter.

Proofs. On the far region Π < 0, so Π cancels from the quotients, and m₂ < 0 since λ₂ < 0
and the point is no site (`Lobe.off`). By the quotient rule the derivative kills a exactly
when the derivative of m along a is a real multiple of m, that is when
Vᵢ = ℓᵢ rᵢ² + 3 λᵢ Re(δ conj Pᵢ) equals μ λᵢ rᵢ² for one real μ. As for the triangle,
Σ Vᵢ / conj Pᵢ = (δ + 3Ξ conj δ)/2 and the real w with Σ wᵢ Pᵢ = 0 are the multiples of λ
(`Triangle.relation`, for sites not on one line); of the conditions of the far region only that
the point is no site is used there. Every complex number is a displacement
(`Triangle.shift_lift`), so a zero derivative would allow δ = 1 and δ = i, giving
3Ξ = −1 and 3Ξ = 1. At the loop Ξ = e^{iψ}/3 and the kernel has displacement i e^{iψ/2}. On
the lobe δ = −3Ξ conj δ with 3|Ξ| < 1 forces δ = 0, so the derivative is injective and the
inverse function theorem applies.
-/

namespace Max.Hypotheses.PolyMax.Offplane.Lobe

open Set Filter Topology Triangle ComplexConjugate
open scoped Real

set_option autoImplicit false
noncomputable section

section Plane

variable {p : Fin 3 → ℂ} {x : ℝ × ℝ}

/-- The point minus site i is p₀ − pᵢ plus the displacement. -/
private theorem sub_eq (i : Fin 3) :
    (fun w => Disc.point p w - p i) = fun w => p 0 - p i + disp p w := by
  funext w
  simp [Disc.point,disp_apply,weights,Disc.rate,Fin.sum_univ_three]
  ring

/-- Each weight is twice continuously differentiable. -/
private theorem smooth_weights (i : Fin 3) : ContDiff ℝ 2 fun w : ℝ × ℝ => weights w i := by
  fin_cases i <;> simp [weights] <;> fun_prop

/-- The point minus a site is twice continuously differentiable. -/
private theorem smooth_sub (i : Fin 3) : ContDiff ℝ 2 fun w => Disc.point p w - p i := by
  rw [sub_eq]
  exact contDiff_const.add (disp p).contDiff

/-- If the point is not site i, then with P = z − pᵢ and δ the displacement along a,
(ℓᵢ |P|² + 3 λᵢ Re(δ conj P)) / conj P is ℓᵢ P + 3/2 λᵢ (δ + (P / conj P) conj δ). -/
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

/-- If the point is no site, Σ (ℓᵢ rᵢ² + 3 λᵢ Re(δ conj Pᵢ)) / conj Pᵢ = (δ + 3Ξ conj δ)/2. -/
private theorem key (hp : ∀ i, Disc.point p x ≠ p i) (a : ℝ × ℝ) :
    ∑ i, ((Disc.rate a i * ‖Disc.point p x - p i‖ ^ 2 +
      3 * weights x i * (disp p a * conj (Disc.point p x - p i)).re : ℝ) : ℂ) /
        conj (Disc.point p x - p i) =
      (disp p a + 3 * Disc.map p x * conj (disp p a)) / 2 := by
  simp only [term (hp _)]
  have hl : ∑ i, (Disc.rate a i : ℂ) * (Disc.point p x - p i) = -disp p a := by
    rw [disp_apply]
    simp [Disc.rate,Fin.sum_univ_three]
    ring
  have hw : ∑ i, (weights x i : ℂ) = 1 := by
    rw [← Complex.ofReal_sum,weights_sum,Complex.ofReal_one]
  simp only [Fin.sum_univ_three,Disc.map] at hl hw ⊢
  linear_combination hl + 3 / 2 * disp p a * hw

/-- For sites not on one line and a point that is no site, ℓᵢ rᵢ² + 3 λᵢ Re(δ conj Pᵢ) =
μ λᵢ rᵢ² for one real μ and all i exactly when δ + 3Ξ conj δ = 0. -/
private theorem alg (line : Disc.area p ≠ 0) (hp : ∀ i, Disc.point p x ≠ p i) (a : ℝ × ℝ) :
    (∃ μ : ℝ, ∀ i, Disc.rate a i * ‖Disc.point p x - p i‖ ^ 2 +
        3 * weights x i * (disp p a * conj (Disc.point p x - p i)).re =
        μ * (weights x i * ‖Disc.point p x - p i‖ ^ 2)) ↔
      disp p a + 3 * Disc.map p x * conj (disp p a) = 0 := by
  have K := key hp a
  have hc (i : Fin 3) : Disc.point p x - p i ≠ 0 := sub_ne_zero.mpr (hp i)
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

/-- If each mᵢ has the derivative Mᵢ at x and m₂(x) ≠ 0, then (m₀/m₂, m₁/m₂) has a derivative G
at x, and G kills a exactly when Mᵢ a = μ mᵢ(x) for one real μ and all i. -/
private theorem quotient {m : Fin 3 → ℝ × ℝ → ℝ} {M : Fin 3 → ℝ × ℝ →L[ℝ] ℝ}
    (hm : ∀ i, HasFDerivAt (m i) (M i) x) (h2 : m 2 x ≠ 0) :
    ∃ G : ℝ × ℝ →L[ℝ] ℝ × ℝ,
      HasFDerivAt (fun w => (m 0 w / m 2 w, m 1 w / m 2 w)) G x ∧
      ∀ a, G a = 0 ↔ ∃ μ : ℝ, ∀ i, M i a = μ * m i x := by
  have hinv := (hasFDerivAt_inv h2).comp x (hm 2)
  have hn (k : Fin 3) := (hm k).fun_mul hinv
  have e : (fun w => (m 0 w / m 2 w, m 1 w / m 2 w)) = fun w =>
      (m 0 w * ((fun x => x⁻¹) ∘ m 2) w, m 1 w * ((fun x => x⁻¹) ∘ m 2) w) := by
    funext w
    simp [div_eq_mul_inv]
  rw [e]
  refine ⟨_,(hn 0).prodMk (hn 1),fun a => ?_⟩
  simp [Prod.ext_iff]
  constructor
  · rintro ⟨h1,h1'⟩
    field_simp at h1 h1'
    refine ⟨M 2 a / m 2 x,fun i => ?_⟩
    rw [div_mul_eq_mul_div,eq_div_iff h2]
    fin_cases i
    · simp only [Fin.zero_eta,Fin.isValue]
      linear_combination h1
    · simp only [Fin.mk_one,Fin.isValue]
      linear_combination h1'
    · simp only [Fin.reduceFinMk,Fin.isValue]
  · rintro ⟨μ,hμ⟩
    simp only [hμ]
    field_simp
    constructor <;> ring

end Plane

variable {s : Fin 3 → Space} {x : ℝ × ℝ}

/-- For sites not on one line, near a parameter of the far region the charge map beyond the
edge is (m₀/m₂, m₁/m₂), with mᵢ = λᵢ rᵢ³ for the copy. -/
theorem beyond_near (line : ¬Collinear ℝ (Set.range s)) (hx : x ∈ Disc.far (Disc.copy s)) :
    beyond s =ᶠ[𝓝 x] fun w => (cube (Disc.copy s) 0 w / cube (Disc.copy s) 2 w,
      cube (Disc.copy s) 1 w / cube (Disc.copy s) 2 w) := by
  filter_upwards [(Disc.far_open (Disc.copy s)).mem_nhds hx] with w hw
  have hP := (power_neg line hw).ne
  have e (i : Fin 3) : charge s w i = cube (Disc.copy s) i w / power s w := by
    rw [charge,cube,Disc.dist_copy line]
  simp only [beyond,e,div_div_div_cancel_right₀ hP]

/-- For sites not on one line, m₂ = λ₂ r₂³ for the copy is negative at a parameter of the far
region. -/
theorem cube_two_neg (line : ¬Collinear ℝ (Set.range s)) (hx : x ∈ Disc.far (Disc.copy s)) :
    cube (Disc.copy s) 2 x < 0 :=
  mul_neg_of_neg_of_pos hx.2.2.1 (pow_pos (norm_pos_iff.mpr (sub_ne_zero.mpr (off line hx 2))) 3)

/-- For sites not on one line, the charge map beyond the edge is twice continuously
differentiable at each parameter of the far region. -/
theorem beyond_contDiffAt (line : ¬Collinear ℝ (Set.range s))
    (hx : x ∈ Disc.far (Disc.copy s)) : ContDiffAt ℝ 2 (beyond s) x := by
  have hc (i : Fin 3) : ContDiffAt ℝ 2 (cube (Disc.copy s) i) x :=
    (smooth_weights i).contDiffAt.mul (((smooth_sub i).contDiffAt.norm ℝ
      (sub_ne_zero.mpr (off line hx i))).pow 3)
  have c2 := (cube_two_neg line hx).ne
  exact (((hc 0).div (hc 2) c2).prodMk ((hc 1).div (hc 2) c2)).congr_of_eventuallyEq
    (beyond_near line hx)

/-- For sites not on one line, the charge map beyond the edge is continuous on the far
region. -/
theorem beyond_continuousOn (line : ¬Collinear ℝ (Set.range s)) :
    ContinuousOn (beyond s) (Disc.far (Disc.copy s)) :=
  fun _ hx => (beyond_contDiffAt line hx).continuousAt.continuousWithinAt

/-- For sites not on one line and a parameter x of the far region, the derivative at x of the
charge map beyond the edge kills a exactly when δ + 3Ξ conj δ = 0, with δ the displacement
along a and Ξ the map to the disc of the copy at x. -/
theorem kernel_eq (line : ¬Collinear ℝ (Set.range s)) (hx : x ∈ Disc.far (Disc.copy s))
    (a : ℝ × ℝ) : fderiv ℝ (beyond s) x a = 0 ↔
      shift s a + 3 * Disc.map (Disc.copy s) x * conj (shift s a) = 0 := by
  have ar := Disc.area_copy line
  have hp := off line hx
  choose M hM hMa using fun i => cube_hasFDerivAt (p := Disc.copy s) x i
  obtain ⟨G,hG,hGa⟩ := quotient hM (cube_two_neg line hx).ne
  rw [(beyond_near line hx).fderiv_eq,hG.fderiv,hGa,shift_eq,← alg ar hp a]
  refine exists_congr fun μ => forall_congr' fun i => ?_
  have r := norm_pos_iff.mpr (sub_ne_zero.mpr (hp i))
  rw [hMa,cube]
  constructor
  · intro h
    refine mul_left_cancel₀ r.ne' ?_
    linear_combination h
  · intro h
    rw [h]
    ring

/-- For sites not on one line and a parameter x of the far region, the derivative at x of the
charge map beyond the edge kills a exactly when Re(δ conj δ') + 3 Re(δ δ' conj Ξ) = 0 for the
displacements δ along a and δ' along every b, with Ξ the map to the disc of the copy at x. -/
theorem kernel_form (line : ¬Collinear ℝ (Set.range s)) (hx : x ∈ Disc.far (Disc.copy s))
    (a : ℝ × ℝ) : fderiv ℝ (beyond s) x a = 0 ↔ ∀ b : ℝ × ℝ, (shift s a * conj (shift s b)).re +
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
    have k := h (lift s (δ + 3 * Ξ * conj δ))
    rw [id,shift_lift line,← Complex.normSq_eq_conj_mul_self,Complex.ofReal_re] at k
    exact Complex.normSq_eq_zero.mp k

/-- For sites not on one line and a parameter x of the far region, the derivative at x of the
charge map beyond the edge is not zero. -/
theorem fderiv_ne_zero (line : ¬Collinear ℝ (Set.range s)) (hx : x ∈ Disc.far (Disc.copy s)) :
    fderiv ℝ (beyond s) x ≠ 0 := by
  intro h
  have k (z : ℂ) : z + 3 * Disc.map (Disc.copy s) x * conj z = 0 := by
    have := (kernel_eq line hx (lift s z)).mp (by simp [h])
    rwa [shift_lift line] at this
  have k1 := k 1
  have kI := k Complex.I
  rw [map_one] at k1
  rw [Complex.conj_I] at kI
  exact mul_ne_zero two_ne_zero Complex.I_ne_zero (by linear_combination Complex.I * k1 + kI)

/-- For sites not on one line and a nonempty lobe, the derivative of the charge map beyond the
edge at the loop at ψ kills the kernel at ψ. -/
theorem kernel_ker (line : ¬Collinear ℝ (Set.range s)) (ne : (Disc.lobe (Disc.copy s)).Nonempty)
    (ψ : ℝ) : fderiv ℝ (beyond s) (Disc.loop (Disc.copy s) ψ) (kernel s ψ) = 0 := by
  rw [kernel_eq line (loop_far line ne ψ),shift_kernel line,map_loop line ne]
  have c : conj (Complex.I * Complex.exp (((ψ / 2 : ℝ) : ℂ) * Complex.I)) =
      -Complex.I * Complex.exp (-(((ψ / 2 : ℝ) : ℂ) * Complex.I)) := by
    rw [map_mul,Complex.conj_I,← Complex.exp_conj,map_mul,Complex.conj_I,Complex.conj_ofReal]
    ring_nf
  have e : Complex.exp (ψ * Complex.I) = Complex.exp (((ψ / 2 : ℝ) : ℂ) * Complex.I) *
      Complex.exp (((ψ / 2 : ℝ) : ℂ) * Complex.I) := by
    rw [← Complex.exp_add]
    congr 1
    push_cast
    ring
  have one : Complex.exp (((ψ / 2 : ℝ) : ℂ) * Complex.I) *
      Complex.exp (-(((ψ / 2 : ℝ) : ℂ) * Complex.I)) = 1 := by
    rw [← Complex.exp_add,add_neg_cancel,Complex.exp_zero]
  rw [c,e]
  generalize Complex.exp (((ψ / 2 : ℝ) : ℂ) * Complex.I) = E at one ⊢
  generalize Complex.exp (-(((ψ / 2 : ℝ) : ℂ) * Complex.I)) = E' at one ⊢
  push_cast
  linear_combination (-Complex.I * E) * one

/-- For sites not on one line and a parameter of the lobe, the charge map beyond the edge is the
map of an open partial homeomorphism whose source holds the parameter. -/
theorem beyond_local (line : ¬Collinear ℝ (Set.range s)) (hx : x ∈ Disc.lobe (Disc.copy s)) :
    ∃ φ : OpenPartialHomeomorph (ℝ × ℝ) (ℝ × ℝ), x ∈ φ.source ∧
      (φ : ℝ × ℝ → ℝ × ℝ) = beyond s := by
  have hd : HasStrictFDerivAt (beyond s) (fderiv ℝ (beyond s) x) x :=
    (beyond_contDiffAt line hx.1).hasStrictFDerivAt (by norm_num)
  have ker : (fderiv ℝ (beyond s) x : ℝ × ℝ →ₗ[ℝ] ℝ × ℝ).ker = ⊥ := by
    refine LinearMap.ker_eq_bot'.mpr fun a ha => shift_eq_zero line ?_
    have k := congrArg norm (eq_neg_of_add_eq_zero_left ((kernel_eq line hx.1 a).mp ha))
    rw [norm_neg,norm_mul,norm_mul,Complex.norm_conj] at k
    norm_num at k
    by_contra h0
    have := norm_pos_iff.mpr h0
    have h3 := hx.2
    nlinarith
  have surj := LinearMap.range_eq_top.mpr
    (LinearMap.injective_iff_surjective.mp (LinearMap.ker_eq_bot.mp ker))
  have hN : HasStrictFDerivAt (beyond s)
      (ContinuousLinearEquiv.ofBijective (fderiv ℝ (beyond s) x) ker surj :
        ℝ × ℝ →L[ℝ] ℝ × ℝ) x := by
    rw [ContinuousLinearEquiv.coe_ofBijective]
    exact hd
  exact ⟨hN.toOpenPartialHomeomorph (beyond s),hN.mem_toOpenPartialHomeomorph_source,
    hN.toOpenPartialHomeomorph_coe⟩

end

end Max.Hypotheses.PolyMax.Offplane.Lobe

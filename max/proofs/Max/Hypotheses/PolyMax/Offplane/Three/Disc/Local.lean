import Max.Hypotheses.PolyMax.Offplane.Three.Disc
import Max.Hypotheses.PolyMax.Offplane.Three.Disc.Core
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.FDeriv
import Mathlib.LinearAlgebra.Complex.FiniteDimensional

/-! # The map of a triangle to the disc is a local homeomorphism

Let the sites p not be on one line and let x have positive weights λ = `weights x`. Write
z = `point p x` and Pᵢ = z − pᵢ. Then

* the point is none of the sites (`away`): if z = pᵢ, the other two differences from pᵢ are
  proportional with a positive ratio, so the area vanishes;
* `map p` has at x the strict derivative `linear p x` (`deriv`), the linear map
  h ↦ Σ ℓᵢ Pᵢ / conj Pᵢ + Σ λᵢ (δ / conj Pᵢ − Pᵢ conj δ / (conj Pᵢ)²), where ℓ = `rate h` is
  the derivative of the weights along h and δ = Σ ℓᵢ pᵢ that of the point;
* this linear map is injective (`linear_injective`), hence bijective since both spaces have
  dimension 2, and `map p` is a local homeomorphism at x (`local`, by the inverse function
  theorem).

Injectivity reduces to `Core.zero`. Suppose L h = 0. Put Π = Σ λᵢ |Pᵢ|², wᵢ = λᵢ|Pᵢ|² / Π,
θᵢ = ℓᵢ / λᵢ and cᵢ = u / Pᵢ for a nonzero u that makes Σ wᵢcᵢ² real (`rot`). With E the mean
for w, E c = 0 since z is the barycentre, E |c|²θ = |u|² Σ ℓᵢ / Π = 0, and the conjugate of
L h is Π² / (u³ conj u) times

  E c²θ · E |c|² − E cθ · E |c|²c + E c̄θ · E c³.

Put a² = E (Re c)² and b² = E (Im c)². Both are positive: if all the cᵢ were imaginary, or all
real, the Pᵢ = u / cᵢ would be real multiples of one number and the area would vanish
(`flat`). Then zᵢ = Re cᵢ / a + i Im cᵢ / b is isotropic for w, cᵢ = a Re zᵢ + i b Im zᵢ and
a² + b² = E |c|² (`normal`), so `Core.zero` gives θ = 0, hence h = 0.
-/

namespace Max.Hypotheses.PolyMax.Offplane.Disc

open ComplexConjugate Triangle

set_option autoImplicit false
noncomputable section

/-- The derivative of the weights along a vector h of parameters: (−h.1 − h.2, h.1, h.2). -/
def rate (h : ℝ × ℝ) : Fin 3 → ℝ :=
  ![-h.1 - h.2, h.1, h.2]

/-- The linear map h ↦ Σ ℓᵢ Pᵢ / conj Pᵢ + Σ λᵢ (δ / conj Pᵢ − Pᵢ conj δ / (conj Pᵢ)²), where
λ = `weights x`, ℓ = `rate h`, Pᵢ = `point p x` − pᵢ and δ = Σ ℓᵢ pᵢ. -/
def linear (p : Fin 3 → ℂ) (x : ℝ × ℝ) : ℝ × ℝ →L[ℝ] ℂ :=
  LinearMap.toContinuousLinearMap
    { toFun := fun h => ∑ i, (rate h i : ℂ) * ((point p x - p i) / conj (point p x - p i)) +
        ∑ i, (weights x i : ℂ) * ((∑ j, (rate h j : ℂ) * p j) / conj (point p x - p i) -
          (point p x - p i) * conj (∑ j, (rate h j : ℂ) * p j) / conj (point p x - p i) ^ 2)
      map_add' := fun h k => by simp [rate,Fin.sum_univ_three]; ring
      map_smul' := fun t h => by simp [rate,Fin.sum_univ_three]; ring }

/-- The value of `linear p x` at h. -/
theorem linear_apply (p : Fin 3 → ℂ) (x h : ℝ × ℝ) : linear p x h =
    ∑ i, (rate h i : ℂ) * ((point p x - p i) / conj (point p x - p i)) +
      ∑ i, (weights x i : ℂ) * ((∑ j, (rate h j : ℂ) * p j) / conj (point p x - p i) -
        (point p x - p i) * conj (∑ j, (rate h j : ℂ) * p j) / conj (point p x - p i) ^ 2) :=
  rfl

/-- For sites not on one line and parameters with positive weights, the point is none of the
sites. -/
theorem away {p : Fin 3 → ℂ} (line : area p ≠ 0) {x : ℝ × ℝ} (hx : x ∈ inside) (i : Fin 3) :
    point p x ≠ p i := by
  intro e
  have h1 : 0 < x.1 := hx 1
  have h2 : 0 < x.2 := hx 2
  have er := congrArg Complex.re e
  have ei := congrArg Complex.im e
  apply line
  have k : ∀ t : ℝ, 0 < t → t * area p = 0 → area p = 0 := fun t ht k =>
    (mul_eq_zero.mp k).resolve_left ht.ne'
  fin_cases i <;> simp [point,weights,Fin.sum_univ_three] at er ei
  · refine k x.2 h2 ?_
    simp only [area,Complex.mul_im,Complex.conj_re,Complex.conj_im,Complex.sub_re,Complex.sub_im]
    linear_combination ((p 1).re - (p 0).re) * ei - ((p 1).im - (p 0).im) * er
  · refine k x.2 h2 ?_
    simp only [area,Complex.mul_im,Complex.conj_re,Complex.conj_im,Complex.sub_re,Complex.sub_im]
    linear_combination ((p 1).re - (p 0).re) * ei - ((p 1).im - (p 0).im) * er
  · refine k x.1 h1 ?_
    simp only [area,Complex.mul_im,Complex.conj_re,Complex.conj_im,Complex.sub_re,Complex.sub_im]
    linear_combination ((p 2).im - (p 0).im) * er - ((p 2).re - (p 0).re) * ei

/-- The derivative of one weight, as a continuous linear map to ℂ. -/
private def rateL (i : Fin 3) : ℝ × ℝ →L[ℝ] ℂ :=
  LinearMap.toContinuousLinearMap
    { toFun := fun h => (rate h i : ℂ)
      map_add' := fun h k => by fin_cases i <;> simp [rate]; ring
      map_smul' := fun t h => by fin_cases i <;> simp [rate]; ring }

/-- Each weight, as a complex number, has the strict derivative `rateL i`. -/
private lemma hasWeight (i : Fin 3) (x : ℝ × ℝ) :
    HasStrictFDerivAt (fun y : ℝ × ℝ => (weights y i : ℂ)) (rateL i) x := by
  have e : (fun y : ℝ × ℝ => (weights y i : ℂ)) = fun y => (weights 0 i : ℂ) + rateL i y := by
    funext y
    fin_cases i <;> simp [rateL,weights,rate]; ring
  rw [e]
  exact (rateL i).hasStrictFDerivAt.const_add _

/-- The point has the strict derivative h ↦ Σ ℓⱼ pⱼ with ℓ = `rate h`. -/
private lemma hasPoint (p : Fin 3 → ℂ) (x : ℝ × ℝ) :
    HasStrictFDerivAt (point p) (∑ j, p j • rateL j) x :=
  HasStrictFDerivAt.fun_sum (u := Finset.univ) fun j _ => (hasWeight j x).mul_const (p j)

/-- If the point is none of the sites, `map p` has the strict derivative `linear p x` at x. -/
theorem deriv {p : Fin 3 → ℂ} {x : ℝ × ℝ} (hP : ∀ i, point p x ≠ p i) :
    HasStrictFDerivAt (map p) (linear p x) x := by
  have hne : ∀ i, conj (point p x - p i) ≠ 0 := fun i =>
    (map_ne_zero _).mpr (sub_ne_zero.mpr (hP i))
  have term := fun i : Fin 3 => (hasWeight i x).fun_mul (((hasPoint p x).sub_const (p i)).fun_mul
    ((hasStrictFDerivAt_inv' (𝕜 := ℝ) (hne i)).comp x
      (Complex.conjCLE.hasStrictFDerivAt.comp x ((hasPoint p x).sub_const (p i)))))
  have hsum := HasStrictFDerivAt.fun_sum (u := Finset.univ) fun i _ => term i
  have e : map p = fun y => ∑ i, (weights y i : ℂ) *
      ((point p y - p i) * (Inv.inv ∘ (Complex.conjCLE ∘ fun y => point p y - p i)) y) := by
    funext y
    simp [map,div_eq_mul_inv]
  rw [e]
  refine hsum.congr_fderiv (ContinuousLinearMap.ext fun h => ?_)
  have k : ∀ i, conj (point p x) - conj (p i) ≠ 0 := fun i => by
    rw [← map_sub]
    exact hne i
  have k0 := k 0
  have k1 := k 1
  have k2 := k 2
  simp [linear,rateL,Fin.sum_univ_three]
  field_simp
  ring

/-- For sites not on one line, `map p` is continuous at parameters with positive weights. -/
theorem continuousAt {p : Fin 3 → ℂ} (line : area p ≠ 0) {x : ℝ × ℝ} (hx : x ∈ inside) :
    ContinuousAt (map p) x :=
  (deriv (away line hx)).continuousAt

/-- Some nonzero u makes u² S real. -/
private lemma rot (S : ℂ) : ∃ u : ℂ, u ≠ 0 ∧ (u ^ 2 * S).im = 0 := by
  by_cases h : conj S + (‖S‖ : ℂ) = 0
  · refine ⟨Complex.I,Complex.I_ne_zero,?_⟩
    have k := congrArg Complex.im h
    simp at k
    simp [k]
  · refine ⟨conj S + (‖S‖ : ℂ),h,?_⟩
    have n : ‖S‖ ^ 2 = S.re ^ 2 + S.im ^ 2 := by
      rw [Complex.sq_norm,Complex.normSq_apply]
      ring
    simp [pow_two,Complex.mul_im,Complex.mul_re]
    linear_combination S.im * n

/-- Differences of multiples of u by three numbers, all imaginary or all real, have a real
product after conjugating one. -/
private lemma flat (u : ℂ) {q : Fin 3 → ℂ} (h : (∀ i, (q i).re = 0) ∨ ∀ i, (q i).im = 0) :
    (conj (u * q 0 - u * q 1) * (u * q 0 - u * q 2)).im = 0 := by
  rcases h with h | h <;> simp [Complex.mul_re,Complex.mul_im,h] <;> ring

/-- If Σ wᵢ fᵢ² = 0 for positive weights w, every fᵢ is 0. -/
private lemma vanish {w f : Fin 3 → ℝ} (pos : ∀ i, 0 < w i) (h : ∑ i, w i * f i ^ 2 = 0)
    (i : Fin 3) : f i = 0 := by
  have k := (Finset.sum_eq_zero_iff_of_nonneg fun j _ =>
    mul_nonneg (pos j).le (sq_nonneg (f j))).mp h i (Finset.mem_univ _)
  exact pow_eq_zero_iff (n := 2) two_ne_zero |>.mp ((mul_eq_zero.mp k).resolve_left (pos i).ne')

/-- Let w be positive of sum 1 and let c have mean 0, a real mean square and positive
E (Re c)² and E (Im c)² for w. Then there are a, b > 0 with a² + b² = E |c|² and z with an
isotropic law for w such that cᵢ = a Re zᵢ + i b Im zᵢ. -/
private lemma normal {w : Fin 3 → ℝ} {c : Fin 3 → ℂ} (pos : ∀ i, 0 < w i) (one : ∑ i, w i = 1)
    (mean : ∑ i, (w i : ℂ) * c i = 0) (square : (∑ i, (w i : ℂ) * c i ^ 2).im = 0)
    (ra : 0 < ∑ i, w i * (c i).re ^ 2) (ib : 0 < ∑ i, w i * (c i).im ^ 2) :
    ∃ a b : ℝ, 0 < a ∧ 0 < b ∧ a ^ 2 + b ^ 2 = ∑ i, w i * ‖c i‖ ^ 2 ∧
      ∃ z : Fin 3 → ℂ, Moment.Isotropic w z ∧
        ∀ i, c i = ((a * (z i).re : ℝ) : ℂ) + ((b * (z i).im : ℝ) : ℂ) * Complex.I := by
  have m1 := congrArg Complex.re mean
  have m2 := congrArg Complex.im mean
  simp only [Complex.re_sum,Complex.im_sum,Complex.re_ofReal_mul,Complex.im_ofReal_mul,
    Complex.zero_re,Complex.zero_im] at m1 m2
  simp only [Complex.im_sum,Complex.im_ofReal_mul] at square
  simp only [pow_two,Complex.mul_im] at square
  obtain ⟨A,hA⟩ : ∃ A, ∑ i, w i * (c i).re ^ 2 = A := ⟨_,rfl⟩
  obtain ⟨B,hB⟩ : ∃ B, ∑ i, w i * (c i).im ^ 2 = B := ⟨_,rfl⟩
  rw [hA] at ra
  rw [hB] at ib
  obtain ⟨a,ha,ha2⟩ : ∃ a : ℝ, 0 < a ∧ a ^ 2 = A := ⟨√A,Real.sqrt_pos.mpr ra,Real.sq_sqrt ra.le⟩
  obtain ⟨b,hb,hb2⟩ : ∃ b : ℝ, 0 < b ∧ b ^ 2 = B := ⟨√B,Real.sqrt_pos.mpr ib,Real.sq_sqrt ib.le⟩
  refine ⟨a,b,ha,hb,?_,fun i => ⟨(c i).re / a,(c i).im / b⟩,⟨pos,one,?_,?_,?_⟩,fun i => ?_⟩
  · rw [ha2,hb2,← hA,← hB,← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Complex.sq_norm,Complex.normSq_apply]
    ring
  · apply Complex.ext <;> simp only [Complex.re_sum,Complex.im_sum,Complex.re_ofReal_mul,
      Complex.im_ofReal_mul,Complex.zero_re,Complex.zero_im,mul_div_assoc']
    · rw [← Finset.sum_div,m1,zero_div]
    · rw [← Finset.sum_div,m2,zero_div]
  · apply Complex.ext <;> simp only [Complex.re_sum,Complex.im_sum,Complex.re_ofReal_mul,
      Complex.im_ofReal_mul,Complex.zero_re,Complex.zero_im] <;>
      simp only [pow_two,Complex.mul_re,Complex.mul_im]
    · simp only [Fin.sum_univ_three] at hA hB ⊢
      field_simp
      linear_combination b ^ 2 * hA - a ^ 2 * hB - b ^ 2 * ha2 + a ^ 2 * hb2
    · simp only [Fin.sum_univ_three] at square ⊢
      field_simp
      linear_combination square
  · simp only [Complex.sq_norm,Complex.normSq_apply]
    simp only [Fin.sum_univ_three] at hA hB ⊢
    field_simp
    linear_combination b ^ 2 * hA + a ^ 2 * hB - b ^ 2 * ha2 - a ^ 2 * hb2
  · rw [mul_div_cancel₀ _ ha.ne',mul_div_cancel₀ _ hb.ne']
    exact (Complex.re_add_im (c i)).symm

/-- The algebraic content of injectivity. Let λ be positive of sum 1, P nonzero with
Σ λᵢ Pᵢ = 0 and conj(P₀ − P₁)(P₀ − P₂) not real, and ℓ real of sum 0 with
Σ ℓᵢ Pᵢ / conj Pᵢ + Σ λᵢ (δ / conj Pᵢ − Pᵢ conj δ / (conj Pᵢ)²) = 0, where δ = −Σ ℓⱼ Pⱼ.
Then ℓ = 0. -/
private lemma kernel {lam ℓ : Fin 3 → ℝ} {P : Fin 3 → ℂ} (pos : ∀ i, 0 < lam i)
    (one : ∑ i, lam i = 1) (hP : ∀ i, P i ≠ 0) (cen : ∑ i, (lam i : ℂ) * P i = 0)
    (line : (conj (P 0 - P 1) * (P 0 - P 2)).im ≠ 0) (sum : ∑ i, ℓ i = 0)
    (hL : ∑ i, (ℓ i : ℂ) * (P i / conj (P i)) + ∑ i, (lam i : ℂ) *
      (-(∑ j, (ℓ j : ℂ) * P j) / conj (P i) -
        P i * conj (-(∑ j, (ℓ j : ℂ) * P j)) / conj (P i) ^ 2) = 0) :
    ℓ = 0 := by
  have hn : ∀ i, 0 < ‖P i‖ := fun i => norm_pos_iff.mpr (hP i)
  have hl : ∀ i, (lam i : ℂ) ≠ 0 := fun i => Complex.ofReal_ne_zero.mpr (pos i).ne'
  have hc' : ∀ i, conj (P i) ≠ 0 := fun i => (map_ne_zero _).mpr (hP i)
  obtain ⟨Q,hQ⟩ : ∃ Q, ∑ i, lam i * ‖P i‖ ^ 2 = Q := ⟨_,rfl⟩
  have Qpos : 0 < Q := hQ ▸ Finset.sum_pos (fun i _ => mul_pos (pos i) (pow_pos (hn i) 2))
    Finset.univ_nonempty
  have Q0 : (Q : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Qpos.ne'
  obtain ⟨u,hu,hS⟩ := rot (∑ i, (lam i : ℂ) * (conj (P i) / P i))
  obtain ⟨c,hc⟩ : ∃ c : Fin 3 → ℂ, ∀ i, c i = u / P i := ⟨_,fun i => rfl⟩
  obtain ⟨w,hw⟩ : ∃ w : Fin 3 → ℝ, ∀ i, w i = lam i * ‖P i‖ ^ 2 / Q := ⟨_,fun i => rfl⟩
  obtain ⟨θ,hθ⟩ : ∃ θ : Fin 3 → ℝ, ∀ i, θ i = ℓ i / lam i := ⟨_,fun i => rfl⟩
  have wc : ∀ i, (w i : ℂ) = lam i * (P i * conj (P i)) / Q := fun i => by
    rw [hw i,Complex.mul_conj']
    push_cast
    ring
  have wpos : ∀ i, 0 < w i := fun i => by
    rw [hw i]
    exact div_pos (mul_pos (pos i) (pow_pos (hn i) 2)) Qpos
  have wone : ∑ i, w i = 1 := by
    simp only [hw,← Finset.sum_div,hQ]
    exact div_self Qpos.ne'
  have mean : ∑ i, (w i : ℂ) * c i = 0 := by
    have t : ∀ i, (w i : ℂ) * c i = u / Q * ((lam i : ℂ) * conj (P i)) := fun i => by
      rw [wc,hc]
      field_simp [hP i]
    have k := congrArg conj cen
    simp only [map_sum,map_mul,Complex.conj_ofReal,map_zero] at k
    simp only [t,← Finset.mul_sum,k,mul_zero]
  have square : (∑ i, (w i : ℂ) * c i ^ 2).im = 0 := by
    have t : ∀ i, (w i : ℂ) * c i ^ 2 = u ^ 2 * ((lam i : ℂ) * (conj (P i) / P i)) / Q :=
      fun i => by
        rw [wc,hc]
        field_simp [hP i]
    simp only [t,← Finset.sum_div,← Finset.mul_sum,Complex.div_ofReal_im,hS,zero_div]
  -- If all the cᵢ were imaginary, or all real, the area would vanish.
  have hPc : ∀ i, P i = u * (c i)⁻¹ := fun i => by
    rw [hc i]
    field_simp
  have nonneg : ∀ f : Fin 3 → ℝ, 0 ≤ ∑ i, w i * f i ^ 2 := fun f =>
    Finset.sum_nonneg fun i _ => mul_nonneg (wpos i).le (sq_nonneg _)
  have ra : 0 < ∑ i, w i * (c i).re ^ 2 := by
    refine (nonneg _).lt_of_ne fun h => line ?_
    have v := vanish wpos h.symm
    rw [hPc 0,hPc 1,hPc 2]
    exact flat u (q := fun i => (c i)⁻¹) (Or.inl fun i => by rw [Complex.inv_re,v i,zero_div])
  have ib : 0 < ∑ i, w i * (c i).im ^ 2 := by
    refine (nonneg _).lt_of_ne fun h => line ?_
    have v := vanish wpos h.symm
    rw [hPc 0,hPc 1,hPc 2]
    exact flat u (q := fun i => (c i)⁻¹)
      (Or.inr fun i => by rw [Complex.inv_im,v i,neg_zero,zero_div])
  obtain ⟨a,b,ha,hb,hab,z,iso,hcz⟩ := normal wpos wone mean square ra ib
  -- The two remaining hypotheses of `Core.zero`.
  have bal : ∑ i, w i * ‖c i‖ ^ 2 * θ i = 0 := by
    have t : ∀ i, w i * ‖c i‖ ^ 2 * θ i = ‖u‖ ^ 2 / Q * ℓ i := fun i => by
      rw [hw i,hc i,hθ i,norm_div]
      have := (hn i).ne'
      have := (pos i).ne'
      field_simp
    simp only [t,← Finset.mul_sum,sum,mul_zero]
  have T6 : ((a : ℂ) ^ 2 + (b : ℂ) ^ 2) = u * conj u / Q := by
    have t : ∀ i, w i * ‖c i‖ ^ 2 = ‖u‖ ^ 2 / Q * lam i := fun i => by
      rw [hw i,hc i,norm_div]
      have := (hn i).ne'
      field_simp
    have e : a ^ 2 + b ^ 2 = ‖u‖ ^ 2 / Q := by
      simp only [hab,t,← Finset.mul_sum,one,mul_one]
    rw [Complex.mul_conj']
    exact_mod_cast e
  have crit : ∑ i, (w i : ℂ) * c i ^ 2 * θ i * (a ^ 2 + b ^ 2) =
      (∑ i, (w i : ℂ) * c i * θ i) * (∑ i, (w i : ℂ) * ((‖c i‖ : ℂ) ^ 2 * c i)) -
      (∑ i, (w i : ℂ) * conj (c i) * θ i) * (∑ i, (w i : ℂ) * c i ^ 3) := by
    have T1 : ∀ i, (w i : ℂ) * c i ^ 2 * θ i = u ^ 2 / Q * (ℓ i * (conj (P i) / P i)) :=
      fun i => by
        rw [wc,hc,hθ]
        push_cast
        field_simp [hP i,hl i]
    have T2 : ∀ i, (w i : ℂ) * c i * θ i = u / Q * (ℓ i * conj (P i)) := fun i => by
      rw [wc,hc,hθ]
      push_cast
      field_simp [hP i,hl i]
    have T3 : ∀ i, (w i : ℂ) * ((‖c i‖ : ℂ) ^ 2 * c i) = u ^ 2 * conj u / Q * (lam i / P i) :=
      fun i => by
        rw [← Complex.mul_conj',wc,hc,map_div₀]
        field_simp [hP i,hc' i]
    have T4 : ∀ i, (w i : ℂ) * conj (c i) * θ i = conj u / Q * (ℓ i * P i) := fun i => by
      rw [wc,hc,hθ,map_div₀]
      push_cast
      field_simp [hP i,hc' i,hl i]
    have T5 : ∀ i, (w i : ℂ) * c i ^ 3 = u ^ 3 / Q * (lam i * conj (P i) / P i ^ 2) :=
      fun i => by
        rw [wc,hc]
        field_simp [hP i]
    rw [← Finset.sum_mul,T6]
    simp only [T1,T2,T3,T4,T5,← Finset.mul_sum]
    have k := congrArg conj hL
    simp only [map_add,map_sub,map_neg,map_mul,map_div₀,map_pow,map_sum,Complex.conj_conj,
      Complex.conj_ofReal,map_zero] at k
    simp only [Fin.sum_univ_three] at k ⊢
    linear_combination u ^ 3 * conj u / Q ^ 2 * k
  have z0 := Core.zero iso ha hb hcz θ bal crit
  funext i
  have k := congrFun z0 i
  rw [hθ i,Pi.zero_apply,div_eq_zero_iff] at k
  exact k.resolve_right (pos i).ne'

/-- For sites not on one line and parameters with positive weights, `linear p x` is
injective. -/
theorem linear_injective {p : Fin 3 → ℂ} (line : area p ≠ 0) {x : ℝ × ℝ} (hx : x ∈ inside) :
    Function.Injective (linear p x) := by
  refine (injective_iff_map_eq_zero (linear p x)).mpr fun h hh => ?_
  rw [linear_apply] at hh
  have hδ : ∑ j, (rate h j : ℂ) * p j = -∑ j, (rate h j : ℂ) * (point p x - p j) := by
    simp [rate,Fin.sum_univ_three]
    ring
  rw [hδ] at hh
  have k := kernel (lam := weights x) (ℓ := rate h) (P := fun i => point p x - p i) hx
    (weights_sum x) (fun i => sub_ne_zero.mpr (away line hx i)) (point_sub p x)
    (by
      rw [show point p x - p 0 - (point p x - p 1) = p 1 - p 0 by ring,
        show point p x - p 0 - (point p x - p 2) = p 2 - p 0 by ring]
      exact line)
    (by simp [rate,Fin.sum_univ_three]; ring) hh
  exact Prod.ext (by simpa [rate] using congrFun k 1) (by simpa [rate] using congrFun k 2)

/-- For sites not on one line and parameters x with positive weights, `map p` is a local
homeomorphism at x: some open partial homeomorphism of the plane of parameters to ℂ with x in
its source agrees with `map p`. -/
theorem «local» {p : Fin 3 → ℂ} (line : area p ≠ 0) {x : ℝ × ℝ} (hx : x ∈ inside) :
    ∃ φ : OpenPartialHomeomorph (ℝ × ℝ) ℂ, x ∈ φ.source ∧ (φ : ℝ × ℝ → ℂ) = map p := by
  have inj := linear_injective line hx
  have surj : Function.Surjective (linear p x) :=
    (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
      (f := (linear p x : ℝ × ℝ →ₗ[ℝ] ℂ)) (by simp [Complex.finrank_real_complex])).mp inj
  let e : (ℝ × ℝ) ≃L[ℝ] ℂ :=
    (LinearEquiv.ofBijective (linear p x : ℝ × ℝ →ₗ[ℝ] ℂ) ⟨inj,surj⟩).toContinuousLinearEquiv
  have d : HasStrictFDerivAt (map p) (e : ℝ × ℝ →L[ℝ] ℂ) x :=
    (deriv (away line hx)).congr_fderiv (ContinuousLinearMap.ext fun _ => rfl)
  exact ⟨d.toOpenPartialHomeomorph (map p),d.mem_toOpenPartialHomeomorph_source,
    d.toOpenPartialHomeomorph_coe⟩

end

end Max.Hypotheses.PolyMax.Offplane.Disc

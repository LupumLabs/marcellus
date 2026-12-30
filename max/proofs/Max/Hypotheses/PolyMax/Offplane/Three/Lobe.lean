import Max.Hypotheses.PolyMax.Offplane.Three.Triangle.Beyond
import Max.Hypotheses.PolyMax.Offplane.Three.Triangle.Frame
import Max.Hypotheses.PolyMax.Offplane.Three.Triangle.Turn
import Max.Hypotheses.PolyMax.Offplane.Three.Disc.Loop
import Max.Hypotheses.PolyMax.Offplane.Three.Moment.Anti

/-! # The lobe of a triangle: the frame at the loop

Three sites s of space, not on one line, with copy p = `Disc.copy s` in the complex plane.
Write Ξ for the map to the disc of p (`Disc.map`), λ for the weights, Pᵢ for the point of p
minus site i, rᵢ = |Pᵢ| and Π for the power of the point (`Triangle.power`). The far region
(`Disc.far p`) holds the parameters with λ₀ > 0, λ₁ > 0, λ₂ < 0 and Π < 0; the lobe
(`Disc.lobe p`) is its part with ‖Ξ‖ < 1/3. For a nonempty lobe the loop ψ ↦ `Disc.loop p ψ`
runs through the frontier of the lobe, with Ξ = e^{iψ}/3 at the loop.

`Lobe.frame s x ψ` is the family of the numbers √(−Π) e^{iψ/2} / Pᵢ. `Lobe.moment s x ψ j k`
is E XʲYᵏ, for the mean E with the weights `Triangle.law s x` (the numbers λᵢ rᵢ²/Π) and X, Y
the real and imaginary parts of the frame. `Lobe.delta s x ψ` is
(5m₂₁ − 2m₀₃)(6m₂₁ − 4m₀₃) − (6m₁₂ − m₃₀)(2m₃₀ − 8m₁₂) in these moments. For real charges e and
G the field of e (`Triangle.field`) at the loop at ψ, `Lobe.tilt s e ψ` is
Re(conj G · i e^{iψ/2}) and `Lobe.cotilt s e ψ` is Re(conj G · e^{iψ/2}). `Lobe.inverse s` is the
inverse of Ξ on the closure of the lobe, chosen by `Function.invFunOn`.

For sites not on one line:

* `Lobe.off`, `Lobe.power_neg`: at a parameter of the far region the point is no site and
  Π < 0.
* `Lobe.law_mean`, `Lobe.law_size`, `Lobe.law_square`: at a parameter whose point is no site
  (no condition on the sites) and whose power is not zero, E (1/P) = 0, E |1/P|² = 1/Π and
  E (1/P)² = conj Ξ / Π.
* `Lobe.anti_law`: at a parameter of the far region where Ξ = e^{iψ}/3, the law and the frame
  are a signed law at a fold (`Moment.Anti`): weights 0 and 1 negative, of sum 1, mean 0,
  second moment −1/3 and mean squared modulus −1.
* `Lobe.loop_far`, `Lobe.map_loop`, `Lobe.anti_loop`: for a nonempty lobe the loop at ψ lies
  in the far region, Ξ = e^{iψ}/3 there, and the law and the frame there are a signed law at
  a fold.
* `Lobe.margin_contDiffAt`, `Lobe.margin_fderiv`: at a parameter of the far region the margin
  1/9 − ‖Ξ‖² (`Triangle.margin`) is twice continuously differentiable, and its derivative
  along h is −2 Re(conj Ξ · dΞ(h)), with dΞ = `Disc.linear`.

Proof of `anti_law`. The weights λᵢrᵢ²/Π have the signs of λᵢ/Π, that is (−, −, +), and sum
1. With v = √(−Π) e^{iψ/2}, |v|² = −Π and v² = −Π e^{iψ}, so the moments of the frame v/P are
v · 0, |v|²/Π = −1 and v² conj Ξ / Π = −1/3.
-/

namespace Max.Hypotheses.PolyMax.Offplane.Lobe

open Triangle ComplexConjugate

set_option autoImplicit false
noncomputable section

variable {s : Fin 3 → Space} {x : ℝ × ℝ}

/-- The numbers √(−Π) e^{iψ/2} / P, with Π the power of the point and P the point of the copy
minus a site. -/
def frame (s : Fin 3 → Space) (x : ℝ × ℝ) (ψ : ℝ) (i : Fin 3) : ℂ :=
  (Real.sqrt (-power s x) : ℂ) * Complex.exp (((ψ / 2 : ℝ) : ℂ) * Complex.I) /
    (Disc.point (Disc.copy s) x - Disc.copy s i)

/-- The mean of Xʲ Yᵏ for the law of the point, where X and Y are the real and imaginary parts
of `frame s x ψ`. -/
def moment (s : Fin 3 → Space) (x : ℝ × ℝ) (ψ : ℝ) (j k : ℕ) : ℝ :=
  Moment.mom (law s x) (frame s x ψ) j k

/-- (5m₂₁ − 2m₀₃)(6m₂₁ − 4m₀₃) − (6m₁₂ − m₃₀)(2m₃₀ − 8m₁₂), with mⱼₖ = `moment s x ψ j k`. -/
def delta (s : Fin 3 → Space) (x : ℝ × ℝ) (ψ : ℝ) : ℝ :=
  (5 * moment s x ψ 2 1 - 2 * moment s x ψ 0 3) *
      (6 * moment s x ψ 2 1 - 4 * moment s x ψ 0 3) -
    (6 * moment s x ψ 1 2 - moment s x ψ 3 0) * (2 * moment s x ψ 3 0 - 8 * moment s x ψ 1 2)

/-- The inverse of the map to the disc on the closure of the lobe of the copy, chosen by
`Function.invFunOn`. -/
def inverse (s : Fin 3 → Space) : ℂ → ℝ × ℝ :=
  Function.invFunOn (Disc.map (Disc.copy s)) (closure (Disc.lobe (Disc.copy s)))

/-- Re(conj G · i e^{iψ/2}), G the field of e at the loop at ψ. -/
def tilt (s : Fin 3 → Space) (e : Fin 3 → ℝ) (ψ : ℝ) : ℝ :=
  (conj (field s e (Disc.loop (Disc.copy s) ψ)) *
    (Complex.I * Complex.exp (((ψ / 2 : ℝ) : ℂ) * Complex.I))).re

/-- Re(conj G · e^{iψ/2}), G the field of e at the loop at ψ. -/
def cotilt (s : Fin 3 → Space) (e : Fin 3 → ℝ) (ψ : ℝ) : ℝ :=
  (conj (field s e (Disc.loop (Disc.copy s) ψ)) *
    Complex.exp (((ψ / 2 : ℝ) : ℂ) * Complex.I)).re

/-- For sites not on one line, at a parameter of the far region the point of the copy is no
site of the copy. -/
theorem off (line : ¬Collinear ℝ (Set.range s)) (hx : x ∈ Disc.far (Disc.copy s)) (i : Fin 3) :
    Disc.point (Disc.copy s) x ≠ Disc.copy s i :=
  Disc.off_of_ne (Disc.area_copy line) (fun j => by
    fin_cases j
    exacts [hx.1.ne',hx.2.1.ne',hx.2.2.1.ne]) i

/-- For sites not on one line, the power is negative at a parameter of the far region. -/
theorem power_neg (line : ¬Collinear ℝ (Set.range s)) (hx : x ∈ Disc.far (Disc.copy s)) :
    power s x < 0 := by
  rw [Disc.power_copy_eq line]
  exact hx.2.2.2

/-- One term of the law over P is λ conj P / Π. -/
private lemma term
    (hp : ∀ i, Disc.point (Disc.copy s) x ≠ Disc.copy s i) (hP : power s x ≠ 0) (i : Fin 3) :
    (law s x i : ℂ) / (Disc.point (Disc.copy s) x - Disc.copy s i) =
      (weights x i : ℂ) * conj (Disc.point (Disc.copy s) x - Disc.copy s i) / power s x := by
  have h : Disc.point (Disc.copy s) x - Disc.copy s i ≠ 0 := sub_ne_zero.mpr (hp i)
  have hQ : (power s x : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hP
  rw [law]
  push_cast
  rw [← Complex.mul_conj']
  field_simp

/-- At a parameter whose point is no site and whose power is not zero, the mean of 1/P for the law
is 0. -/
theorem law_mean
    (hp : ∀ i, Disc.point (Disc.copy s) x ≠ Disc.copy s i) (hP : power s x ≠ 0) :
    ∑ i, (law s x i : ℂ) / (Disc.point (Disc.copy s) x - Disc.copy s i) = 0 := by
  simp only [term hp hP,← Finset.sum_div]
  have k := congrArg conj (Disc.point_sub (Disc.copy s) x)
  simp only [map_sum,map_mul,Complex.conj_ofReal,map_zero] at k
  rw [k,zero_div]

/-- At a parameter whose point is no site and whose power is not zero, the mean of 1/|P|² for the
law is the inverse of the power. -/
theorem law_size
    (hp : ∀ i, Disc.point (Disc.copy s) x ≠ Disc.copy s i) (hP : power s x ≠ 0) :
    ∑ i, law s x i / ‖Disc.point (Disc.copy s) x - Disc.copy s i‖ ^ 2 = 1 / power s x := by
  have e (i : Fin 3) : law s x i / ‖Disc.point (Disc.copy s) x - Disc.copy s i‖ ^ 2 =
      weights x i / power s x := by
    have hn : ‖Disc.point (Disc.copy s) x - Disc.copy s i‖ ≠ 0 :=
      norm_ne_zero_iff.mpr (sub_ne_zero.mpr (hp i))
    rw [law]
    field_simp
  simp only [e,← Finset.sum_div,weights_sum]

/-- At a parameter whose point is no site and whose power is not zero, the mean of 1/P² for the law
is the conjugate of the map to the disc divided by the power. -/
theorem law_square
    (hp : ∀ i, Disc.point (Disc.copy s) x ≠ Disc.copy s i) (hP : power s x ≠ 0) :
    ∑ i, (law s x i : ℂ) / (Disc.point (Disc.copy s) x - Disc.copy s i) ^ 2 =
      conj (Disc.map (Disc.copy s) x) / power s x := by
  have e (i : Fin 3) : (law s x i : ℂ) / (Disc.point (Disc.copy s) x - Disc.copy s i) ^ 2 =
      conj ((weights x i : ℂ) * ((Disc.point (Disc.copy s) x - Disc.copy s i) /
        conj (Disc.point (Disc.copy s) x - Disc.copy s i))) / power s x := by
    have h : Disc.point (Disc.copy s) x - Disc.copy s i ≠ 0 := sub_ne_zero.mpr (hp i)
    rw [pow_two,← div_div,term hp hP,map_mul,map_div₀,Complex.conj_conj,
      Complex.conj_ofReal]
    field_simp
  simp only [e,← Finset.sum_div,← map_sum]
  rfl

/-- For sites not on one line, at a parameter of the far region where the map to the disc is
e^{iψ}/3, the law and the frame are a signed law at a fold: weights 0 and 1 negative, of sum 1,
mean 0, second moment −1/3 and mean squared modulus −1. -/
theorem anti_law (line : ¬Collinear ℝ (Set.range s)) (hx : x ∈ Disc.far (Disc.copy s))
    {ψ : ℝ}
    (hΞ : Disc.map (Disc.copy s) x = ((1 / 3 : ℝ) : ℂ) * Complex.exp (ψ * Complex.I)) :
    Moment.Anti (law s x) (frame s x ψ) := by
  have hp := off line hx
  have hQ := power_neg line hx
  have hQ0 : power s x ≠ 0 := hQ.ne
  obtain ⟨v,hv⟩ : ∃ v : ℂ,
      v = (Real.sqrt (-power s x) : ℂ) * Complex.exp (((ψ / 2 : ℝ) : ℂ) * Complex.I) :=
    ⟨_,rfl⟩
  have fr (i : Fin 3) : frame s x ψ i = v / (Disc.point (Disc.copy s) x - Disc.copy s i) := by
    rw [frame,hv]
  have v2 : v ^ 2 = -(power s x : ℂ) * Complex.exp (ψ * Complex.I) := by
    rw [hv,mul_pow,← Complex.ofReal_pow,Real.sq_sqrt (by linarith),← Complex.exp_nat_mul]
    push_cast
    congr 2
    ring
  have vn : ‖v‖ ^ 2 = -power s x := by
    rw [hv,norm_mul,Complex.norm_real,Complex.norm_exp_ofReal_mul_I,mul_one,Real.norm_eq_abs,
      abs_of_nonneg (Real.sqrt_nonneg _),Real.sq_sqrt (by linarith)]
  have r (i : Fin 3) : 0 < ‖Disc.point (Disc.copy s) x - Disc.copy s i‖ ^ 2 :=
    pow_pos (norm_pos_iff.mpr (sub_ne_zero.mpr (hp i))) 2
  refine ⟨div_neg_of_pos_of_neg (mul_pos hx.1 (r 0)) hQ,
    div_neg_of_pos_of_neg (mul_pos hx.2.1 (r 1)) hQ,?_,?_,?_,?_⟩
  · simp only [law,← Finset.sum_div,← Disc.power_copy line]
    exact div_self hQ0
  · have e (i : Fin 3) : (law s x i : ℂ) * frame s x ψ i =
        v * ((law s x i : ℂ) / (Disc.point (Disc.copy s) x - Disc.copy s i)) := by
      rw [fr]
      ring
    simp only [e,← Finset.mul_sum,law_mean hp hQ0,mul_zero]
  · have e (i : Fin 3) : (law s x i : ℂ) * frame s x ψ i ^ 2 =
        v ^ 2 * ((law s x i : ℂ) / (Disc.point (Disc.copy s) x - Disc.copy s i) ^ 2) := by
      rw [fr,div_pow]
      ring
    have one : Complex.exp (ψ * Complex.I) * Complex.exp (ψ * -Complex.I) = 1 := by
      rw [← Complex.exp_add,mul_neg,add_neg_cancel,Complex.exp_zero]
    have hQ' : (power s x : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hQ0
    simp only [e,← Finset.mul_sum,law_square hp hQ0]
    rw [v2,hΞ,map_mul,Complex.conj_ofReal,← Complex.exp_conj,map_mul,Complex.conj_ofReal,
      Complex.conj_I]
    have r : -(power s x : ℂ) * Complex.exp (ψ * Complex.I) *
        (((1 / 3 : ℝ) : ℂ) * Complex.exp (ψ * -Complex.I) / power s x) =
        -(((1 / 3 : ℝ) : ℂ) * (Complex.exp (ψ * Complex.I) * Complex.exp (ψ * -Complex.I))) := by
      field_simp
    rw [r,one]
    push_cast
    ring
  · have e (i : Fin 3) : law s x i * ‖frame s x ψ i‖ ^ 2 =
        ‖v‖ ^ 2 * (law s x i / ‖Disc.point (Disc.copy s) x - Disc.copy s i‖ ^ 2) := by
      rw [fr,norm_div,div_pow]
      ring
    simp only [e,← Finset.mul_sum,law_size hp hQ0]
    rw [vn]
    field_simp

/-- For sites not on one line and a nonempty lobe, the loop at ψ lies in the far region. -/
theorem loop_far (line : ¬Collinear ℝ (Set.range s)) (ne : (Disc.lobe (Disc.copy s)).Nonempty)
    (ψ : ℝ) : Disc.loop (Disc.copy s) ψ ∈ Disc.far (Disc.copy s) :=
  (Disc.loop_mem (Disc.area_copy line) ne ψ).1

/-- For sites not on one line and a nonempty lobe, the map to the disc is e^{iψ}/3 at the loop
at ψ. -/
theorem map_loop (line : ¬Collinear ℝ (Set.range s)) (ne : (Disc.lobe (Disc.copy s)).Nonempty)
    (ψ : ℝ) : Disc.map (Disc.copy s) (Disc.loop (Disc.copy s) ψ) =
      ((1 / 3 : ℝ) : ℂ) * Complex.exp (ψ * Complex.I) := by
  rw [Disc.map_loop (Disc.area_copy line) ne]
  push_cast
  rfl

/-- For sites not on one line and a nonempty lobe, the law and the frame at the loop at ψ are a
signed law at a fold. -/
theorem anti_loop (line : ¬Collinear ℝ (Set.range s)) (ne : (Disc.lobe (Disc.copy s)).Nonempty)
    (ψ : ℝ) :
    Moment.Anti (law s (Disc.loop (Disc.copy s) ψ)) (frame s (Disc.loop (Disc.copy s) ψ) ψ) :=
  anti_law line (loop_far line ne ψ) (map_loop line ne ψ)

/-- For sites not on one line, the margin is twice continuously differentiable at each
parameter of the far region. -/
theorem margin_contDiffAt (line : ¬Collinear ℝ (Set.range s))
    (hx : x ∈ Disc.far (Disc.copy s)) :
    ContDiffAt ℝ 2 (margin s) x :=
  (contDiffAt_const (c := (1 / 9 : ℝ))).sub ((Disc.contDiffAt (off line hx)).norm_sq ℝ)

/-- For sites not on one line and a parameter x of the far region, the derivative of the margin
at x along h is −2 Re(conj Ξ dΞ(h)). -/
theorem margin_fderiv (line : ¬Collinear ℝ (Set.range s)) (hx : x ∈ Disc.far (Disc.copy s))
    (h : ℝ × ℝ) : fderiv ℝ (margin s) x h =
      -(2 * (conj (Disc.map (Disc.copy s) x) * Disc.linear (Disc.copy s) x h).re) := by
  have d : HasFDerivAt (fun y => ‖Disc.map (Disc.copy s) y‖ ^ 2)
      (Disc.normSqLinear (Disc.copy s) x) x := by
    refine ((hasStrictFDerivAt_norm_sq (Disc.map (Disc.copy s) x)).comp x
      (Disc.deriv (off line hx))).hasFDerivAt.congr_fderiv (ContinuousLinearMap.ext fun h => ?_)
    simp [Disc.normSqLinear_apply,Complex.inner]
    ring
  have e : fderiv ℝ (margin s) x = -Disc.normSqLinear (Disc.copy s) x := by
    rw [← d.fderiv]
    exact fderiv_const_sub (1 / 9 : ℝ)
  rw [e,neg_apply,Disc.normSqLinear_apply]

end

end Max.Hypotheses.PolyMax.Offplane.Lobe

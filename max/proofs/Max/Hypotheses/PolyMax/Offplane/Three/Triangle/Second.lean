import Max.Hypotheses.PolyMax.Offplane.Three.Triangle.Orient

/-!
# The triangle of three like charges: the second derivative of the map to the disc

Three sites p of the complex plane, not on one line (`Disc.area p ≠ 0`), a parameter x with
positive weights λ = `weights x` (`Disc.inside`) and a vector a of parameters. Write Ξ for the
map to the disc (`Disc.map p`), ℓ = `Disc.rate a` for the derivative of the weights along a,
Pᵢ = `Disc.point p x` − pᵢ, and δ = Σ ℓⱼ pⱼ for the displacement of the point along a. Under
these hypotheses:

* `Disc.second`: the second derivative at 0 of t ↦ Ξ(x + t a) is

    2 Σ ℓᵢ (δ / conj Pᵢ − Pᵢ conj δ / (conj Pᵢ)²)
      + 2 Σ λᵢ (−δ conj δ / (conj Pᵢ)² + Pᵢ (conj δ)² / (conj Pᵢ)³).

* `Disc.normSq_second`: the second derivative at 0 of t ↦ ‖Ξ(x + t a)‖² is
  2 ‖L a‖² + 2 Re(conj Ξ(x) Ξ''), where L a = `Disc.linear p x a` is the first derivative and
  Ξ'' is the second derivative at 0 of t ↦ Ξ(x + t a).

Now let s be three sites of space, not on one line, with copy `Disc.copy s` in the complex
plane, and Ξ the map to the disc of the copy. Let ψ be real and x the point of parameter ψ of
the frontier curve (`Disc.curve (Disc.copy s) (1/3) ψ`). Write Π for the power of x
(`Triangle.power`), κ = `Triangle.kernel s ψ`, the vector of parameters of displacement
i e^{iψ/2}, and mⱼₖ = `Triangle.moment s x ψ j k`. Under these hypotheses:

* `Triangle.map_second`: Re(conj(e^{iψ}) Ξ'') = (−4m₄₀ + 36m₂₂ − 24 (m₂₁ + m₀₃) m₂₁)/Π, where
  Ξ'' is the second derivative at 0 of t ↦ Ξ(x + t κ).
* `Triangle.margin_second`: the second derivative at 0 of t ↦ μ(x + t κ), where μ is the
  margin 1/9 − ‖Ξ‖² (`Triangle.margin`), is

    −(2 (6m₂₁ − 4m₀₃)² + 2 (2m₃₀ − 8m₁₂)² + (2/3)(−4m₄₀ + 36m₂₂ − 24 (m₂₁ + m₀₃) m₂₁))/Π.

Proofs. Along the line the weights are λᵢ + t ℓᵢ and the point minus site i is Pᵢ + t δ, so
Ξ(x + t a) = Σ (λᵢ + t ℓᵢ) φᵢ(t) with φᵢ(t) = (Pᵢ + t δ)/(conj Pᵢ + t conj δ). The point is
none of the sites (`Disc.away`), so the denominators do not vanish near 0, where the product
and quotient rules give the first derivative; φᵢ' = (δ conj Pᵢ − Pᵢ conj δ)/(conj Pᵢ + t conj δ)².
Its derivative at 0 is 2 Σ ℓᵢ φᵢ'(0) + Σ λᵢ φᵢ''(0), the formula of `Disc.second`. Near 0
the derivative of ‖g‖², for g t = Ξ(x + t a), is 2⟨g, g'⟩, so its second derivative at 0 is
2 ‖g'(0)‖² + 2⟨g(0), g''(0)⟩, and g'(0) = L a by the chain rule (`Disc.deriv`).

On the frontier curve let v = √Π e^{iψ/2}, w = `Triangle.law s x`, c = `Triangle.frame s x ψ`
(so cᵢ = v/Pᵢ), E the mean with the weights w, X = Re c, Y = Im c, ℓ = `Disc.rate κ` and
θᵢ = ℓᵢ/λᵢ. The displacement of κ is δ = v d with d = i e and e = 1/√Π. As for
`Triangle.linear_frame`, E |c|²θ = 0, E θX = 0 and E θY = e, and since (w, c) is a law at a
fold (`Triangle.fold_law`), `Moment.Fold.complete` gives θ = 3e (Y − m₂₁ − m₀₃). Term by
term, with Pᵢ = v/cᵢ, λᵢ = wᵢ |cᵢ|² and v / conj v = e^{iψ},

  e^{−iψ} Ξ'' = 2 E[θ (d |c|² conj c − conj d conj(c)³) − |d|² |c|² conj(c)² + (conj d)² conj(c)⁴]
             = 2 E[2ie θ X conj(c)² − 2e² X conj(c)³],

whose real part is 8e E[θX²Y] − 4e² (m₄₀ − 3m₂₂), and e² = 1/Π. For the margin,
`Disc.normSq_second` gives the second derivative −(2 ‖L κ‖² + 2 Re(conj Ξ Ξ'')).
`Triangle.linear_frame` with d₁ = 0 and d₂ = e gives
‖L κ‖² = ((6m₂₁ − 4m₀₃)² + (2m₃₀ − 8m₁₂)²)/Π, and conj Ξ = e^{−iψ}/3.
-/

namespace Max.Hypotheses.PolyMax.Offplane.Disc

open ComplexConjugate Triangle Filter Topology

set_option autoImplicit false
noncomputable section

variable {p : Fin 3 → ℂ} {x : ℝ × ℝ}

/-- The affine function s ↦ A + s B of a real s has derivative B. -/
private lemma affine (A B : ℂ) (t : ℝ) : HasDerivAt (fun s : ℝ => A + (s : ℂ) * B) B t := by
  simpa using ((hasDerivAt_id t).ofReal_comp.mul_const B).const_add A

/-- For real l, m and t and complex P, D, δ, ε with D + t ε ≠ 0, the function
s ↦ (l + s m)(P + s δ)/(D + s ε) has at t the derivative
m (P + t δ)/(D + t ε) + (l + t m)(δ (D + t ε) − (P + t δ) ε)/(D + t ε)². -/
private lemma term_first {l m : ℝ} {P D δ ε : ℂ} {t : ℝ} (ht : D + t * ε ≠ 0) :
    HasDerivAt (fun s : ℝ => ((l : ℂ) + s * m) * ((P + s * δ) / (D + s * ε)))
      ((m : ℂ) * ((P + t * δ) / (D + t * ε)) +
        ((l : ℂ) + t * m) * ((δ * (D + t * ε) - (P + t * δ) * ε) / (D + t * ε) ^ 2)) t :=
  (affine (l : ℂ) m t).fun_mul ((affine P δ t).fun_div (affine D ε t) ht)

/-- For real l, m and complex P, D, δ, ε with D ≠ 0, the derivative of `term_first`,
t ↦ m (P + t δ)/(D + t ε) + (l + t m)(δ (D + t ε) − (P + t δ) ε)/(D + t ε)², has at 0 the
derivative 2 m (δ/D − P ε/D²) + 2 l (−δ ε/D² + P ε²/D³). -/
private lemma term_second {l m : ℝ} {P D δ ε : ℂ} (hD : D ≠ 0) :
    HasDerivAt (fun t : ℝ => (m : ℂ) * ((P + t * δ) / (D + t * ε)) +
        ((l : ℂ) + t * m) * ((δ * (D + t * ε) - (P + t * δ) * ε) / (D + t * ε) ^ 2))
      (2 * ((m : ℂ) * (δ / D - P * ε / D ^ 2)) +
        2 * ((l : ℂ) * (-(δ * ε) / D ^ 2 + P * ε ^ 2 / D ^ 3))) 0 := by
  have h0 : D + ((0 : ℝ) : ℂ) * ε ≠ 0 := by simpa using hD
  have q := (affine P δ 0).fun_div (affine D ε 0) h0
  have n := ((affine D ε 0).const_mul δ).fun_sub ((affine P δ 0).mul_const ε)
  have d2 := (affine D ε 0).fun_pow 2
  have k := (q.const_mul (m : ℂ)).fun_add
    ((affine (l : ℂ) m 0).fun_mul (n.fun_div d2 (pow_ne_zero 2 h0)))
  refine k.congr_deriv ?_
  simp
  field_simp
  ring

/-- For sites not on one line, x with positive weights and a vector a of parameters, there is
a function g such that t ↦ Ξ(x + t a), with Ξ = `map p`, has the derivative g u at every u
near 0, and g has at 0 the derivative
2 Σ ℓᵢ (δ / conj Pᵢ − Pᵢ conj δ / (conj Pᵢ)²) + 2 Σ λᵢ (−δ conj δ / (conj Pᵢ)² +
Pᵢ (conj δ)² / (conj Pᵢ)³), where λ = `weights x`, ℓ = `rate a`, Pᵢ = `point p x` − pᵢ and
δ = Σ ℓⱼ pⱼ. -/
private lemma expand (line : area p ≠ 0) (hx : x ∈ inside) (a : ℝ × ℝ) :
    ∃ g : ℝ → ℂ, (∀ᶠ u in 𝓝 0, HasDerivAt (fun t : ℝ => map p (x + t • a)) (g u) u) ∧
      HasDerivAt g
        (2 * ∑ i, (rate a i : ℂ) * ((∑ j, (rate a j : ℂ) * p j) / conj (point p x - p i) -
            (point p x - p i) * conj (∑ j, (rate a j : ℂ) * p j) / conj (point p x - p i) ^ 2) +
          2 * ∑ i, (weights x i : ℂ) *
            (-((∑ j, (rate a j : ℂ) * p j) * conj (∑ j, (rate a j : ℂ) * p j)) /
                conj (point p x - p i) ^ 2 +
              (point p x - p i) * conj (∑ j, (rate a j : ℂ) * p j) ^ 2 /
                conj (point p x - p i) ^ 3)) 0 := by
  obtain ⟨δ, hδ⟩ : ∃ δ, ∑ j, (rate a j : ℂ) * p j = δ := ⟨_, rfl⟩
  rw [hδ]
  have hD (i : Fin 3) : conj (point p x - p i) ≠ 0 :=
    (map_ne_zero _).mpr (sub_ne_zero.mpr (away line hx i))
  have e : (fun t : ℝ => map p (x + t • a)) = fun t : ℝ => ∑ i,
      ((weights x i : ℂ) + t * rate a i) *
        ((point p x - p i + t * δ) / (conj (point p x - p i) + t * conj δ)) := by
    funext t
    refine Finset.sum_congr rfl fun i _ => ?_
    have w : (weights (x + t • a) i : ℂ) = weights x i + t * rate a i := by
      fin_cases i <;> simp [weights, rate]
      ring
    have q : point p (x + t • a) - p i = point p x - p i + t * δ := by
      rw [← hδ]
      simp [point, weights, rate, Fin.sum_univ_three]
      ring
    rw [w, q, map_add, map_mul, Complex.conj_ofReal]
  rw [e]
  refine ⟨fun t => ∑ i, ((rate a i : ℂ) *
      ((point p x - p i + t * δ) / (conj (point p x - p i) + t * conj δ)) +
    ((weights x i : ℂ) + t * rate a i) *
      ((δ * (conj (point p x - p i) + t * conj δ) - (point p x - p i + t * δ) * conj δ) /
        (conj (point p x - p i) + t * conj δ) ^ 2)), ?_, ?_⟩
  · have ev : ∀ᶠ t : ℝ in 𝓝 0, ∀ i, conj (point p x - p i) + (t : ℂ) * conj δ ≠ 0 := by
      rw [Filter.eventually_all]
      intro i
      have c : Continuous fun t : ℝ => conj (point p x - p i) + (t : ℂ) * conj δ := by
        fun_prop
      have h0 : conj (point p x - p i) + ((0 : ℝ) : ℂ) * conj δ ≠ 0 := by simpa using hD i
      exact c.continuousAt.eventually_ne h0
    filter_upwards [ev] with t ht
    exact HasDerivAt.fun_sum fun i _ => term_first (ht i)
  · have k := HasDerivAt.fun_sum (u := Finset.univ) fun i _ =>
      term_second (l := weights x i) (m := rate a i) (P := point p x - p i) (δ := δ)
        (ε := conj δ) (hD i)
    refine k.congr_deriv ?_
    rw [Finset.sum_add_distrib, Finset.mul_sum, Finset.mul_sum]

/-- For sites not on one line, x with positive weights and a vector a of parameters, the second
derivative at 0 of t ↦ Ξ(x + t a), with Ξ = `map p`, is
2 Σ ℓᵢ (δ / conj Pᵢ − Pᵢ conj δ / (conj Pᵢ)²) + 2 Σ λᵢ (−δ conj δ / (conj Pᵢ)² +
Pᵢ (conj δ)² / (conj Pᵢ)³), where λ = `weights x`, ℓ = `rate a`, Pᵢ = `point p x` − pᵢ and
δ = Σ ℓⱼ pⱼ. -/
theorem second (line : area p ≠ 0) (hx : x ∈ inside) (a : ℝ × ℝ) :
    iteratedDeriv 2 (fun t : ℝ => map p (x + t • a)) 0 =
      2 * ∑ i, (rate a i : ℂ) * ((∑ j, (rate a j : ℂ) * p j) / conj (point p x - p i) -
          (point p x - p i) * conj (∑ j, (rate a j : ℂ) * p j) / conj (point p x - p i) ^ 2) +
        2 * ∑ i, (weights x i : ℂ) *
          (-((∑ j, (rate a j : ℂ) * p j) * conj (∑ j, (rate a j : ℂ) * p j)) /
              conj (point p x - p i) ^ 2 +
            (point p x - p i) * conj (∑ j, (rate a j : ℂ) * p j) ^ 2 /
              conj (point p x - p i) ^ 3) := by
  obtain ⟨g, hg, h2⟩ := expand line hx a
  have e : _root_.deriv (fun t : ℝ => map p (x + t • a)) =ᶠ[𝓝 0] g :=
    hg.mono fun t ht => ht.deriv
  rw [iteratedDeriv_succ, iteratedDeriv_one, e.deriv_eq, h2.deriv]

/-- For sites not on one line, x with positive weights and a vector a of parameters, the second
derivative at 0 of t ↦ ‖Ξ(x + t a)‖², with Ξ = `map p`, is 2 ‖L a‖² + 2 Re(conj Ξ(x) Ξ''), where
L a = `linear p x a` and Ξ'' is the second derivative at 0 of t ↦ Ξ(x + t a). -/
theorem normSq_second (line : area p ≠ 0) (hx : x ∈ inside) (a : ℝ × ℝ) :
    iteratedDeriv 2 (fun t : ℝ => ‖map p (x + t • a)‖ ^ 2) 0 =
      2 * ‖linear p x a‖ ^ 2 +
        2 * (conj (map p x) * iteratedDeriv 2 (fun t : ℝ => map p (x + t • a)) 0).re := by
  obtain ⟨g, hg, h2⟩ := expand line hx a
  rw [← second line hx a] at h2
  have g0 : HasDerivAt (fun t : ℝ => map p (x + t • a)) (g 0) 0 := hg.self_of_nhds
  have l0 : g 0 = linear p x a := by
    have l : HasDerivAt (fun t : ℝ => x + t • a) a 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).smul_const a).const_add x
    exact g0.unique ((deriv (away line hx)).hasFDerivAt.comp_hasDerivAt_of_eq 0 l (by simp))
  have e : _root_.deriv (fun t : ℝ => ‖map p (x + t • a)‖ ^ 2) =ᶠ[𝓝 0]
      fun t => 2 * inner ℝ (map p (x + t • a)) (g t) :=
    hg.mono fun t ht => ht.norm_sq.deriv
  have k := (g0.inner ℝ h2).const_mul (2 : ℝ)
  rw [iteratedDeriv_succ, iteratedDeriv_one, e.deriv_eq, k.deriv, l0,
    real_inner_self_eq_norm_sq, Complex.inner]
  simp
  ring

end

end Max.Hypotheses.PolyMax.Offplane.Disc

namespace Max.Hypotheses.PolyMax.Offplane.Triangle

open ComplexConjugate

set_option autoImplicit false
noncomputable section

variable {s : Fin 3 → Space}

/-- The squared modulus, as a complex number, is Re² + Im². -/
private lemma nsq (u : ℂ) : (‖u‖ : ℂ) ^ 2 = ((u.re ^ 2 + u.im ^ 2 : ℝ) : ℂ) := by
  rw [← Complex.ofReal_pow, Complex.sq_norm, Complex.normSq_apply]
  ring_nf

/-- Let w and c be a law at a fold, E the mean with the weights w, X and Y the real and
imaginary parts of c, mⱼₖ = E XʲYᵏ, and θ real with E |c|²θ = 0, E θX = 0 and E θY = e. With
d = e i and conj d = −e i, the real part of
2 E[θ (d |c|² conj c − conj d conj(c)³) − d conj d |c|² conj(c)² + (conj d)² conj(c)⁴] is
e² (−4m₄₀ + 36m₂₂ − 24 (m₂₁ + m₀₃) m₂₁). -/
private lemma bend {w : Fin 3 → ℝ} {c : Fin 3 → ℂ} (h : Moment.Fold w c) {θ : Fin 3 → ℝ}
    {e : ℝ} (h0 : ∑ i, w i * ‖c i‖ ^ 2 * θ i = 0)
    (h1 : ∑ i, w i * θ i * (c i).re = 0) (h2 : ∑ i, w i * θ i * (c i).im = e) :
    (2 * ∑ i, ((w i : ℂ) * θ i * ((e : ℂ) * Complex.I * ((‖c i‖ : ℂ) ^ 2 * conj (c i)) -
          -((e : ℂ) * Complex.I) * conj (c i) ^ 3) +
        (w i : ℂ) * (-((e : ℂ) * Complex.I * -((e : ℂ) * Complex.I)) *
            ((‖c i‖ : ℂ) ^ 2 * conj (c i) ^ 2) +
          (-((e : ℂ) * Complex.I)) ^ 2 * conj (c i) ^ 4))).re =
      e ^ 2 * (-4 * Moment.mom w c 4 0 + 36 * Moment.mom w c 2 2 -
        24 * (Moment.mom w c 2 1 + Moment.mom w c 0 3) * Moment.mom w c 2 1) := by
  obtain ⟨T, hT⟩ : ∃ T, ∑ j, w j * θ j = T := ⟨_, rfl⟩
  have eθ : θ = fun i => T + 3 * e * (c i).im := by
    funext i
    have k := h.complete θ i
    rw [h1, h2, hT] at k
    linear_combination k
  subst eθ
  have size := h.size
  simp only [Complex.sq_norm, Complex.normSq_apply] at size h0
  simp only [Fin.sum_univ_three] at size h0
  have hT' : T = -3 * e * (Moment.mom w c 2 1 + Moment.mom w c 0 3) := by
    simp only [Moment.mom, Fin.sum_univ_three]
    linear_combination h0 - T * size
  subst hT'
  simp only [Moment.mom, Fin.sum_univ_three, nsq]
  simp [pow_succ, Complex.mul_re, Complex.mul_im]
  ring

/-- For Q ≥ 0 and real t, the number √Q e^{it} has squared norm Q. -/
private lemma sq_norm_vec {Q : ℝ} (hQ : 0 ≤ Q) (t : ℝ) :
    ‖(Real.sqrt Q : ℂ) * Complex.exp ((t : ℂ) * Complex.I)‖ ^ 2 = Q := by
  rw [norm_mul, Complex.norm_real, Complex.norm_exp_ofReal_mul_I, mul_one, Real.norm_eq_abs,
    abs_of_nonneg (Real.sqrt_nonneg _), Real.sq_sqrt hQ]

/-- For real ψ, conj(e^{iψ}) e^{iψ} = 1. -/
private lemma conj_exp_mul (ψ : ℝ) :
    conj (Complex.exp (ψ * Complex.I)) * Complex.exp (ψ * Complex.I) = 1 := by
  rw [Complex.conj_mul', Complex.norm_exp_ofReal_mul_I]
  simp

/-- Let x be the point of parameter ψ of the frontier curve. For sites not on one line,
Re(conj(e^{iψ}) Ξ'') = (−4m₄₀ + 36m₂₂ − 24 (m₂₁ + m₀₃) m₂₁)/Π, where Ξ'' is the second
derivative at 0 of t ↦ Ξ(x + t κ), Ξ is the map to the disc of the copy of the sites,
κ = `kernel s ψ`, Π is the power of x and mⱼₖ = `moment s x ψ j k`. -/
theorem map_second (line : ¬Collinear ℝ (Set.range s)) (ψ : ℝ) :
    (conj (Complex.exp (ψ * Complex.I)) *
      iteratedDeriv 2 (fun t : ℝ =>
        Disc.map (Disc.copy s) (Disc.curve (Disc.copy s) (1 / 3) ψ + t • kernel s ψ)) 0).re =
      (-4 * moment s (Disc.curve (Disc.copy s) (1 / 3) ψ) ψ 4 0 +
          36 * moment s (Disc.curve (Disc.copy s) (1 / 3) ψ) ψ 2 2 -
          24 * (moment s (Disc.curve (Disc.copy s) (1 / 3) ψ) ψ 2 1 +
            moment s (Disc.curve (Disc.copy s) (1 / 3) ψ) ψ 0 3) *
            moment s (Disc.curve (Disc.copy s) (1 / 3) ψ) ψ 2 1) /
        power s (Disc.curve (Disc.copy s) (1 / 3) ψ) := by
  have hx := curve_inside line ψ
  have hΞ := map_curve line ψ
  generalize Disc.curve (Disc.copy s) (1 / 3) ψ = x at hx hΞ ⊢
  have hF := fold_law line hx hΞ
  have hQ := power_pos_of_pos line hx
  have hQ' : (power s x : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hQ.ne'
  have hP (i : Fin 3) : Disc.point (Disc.copy s) x - Disc.copy s i ≠ 0 :=
    sub_ne_zero.mpr (Disc.away (Disc.area_copy line) hx i)
  have hP' (i : Fin 3) : conj (Disc.point (Disc.copy s) x - Disc.copy s i) ≠ 0 :=
    (map_ne_zero _).mpr (hP i)
  have hl (i : Fin 3) : (weights x i : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (hx i).ne'
  obtain ⟨v, hv⟩ : ∃ v : ℂ,
      v = (Real.sqrt (power s x) : ℂ) * Complex.exp (((ψ / 2 : ℝ) : ℂ) * Complex.I) := ⟨_, rfl⟩
  have fr (i : Fin 3) : frame s x ψ i = v / (Disc.point (Disc.copy s) x - Disc.copy s i) := by
    rw [frame, hv]
  have vn : ‖v‖ ^ 2 = power s x := hv ▸ sq_norm_vec hQ.le _
  have vv : v * conj v = power s x := by
    rw [Complex.mul_conj', ← Complex.ofReal_pow, vn]
  have v0 : v ≠ 0 := by
    intro h
    rw [h, zero_mul] at vv
    exact hQ' vv.symm
  have v0' : conj v ≠ 0 := (map_ne_zero _).mpr v0
  have ev : Complex.exp (ψ * Complex.I) = v / conj v := by
    rw [eq_div_iff v0', hv, map_mul, Complex.conj_ofReal, ← Complex.exp_conj, map_mul,
      Complex.conj_ofReal, Complex.conj_I, mul_left_comm, ← Complex.exp_add]
    congr 2
    push_cast
    ring
  have r0 : Real.sqrt (power s x) ≠ 0 := (Real.sqrt_pos.mpr hQ).ne'
  obtain ⟨e, he⟩ : ∃ e : ℝ, e = 1 / Real.sqrt (power s x) := ⟨_, rfl⟩
  have ha : shift s (kernel s ψ) = v * ((e : ℂ) * Complex.I) := by
    have : (Real.sqrt (power s x) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr r0
    rw [shift_kernel line, hv, he]
    push_cast
    field_simp
  have cd : conj (shift s (kernel s ψ)) = conj v * -((e : ℂ) * Complex.I) := by
    rw [ha, map_mul, map_mul, Complex.conj_ofReal, Complex.conj_I]
    ring
  obtain ⟨θ, hθ⟩ : ∃ θ : Fin 3 → ℝ, ∀ i, θ i = Disc.rate (kernel s ψ) i / weights x i :=
    ⟨_, fun _ => rfl⟩
  -- E |c|²θ = Σ ℓᵢ = 0.
  have k0 : ∑ i, law s x i * ‖frame s x ψ i‖ ^ 2 * θ i = 0 := by
    have t (i : Fin 3) : law s x i * ‖frame s x ψ i‖ ^ 2 * θ i = Disc.rate (kernel s ψ) i := by
      have := norm_ne_zero_iff.mpr (hP i)
      have := (hx i).ne'
      rw [law, fr, norm_div, div_pow, vn, hθ]
      field_simp
    simp only [t, Disc.rate, Fin.sum_univ_three]
    simp
    ring
  -- E θ conj c = (Σ ℓᵢ Pᵢ)/v = −δ/v = −d.
  have sumP : ∑ i, (Disc.rate (kernel s ψ) i : ℂ) *
      (Disc.point (Disc.copy s) x - Disc.copy s i) = -shift s (kernel s ψ) := by
    simp [shift, Disc.rate, Fin.sum_univ_three]
    ring
  have k1 : ∑ i, (law s x i : ℂ) * θ i * conj (frame s x ψ i) = -((e : ℂ) * Complex.I) := by
    have t (i : Fin 3) : (law s x i : ℂ) * θ i * conj (frame s x ψ i) =
        (Disc.rate (kernel s ψ) i : ℂ) * (Disc.point (Disc.copy s) x - Disc.copy s i) / v := by
      rw [law, fr, hθ, map_div₀]
      push_cast
      rw [← Complex.mul_conj', ← vv]
      have := hP' i
      have := hl i
      field_simp
    simp only [t, ← Finset.sum_div, sumP, ha]
    field_simp
  have h1 : ∑ i, law s x i * θ i * (frame s x ψ i).re = 0 := by
    have k := congrArg Complex.re k1
    simp [Complex.re_sum] at k
    linear_combination k
  have h2 : ∑ i, law s x i * θ i * (frame s x ψ i).im = e := by
    have k := congrArg Complex.im k1
    simp [Complex.im_sum] at k
    linear_combination k
  -- The second derivative in the frame, term by term.
  have t (i : Fin 3) :
      (Disc.rate (kernel s ψ) i : ℂ) *
          (shift s (kernel s ψ) / conj (Disc.point (Disc.copy s) x - Disc.copy s i) -
            (Disc.point (Disc.copy s) x - Disc.copy s i) * conj (shift s (kernel s ψ)) /
              conj (Disc.point (Disc.copy s) x - Disc.copy s i) ^ 2) +
        (weights x i : ℂ) *
          (-(shift s (kernel s ψ) * conj (shift s (kernel s ψ))) /
              conj (Disc.point (Disc.copy s) x - Disc.copy s i) ^ 2 +
            (Disc.point (Disc.copy s) x - Disc.copy s i) * conj (shift s (kernel s ψ)) ^ 2 /
              conj (Disc.point (Disc.copy s) x - Disc.copy s i) ^ 3) =
      v / conj v * ((law s x i : ℂ) * θ i *
          ((e : ℂ) * Complex.I * ((‖frame s x ψ i‖ : ℂ) ^ 2 * conj (frame s x ψ i)) -
            -((e : ℂ) * Complex.I) * conj (frame s x ψ i) ^ 3) +
        (law s x i : ℂ) * (-((e : ℂ) * Complex.I * -((e : ℂ) * Complex.I)) *
            ((‖frame s x ψ i‖ : ℂ) ^ 2 * conj (frame s x ψ i) ^ 2) +
          (-((e : ℂ) * Complex.I)) ^ 2 * conj (frame s x ψ i) ^ 4)) := by
    rw [cd, ha, law, hθ, ← Complex.mul_conj' (frame s x ψ i), fr, map_div₀]
    push_cast
    rw [← Complex.mul_conj', ← vv]
    have := hP i
    have := hP' i
    have := hl i
    field_simp
  rw [Disc.second (Disc.area_copy line) hx,
    show (∑ j, (Disc.rate (kernel s ψ) j : ℂ) * Disc.copy s j) = shift s (kernel s ψ) from rfl,
    ← mul_add, ← Finset.sum_add_distrib, Finset.sum_congr rfl fun i _ => t i, ← Finset.mul_sum,
    ← ev, show ∀ E X : ℂ, conj E * (2 * (E * X)) = conj E * E * (2 * X) from
      fun _ _ => by ring, conj_exp_mul, one_mul, bend hF k0 h1 h2]
  have e2 : e ^ 2 = 1 / power s x := by rw [he, div_pow, one_pow, Real.sq_sqrt hQ.le]
  rw [e2, one_div_mul_eq_div]
  rfl

/-- Let x be the point of parameter ψ of the frontier curve. For sites not on one line, the
second derivative at 0 of t ↦ μ(x + t κ), with μ = `margin s` and κ = `kernel s ψ`, is
−(2 (6m₂₁ − 4m₀₃)² + 2 (2m₃₀ − 8m₁₂)² + (2/3)(−4m₄₀ + 36m₂₂ − 24 (m₂₁ + m₀₃) m₂₁))/Π, where Π
is the power of x and mⱼₖ = `moment s x ψ j k`. -/
theorem margin_second (line : ¬Collinear ℝ (Set.range s)) (ψ : ℝ) :
    iteratedDeriv 2 (fun t : ℝ =>
        margin s (Disc.curve (Disc.copy s) (1 / 3) ψ + t • kernel s ψ)) 0 =
      -(2 * (6 * moment s (Disc.curve (Disc.copy s) (1 / 3) ψ) ψ 2 1 -
            4 * moment s (Disc.curve (Disc.copy s) (1 / 3) ψ) ψ 0 3) ^ 2 +
          2 * (2 * moment s (Disc.curve (Disc.copy s) (1 / 3) ψ) ψ 3 0 -
            8 * moment s (Disc.curve (Disc.copy s) (1 / 3) ψ) ψ 1 2) ^ 2 +
          2 / 3 * (-4 * moment s (Disc.curve (Disc.copy s) (1 / 3) ψ) ψ 4 0 +
            36 * moment s (Disc.curve (Disc.copy s) (1 / 3) ψ) ψ 2 2 -
            24 * (moment s (Disc.curve (Disc.copy s) (1 / 3) ψ) ψ 2 1 +
              moment s (Disc.curve (Disc.copy s) (1 / 3) ψ) ψ 0 3) *
              moment s (Disc.curve (Disc.copy s) (1 / 3) ψ) ψ 2 1)) /
        power s (Disc.curve (Disc.copy s) (1 / 3) ψ) := by
  have k := map_second line ψ
  have hx := curve_inside line ψ
  have hΞ := map_curve line ψ
  generalize Disc.curve (Disc.copy s) (1 / 3) ψ = x at hx hΞ k ⊢
  have hQ := power_pos_of_pos line hx
  have r0 : Real.sqrt (power s x) ≠ 0 := (Real.sqrt_pos.mpr hQ).ne'
  have ha : shift s (kernel s ψ) = (Real.sqrt (power s x) : ℂ) *
      Complex.exp (((ψ / 2 : ℝ) : ℂ) * Complex.I) *
        (((0 : ℝ) : ℂ) + ((1 / Real.sqrt (power s x) : ℝ) : ℂ) * Complex.I) := by
    rw [shift_kernel line]
    have : (Real.sqrt (power s x) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr r0
    push_cast
    field_simp
    ring
  have e : iteratedDeriv 2 (fun t : ℝ => margin s (x + t • kernel s ψ)) 0 =
      -iteratedDeriv 2 (fun t : ℝ => ‖Disc.map (Disc.copy s) (x + t • kernel s ψ)‖ ^ 2) 0 := by
    simp only [margin]
    rw [iteratedDeriv_const_sub (by norm_num), iteratedDeriv_neg]
  rw [e, Disc.normSq_second (Disc.area_copy line) hx, linear_frame line hx hΞ ha, hΞ]
  generalize iteratedDeriv 2 (fun t : ℝ => Disc.map (Disc.copy s) (x + t • kernel s ψ)) 0 = D
    at k ⊢
  rw [map_mul, Complex.conj_ofReal, mul_assoc, Complex.re_ofReal_mul, k, norm_mul,
    Complex.norm_exp_ofReal_mul_I, one_mul]
  generalize moment s x ψ 3 0 = m30
  generalize moment s x ψ 2 1 = m21
  generalize moment s x ψ 1 2 = m12
  generalize moment s x ψ 0 3 = m03
  generalize moment s x ψ 4 0 = m40
  generalize moment s x ψ 2 2 = m22
  rw [Complex.sq_norm, Complex.normSq_apply]
  simp
  field_simp
  rw [Real.sq_sqrt hQ.le]
  ring

end

end Max.Hypotheses.PolyMax.Offplane.Triangle

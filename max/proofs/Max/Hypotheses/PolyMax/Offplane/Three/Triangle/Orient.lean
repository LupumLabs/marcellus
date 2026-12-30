import Max.Hypotheses.PolyMax.Offplane.Three.Triangle.Frame

/-!
# The triangle of three like charges: the derivative of the map to the disc in the frame

Three sites s of space, not on one line, with copy p in the complex plane (`Disc.copy`). Let x
be a parameter with positive weights λ (`Disc.inside`) and ψ a real number such that the map to
the disc Ξ = `Disc.map p x` is e^{iψ}/3. Write Π for the power of the point
(`Triangle.power`), v = √Π e^{iψ/2}, Pᵢ for the point of the copy minus site i,
w = `Triangle.law s x` and c = `Triangle.frame s x ψ`, so cᵢ = v / Pᵢ. Write E for the mean
with the weights w, X = Re c, Y = Im c and mⱼₖ = E XʲYᵏ (`Triangle.moment s x ψ j k`). Put

  A₁ = (6m₁₂ − m₃₀) + i (5m₂₁ − 2m₀₃),  A₂ = (6m₂₁ − 4m₀₃) + i (2m₃₀ − 8m₁₂),
  Δ = (5m₂₁ − 2m₀₃)(6m₂₁ − 4m₀₃) − (6m₁₂ − m₃₀)(2m₃₀ − 8m₁₂).

For a vector a of parameters let δ be its displacement (`Triangle.shift`) and L a the
derivative of Ξ at x along a (`Disc.linear`). Under these hypotheses:

* `Triangle.linear_frame`: if δ = v (d₁ + i d₂) with real d₁ and d₂, then
  L a = e^{iψ} (A₁ d₁ + A₂ d₂).
* `Triangle.orient`: for vectors a and b with displacements δ and δ′,
  Im(conj(L a) L b) = −(Δ/Π) Im(conj δ δ′).
* `Triangle.orient_pos`: Δ is positive. So L reverses orientation relative to the
  displacement: Im(conj(L a) L b) and Im(conj δ δ′) have opposite signs or both vanish.

At the point of parameter ψ of the frontier curve (`Disc.curve p (1/3) ψ`), with Π and the
moments taken there, and for sites not on one line:

* `Triangle.margin_kernel`: the derivative of the margin (`Triangle.margin`) along the kernel
  (`Triangle.kernel s ψ`, of displacement i e^{iψ/2}) is −(2/3)(6m₂₁ − 4m₀₃)/√Π.
* `Triangle.margin_cokernel`: the derivative of the margin along the vector of displacement
  e^{iψ/2} (`Triangle.lift`) is −(2/3)(6m₁₂ − m₃₀)/√Π.

Proofs. Let ℓ = `Disc.rate a`, θᵢ = ℓᵢ/λᵢ and d = d₁ + i d₂, so δ = v d. Since
λᵢ = wᵢ |cᵢ|², Σ ℓᵢ = 0 and Σ ℓᵢ Pᵢ = −δ, we get E |c|²θ = 0 and E θ conj c = −d, that is
E θX = −d₁ and E θY = d₂. The law and the frame are a law at a fold (`Triangle.fold_law`), so
by `Moment.Fold.complete` θ = E θ − (3/2) d₁ X + 3 d₂ Y, and E |c|²θ = 0 with E |c|² = 1 gives
E θ = (3/2) d₁ (m₃₀ + m₁₂) − 3 d₂ (m₂₁ + m₀₃). Term by term, with Pᵢ = v/cᵢ and
v / conj v = e^{iψ}, the formula of `Disc.linear` becomes

  L a = e^{iψ} (E θ conj(c)² + d E |c|² conj c − conj d E conj(c)³),

and the expansion with E conj(c)² = 1/3 gives A₁ d₁ + A₂ d₂. For `orient` write δ = v d and
δ′ = v d′: then Im(conj(L a) L b) = Im(conj A₁ A₂) Im(conj d d′) = −Δ Im(conj d d′) and
Im(conj δ δ′) = Π Im(conj d d′). `orient_pos` is `Moment.Fold.det_pos`. For the margin,
`Triangle.margin_fderiv` gives the derivative −2 Re(conj Ξ L a), and conj Ξ e^{iψ} = 1/3; the
kernel has d = i/√Π and the other vector d = 1/√Π.
-/

namespace Max.Hypotheses.PolyMax.Offplane.Triangle

open ComplexConjugate

set_option autoImplicit false
noncomputable section

variable {s : Fin 3 → Space} {x : ℝ × ℝ}

/-- The moment mⱼₖ = E XʲYᵏ of the law and the frame: the mean with the weights `law s x` of
Xʲ Yᵏ, where X and Y are the real and imaginary parts of `frame s x ψ`. -/
def moment (s : Fin 3 → Space) (x : ℝ × ℝ) (ψ : ℝ) (j k : ℕ) : ℝ :=
  Moment.mom (law s x) (frame s x ψ) j k

/-- The squared modulus, as a complex number, is Re² + Im². -/
private lemma nsq (u : ℂ) : (‖u‖ : ℂ) ^ 2 = ((u.re ^ 2 + u.im ^ 2 : ℝ) : ℂ) := by
  rw [← Complex.ofReal_pow, Complex.sq_norm, Complex.normSq_apply]
  ring_nf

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

/-- Let w and c be a law at a fold, E the mean with the weights w, X and Y the real and
imaginary parts of c, mⱼₖ = E XʲYᵏ, and θ real with E |c|²θ = 0, E θX = −d₁ and E θY = d₂.
With d = d₁ + i d₂ and conj d = d₁ − i d₂, E θ conj(c)² + d E |c|² conj c − conj d E conj(c)³
is A₁ d₁ + A₂ d₂, where A₁ = (6m₁₂ − m₃₀) + i (5m₂₁ − 2m₀₃) and
A₂ = (6m₂₁ − 4m₀₃) + i (2m₃₀ − 8m₁₂). -/
private lemma slope {w : Fin 3 → ℝ} {c : Fin 3 → ℂ} (h : Moment.Fold w c) {θ : Fin 3 → ℝ}
    {d₁ d₂ : ℝ} (h0 : ∑ i, w i * ‖c i‖ ^ 2 * θ i = 0)
    (h1 : ∑ i, w i * θ i * (c i).re = -d₁) (h2 : ∑ i, w i * θ i * (c i).im = d₂) :
    ∑ i, (w i : ℂ) * θ i * conj (c i) ^ 2 +
      ((d₁ : ℂ) + d₂ * Complex.I) * ∑ i, (w i : ℂ) * ((‖c i‖ : ℂ) ^ 2 * conj (c i)) -
      ((d₁ : ℂ) - d₂ * Complex.I) * ∑ i, (w i : ℂ) * conj (c i) ^ 3 =
    (((6 * Moment.mom w c 1 2 - Moment.mom w c 3 0 : ℝ) : ℂ) +
        ((5 * Moment.mom w c 2 1 - 2 * Moment.mom w c 0 3 : ℝ) : ℂ) * Complex.I) * d₁ +
      (((6 * Moment.mom w c 2 1 - 4 * Moment.mom w c 0 3 : ℝ) : ℂ) +
        ((2 * Moment.mom w c 3 0 - 8 * Moment.mom w c 1 2 : ℝ) : ℂ) * Complex.I) * d₂ := by
  -- By completeness, θ = T − (3/2) d₁ X + 3 d₂ Y with T = E θ.
  obtain ⟨T, hT⟩ : ∃ T, ∑ j, w j * θ j = T := ⟨_, rfl⟩
  have e : θ = fun i => T - 3 / 2 * d₁ * (c i).re + 3 * d₂ * (c i).im := by
    funext i
    have k := h.complete θ i
    rw [h1, h2, hT] at k
    linear_combination k
  subst e
  have size := h.size
  have sr := congrArg Complex.re h.square
  have si := congrArg Complex.im h.square
  simp only [Complex.sq_norm, Complex.normSq_apply] at size h0
  simp [Fin.sum_univ_three, pow_two] at sr si
  simp only [Fin.sum_univ_three] at size h0
  simp only [Moment.mom, Fin.sum_univ_three, nsq]
  apply Complex.ext <;> simp [pow_succ, Complex.mul_re, Complex.mul_im]
  · linear_combination T * sr + (1 / 3) * h0 - (T / 3) * size
  · linear_combination -T * si

/-- For sites not on one line, a parameter x with positive weights at which the map to the
disc of the copy is e^{iψ}/3, and a vector a of parameters whose displacement is
√Π e^{iψ/2} (d₁ + i d₂) with Π the power of the point and real d₁, d₂: the derivative of the
map to the disc at x along a is e^{iψ} (A₁ d₁ + A₂ d₂), where A₁ = (6m₁₂ − m₃₀) + i (5m₂₁ − 2m₀₃),
A₂ = (6m₂₁ − 4m₀₃) + i (2m₃₀ − 8m₁₂) and mⱼₖ = `moment s x ψ j k`. -/
theorem linear_frame (line : ¬Collinear ℝ (Set.range s)) (hx : x ∈ Disc.inside) {ψ : ℝ}
    (hΞ : Disc.map (Disc.copy s) x = ((1 / 3 : ℝ) : ℂ) * Complex.exp (ψ * Complex.I))
    {a : ℝ × ℝ} {d₁ d₂ : ℝ}
    (ha : shift s a = (Real.sqrt (power s x) : ℂ) * Complex.exp (((ψ / 2 : ℝ) : ℂ) * Complex.I) *
      ((d₁ : ℂ) + (d₂ : ℂ) * Complex.I)) :
    Disc.linear (Disc.copy s) x a = Complex.exp (ψ * Complex.I) *
      ((((6 * moment s x ψ 1 2 - moment s x ψ 3 0 : ℝ) : ℂ) +
          ((5 * moment s x ψ 2 1 - 2 * moment s x ψ 0 3 : ℝ) : ℂ) * Complex.I) * d₁ +
        (((6 * moment s x ψ 2 1 - 4 * moment s x ψ 0 3 : ℝ) : ℂ) +
          ((2 * moment s x ψ 3 0 - 8 * moment s x ψ 1 2 : ℝ) : ℂ) * Complex.I) * d₂) := by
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
  rw [← hv] at ha
  obtain ⟨θ, hθ⟩ : ∃ θ : Fin 3 → ℝ, ∀ i, θ i = Disc.rate a i / weights x i := ⟨_, fun _ => rfl⟩
  -- E |c|²θ = Σ ℓᵢ = 0.
  have k0 : ∑ i, law s x i * ‖frame s x ψ i‖ ^ 2 * θ i = 0 := by
    have t (i : Fin 3) : law s x i * ‖frame s x ψ i‖ ^ 2 * θ i = Disc.rate a i := by
      have := norm_ne_zero_iff.mpr (hP i)
      have := (hx i).ne'
      rw [law, fr, norm_div, div_pow, vn, hθ]
      field_simp
    simp only [t, Disc.rate, Fin.sum_univ_three]
    simp
    ring
  -- E θ conj c = (Σ ℓᵢ Pᵢ)/v = −δ/v = −d.
  have sumP : ∑ i, (Disc.rate a i : ℂ) * (Disc.point (Disc.copy s) x - Disc.copy s i) =
      -shift s a := by
    simp [shift, Disc.rate, Fin.sum_univ_three]
    ring
  have k1 : ∑ i, (law s x i : ℂ) * θ i * conj (frame s x ψ i) =
      -((d₁ : ℂ) + d₂ * Complex.I) := by
    have t (i : Fin 3) : (law s x i : ℂ) * θ i * conj (frame s x ψ i) =
        (Disc.rate a i : ℂ) * (Disc.point (Disc.copy s) x - Disc.copy s i) / v := by
      rw [law, fr, hθ, map_div₀]
      push_cast
      rw [← Complex.mul_conj', ← vv]
      have := hP' i
      have := hl i
      field_simp
    simp only [t, ← Finset.sum_div, sumP, ha]
    field_simp
  have h1 : ∑ i, law s x i * θ i * (frame s x ψ i).re = -d₁ := by
    have k := congrArg Complex.re k1
    simp [Complex.re_sum] at k
    linear_combination k
  have h2 : ∑ i, law s x i * θ i * (frame s x ψ i).im = d₂ := by
    have k := congrArg Complex.im k1
    simp [Complex.im_sum] at k
    linear_combination k
  -- The derivative in the frame, term by term.
  have k2 : Disc.linear (Disc.copy s) x a = Complex.exp (ψ * Complex.I) *
      (∑ i, (law s x i : ℂ) * θ i * conj (frame s x ψ i) ^ 2 +
        ((d₁ : ℂ) + d₂ * Complex.I) *
          ∑ i, (law s x i : ℂ) * ((‖frame s x ψ i‖ : ℂ) ^ 2 * conj (frame s x ψ i)) -
        ((d₁ : ℂ) - d₂ * Complex.I) * ∑ i, (law s x i : ℂ) * conj (frame s x ψ i) ^ 3) := by
    have cd : conj (shift s a) = conj v * ((d₁ : ℂ) - d₂ * Complex.I) := by
      rw [ha, map_mul, map_add, map_mul, Complex.conj_ofReal, Complex.conj_ofReal, Complex.conj_I]
      ring
    have t (i : Fin 3) :
        (Disc.rate a i : ℂ) * ((Disc.point (Disc.copy s) x - Disc.copy s i) /
            conj (Disc.point (Disc.copy s) x - Disc.copy s i)) +
          (weights x i : ℂ) * (shift s a / conj (Disc.point (Disc.copy s) x - Disc.copy s i) -
            (Disc.point (Disc.copy s) x - Disc.copy s i) * conj (shift s a) /
              conj (Disc.point (Disc.copy s) x - Disc.copy s i) ^ 2) =
        v / conj v * ((law s x i : ℂ) * θ i * conj (frame s x ψ i) ^ 2 +
          ((d₁ : ℂ) + d₂ * Complex.I) *
            ((law s x i : ℂ) * ((‖frame s x ψ i‖ : ℂ) ^ 2 * conj (frame s x ψ i))) -
          ((d₁ : ℂ) - d₂ * Complex.I) * ((law s x i : ℂ) * conj (frame s x ψ i) ^ 3)) := by
      rw [cd, ha, law, hθ, ← Complex.mul_conj' (frame s x ψ i), fr, map_div₀]
      push_cast
      rw [← Complex.mul_conj', ← vv]
      have := hP i
      have := hP' i
      have := hl i
      field_simp
      ring
    rw [Disc.linear_apply, ev,
      show (∑ j, (Disc.rate a j : ℂ) * Disc.copy s j) = shift s a from rfl]
    simp only [Fin.sum_univ_three]
    linear_combination t 0 + t 1 + t 2
  rw [k2, slope hF k0 h1 h2]
  rfl

/-- For sites not on one line, a parameter x with positive weights at which the map to the
disc of the copy is e^{iψ}/3, and vectors a, b of parameters with displacements δ, δ′:
Im(conj(L a) L b) = −(Δ/Π) Im(conj δ δ′), where L is the derivative of the map to the disc at
x, Π is the power of the point and Δ = (5m₂₁ − 2m₀₃)(6m₂₁ − 4m₀₃) − (6m₁₂ − m₃₀)(2m₃₀ − 8m₁₂)
with mⱼₖ = `moment s x ψ j k`. -/
theorem orient (line : ¬Collinear ℝ (Set.range s)) (hx : x ∈ Disc.inside) {ψ : ℝ}
    (hΞ : Disc.map (Disc.copy s) x = ((1 / 3 : ℝ) : ℂ) * Complex.exp (ψ * Complex.I))
    (a b : ℝ × ℝ) :
    (conj (Disc.linear (Disc.copy s) x a) * Disc.linear (Disc.copy s) x b).im =
      -(((5 * moment s x ψ 2 1 - 2 * moment s x ψ 0 3) *
            (6 * moment s x ψ 2 1 - 4 * moment s x ψ 0 3) -
          (6 * moment s x ψ 1 2 - moment s x ψ 3 0) *
            (2 * moment s x ψ 3 0 - 8 * moment s x ψ 1 2)) / power s x) *
        (conj (shift s a) * shift s b).im := by
  have hQ := power_pos_of_pos line hx
  have hQ' : (power s x : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hQ.ne'
  obtain ⟨v, hv⟩ : ∃ v : ℂ,
      v = (Real.sqrt (power s x) : ℂ) * Complex.exp (((ψ / 2 : ℝ) : ℂ) * Complex.I) := ⟨_, rfl⟩
  have vn : ‖v‖ ^ 2 = power s x := hv ▸ sq_norm_vec hQ.le _
  have vv : conj v * v = power s x := by
    rw [Complex.conj_mul', ← Complex.ofReal_pow, vn]
  have v0 : v ≠ 0 := by
    intro h
    rw [h, mul_zero] at vv
    exact hQ' vv.symm
  -- Write δ = v d and δ′ = v d′.
  obtain ⟨da, hda⟩ : ∃ d, shift s a = v * d := ⟨shift s a / v, (mul_div_cancel₀ _ v0).symm⟩
  obtain ⟨db, hdb⟩ : ∃ d, shift s b = v * d := ⟨shift s b / v, (mul_div_cancel₀ _ v0).symm⟩
  rw [linear_frame line hx hΞ (d₁ := da.re) (d₂ := da.im) (by rw [hda, hv, Complex.re_add_im]),
    linear_frame line hx hΞ (d₁ := db.re) (d₂ := db.im) (by rw [hdb, hv, Complex.re_add_im]),
    hda, hdb, map_mul, map_mul]
  rw [show ∀ e X Y : ℂ, conj e * X * (e * Y) = (conj e * e) * (X * Y) from fun _ _ _ => by ring,
    conj_exp_mul, one_mul,
    show conj v * conj da * (v * db) = (conj v * v) * (conj da * db) by ring, vv,
    Complex.im_ofReal_mul]
  generalize moment s x ψ 3 0 = m30
  generalize moment s x ψ 2 1 = m21
  generalize moment s x ψ 1 2 = m12
  generalize moment s x ψ 0 3 = m03
  simp [Complex.mul_im, Complex.mul_re]
  field_simp
  ring

/-- For sites not on one line and a parameter x with positive weights at which the map to the
disc of the copy is e^{iψ}/3, the number (5m₂₁ − 2m₀₃)(6m₂₁ − 4m₀₃) − (6m₁₂ − m₃₀)(2m₃₀ − 8m₁₂)
is positive, with mⱼₖ = `moment s x ψ j k`. -/
theorem orient_pos (line : ¬Collinear ℝ (Set.range s)) (hx : x ∈ Disc.inside) {ψ : ℝ}
    (hΞ : Disc.map (Disc.copy s) x = ((1 / 3 : ℝ) : ℂ) * Complex.exp (ψ * Complex.I)) :
    0 < (5 * moment s x ψ 2 1 - 2 * moment s x ψ 0 3) *
        (6 * moment s x ψ 2 1 - 4 * moment s x ψ 0 3) -
      (6 * moment s x ψ 1 2 - moment s x ψ 3 0) * (2 * moment s x ψ 3 0 - 8 * moment s x ψ 1 2) :=
  (fold_law line hx hΞ).det_pos

/-- Let x be the point of parameter ψ of the frontier curve. For sites not on one line the
derivative of the margin at x along the kernel is −(2/3)(6m₂₁ − 4m₀₃)/√Π, with Π the power of
x and mⱼₖ = `moment s x ψ j k`. -/
theorem margin_kernel (line : ¬Collinear ℝ (Set.range s)) (ψ : ℝ) :
    fderiv ℝ (margin s) (Disc.curve (Disc.copy s) (1 / 3) ψ) (kernel s ψ) =
      -(2 / 3) * (6 * moment s (Disc.curve (Disc.copy s) (1 / 3) ψ) ψ 2 1 -
        4 * moment s (Disc.curve (Disc.copy s) (1 / 3) ψ) ψ 0 3) /
        Real.sqrt (power s (Disc.curve (Disc.copy s) (1 / 3) ψ)) := by
  have hx := curve_inside line ψ
  have hΞ := map_curve line ψ
  generalize Disc.curve (Disc.copy s) (1 / 3) ψ = x at hx hΞ ⊢
  have r0 : Real.sqrt (power s x) ≠ 0 := (Real.sqrt_pos.mpr (power_pos_of_pos line hx)).ne'
  have ha : shift s (kernel s ψ) = (Real.sqrt (power s x) : ℂ) *
      Complex.exp (((ψ / 2 : ℝ) : ℂ) * Complex.I) *
        (((0 : ℝ) : ℂ) + ((1 / Real.sqrt (power s x) : ℝ) : ℂ) * Complex.I) := by
    rw [shift_kernel line]
    have : (Real.sqrt (power s x) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr r0
    push_cast
    field_simp
    ring
  rw [margin_fderiv line hx, linear_frame line hx hΞ ha, hΞ, map_mul, Complex.conj_ofReal,
    show ∀ (r : ℂ) (e X : ℂ), r * conj e * (e * X) = r * (conj e * e) * X from
      fun _ _ _ => by ring, conj_exp_mul, mul_one]
  generalize moment s x ψ 3 0 = m30
  generalize moment s x ψ 2 1 = m21
  generalize moment s x ψ 1 2 = m12
  generalize moment s x ψ 0 3 = m03
  simp [Complex.mul_re, Complex.mul_im]
  field_simp

/-- Let x be the point of parameter ψ of the frontier curve. For sites not on one line the
derivative of the margin at x along the vector of parameters with displacement e^{iψ/2} is
−(2/3)(6m₁₂ − m₃₀)/√Π, with Π the power of x and mⱼₖ = `moment s x ψ j k`. -/
theorem margin_cokernel (line : ¬Collinear ℝ (Set.range s)) (ψ : ℝ) :
    fderiv ℝ (margin s) (Disc.curve (Disc.copy s) (1 / 3) ψ)
        (lift s (Complex.exp (((ψ / 2 : ℝ) : ℂ) * Complex.I))) =
      -(2 / 3) * (6 * moment s (Disc.curve (Disc.copy s) (1 / 3) ψ) ψ 1 2 -
        moment s (Disc.curve (Disc.copy s) (1 / 3) ψ) ψ 3 0) /
        Real.sqrt (power s (Disc.curve (Disc.copy s) (1 / 3) ψ)) := by
  have hx := curve_inside line ψ
  have hΞ := map_curve line ψ
  generalize Disc.curve (Disc.copy s) (1 / 3) ψ = x at hx hΞ ⊢
  have r0 : Real.sqrt (power s x) ≠ 0 := (Real.sqrt_pos.mpr (power_pos_of_pos line hx)).ne'
  have ha : shift s (lift s (Complex.exp (((ψ / 2 : ℝ) : ℂ) * Complex.I))) =
      (Real.sqrt (power s x) : ℂ) * Complex.exp (((ψ / 2 : ℝ) : ℂ) * Complex.I) *
        (((1 / Real.sqrt (power s x) : ℝ) : ℂ) + ((0 : ℝ) : ℂ) * Complex.I) := by
    rw [shift_lift line]
    have : (Real.sqrt (power s x) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr r0
    push_cast
    field_simp
    ring
  rw [margin_fderiv line hx, linear_frame line hx hΞ ha, hΞ, map_mul, Complex.conj_ofReal,
    show ∀ (r : ℂ) (e X : ℂ), r * conj e * (e * X) = r * (conj e * e) * X from
      fun _ _ _ => by ring, conj_exp_mul, mul_one]
  generalize moment s x ψ 3 0 = m30
  generalize moment s x ψ 2 1 = m21
  generalize moment s x ψ 1 2 = m12
  generalize moment s x ψ 0 3 = m03
  simp [Complex.mul_re, Complex.mul_im]
  field_simp

end

end Max.Hypotheses.PolyMax.Offplane.Triangle

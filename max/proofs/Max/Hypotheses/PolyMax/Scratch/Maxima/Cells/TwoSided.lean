import Max.Hypotheses.PolyMax.Offplane.Side.Source
import Max.Hypotheses.PolyMax.Scratch.Maxima.Cells.Wall
import Max.Hypotheses.PolyMax.Scratch.Maxima.Cells.Circle

/-! # The support certificate for sources on both sides: three atoms with signed coefficients

The cone: `Φ(u) = ∑ₖ qₖ (λᵏ_a u_a⁻² + λᵏ_b u_b⁻² + λᵏ_c)^(-1/2)` with masses `qₖ ≥ 0` and real
coefficients of any sign, at points `u`, `u'` of the positive quadrant where every radicand is
positive. `D(u → u') = Φ(u) + ⟨∇Φ(u), u' - u⟩ - Φ(u')`; the gradient and the Hessian enter by
their formulas, which `hasDerivAt_phi_a`, `hasDerivAt_phi_b`, `hasDerivAt_phi_ab`,
`hasDerivAt_phi_aa` of `Wall.lean` and `hasDerivAt_phi_bb` here prove to be the
derivatives. `hessForm` is the Hessian of `Φ` in the chart, as a quadratic form.

* `three_atom_certificate`: if the Hessian is negative semidefinite at `u` and at `u'`, then
  `D(u → u') ≥ 0` by the quantitative bound and both kernel pairings.
* `source_quantitative`, `three_atom_quantitative`: with no hypothesis on the Hessian,
  `D(u → u') ≥ ∑ₖ qₖ certₖ`, the pairing of `A¹` with the edge weights of `-Hess Φ / 3` at `u`
  plus that of `A²` with the edge weights at `u'` (`cert`, `cert_split`, `edge_form`).
* `strict_certificate`: if the Hessian is negative definite at `u`, negative semidefinite at
  `u'` and `u ≠ u'`, then `D(u → u') > 0` (`pairing_pos_A1`: a definite form on the triangle of
  atoms pairs positively with `A¹` unless the ratios are equal).
* `no_second_maximum`: two distinct points with the same gradient of `Φ` cannot carry a negative
  definite and a negative semidefinite Hessian. So `Φ - ⟨g, u⟩` has at most one nondegenerate
  local maximum.
* `circle_certificate`, `phi_circle`: the functions `Φ_Q` of `Circle.lean`, sources at
  `(ξₖ, ηₖ)` with `ηₖ` of any sign, at two points of the upper half plane where the radicands
  `|x - pₖ|² - 2 ηₖ Q(x)` are positive.
* `L_section`, `phi_section`: the potential of space on a sphere or plane
  `A |X|² + B X₁ + C - X₂ = 0` orthogonal to the plane of the charges is a function of the cone
  in the chart `(1/|X - a|, 1/|X - b|)`, for sources on both sides.

The algebraic parts of C1 and C3 in `reports/Cells.txt`. The proof uses the library's
base and tip kernels, pairings and quantitative one-source certificate directly. -/

namespace Max.Hypotheses.PolyMax.Scratch.Maxima.Cells.TwoSided

open Max.Hypotheses.PolyMax.Offplane.Side
open Max.Hypotheses.PolyMax.Scratch.Maxima.Cells

/-- the ratios `E(x₂)/E(x₁)` of the three atoms `u_a`, `u_b`, `1` -/
noncomputable def rho (ua ub ua' ub' : ℝ) : Fin 3 → ℝ := ![ua' / ua, ub' / ub, 1]

/-- the weights `λᵢ yᵢ(x₁)` of one source, `yᵢ = Eᵢ⁻²` -/
noncomputable def cw (la lb lc ua ub : ℝ) : Fin 3 → ℝ :=
  ![la * (ua⁻¹) ^ 2, lb * (ub⁻¹) ^ 2, lc]

theorem rho_zero (ua ub ua' ub' : ℝ) : rho ua ub ua' ub' 0 = ua' / ua := rfl

theorem rho_one (ua ub ua' ub' : ℝ) : rho ua ub ua' ub' 1 = ub' / ub := rfl

theorem rho_two (ua ub ua' ub' : ℝ) : rho ua ub ua' ub' 2 = 1 := rfl

theorem cw_zero (la lb lc ua ub : ℝ) : cw la lb lc ua ub 0 = la * (ua⁻¹) ^ 2 := rfl

theorem cw_one (la lb lc ua ub : ℝ) : cw la lb lc ua ub 1 = lb * (ub⁻¹) ^ 2 := rfl

theorem cw_two (la lb lc ua ub : ℝ) : cw la lb lc ua ub 2 = lc := rfl

theorem rho_pos {ua ub ua' ub' : ℝ} (ha : 0 < ua) (hb : 0 < ub) (ha' : 0 < ua') (hb' : 0 < ub') :
    ∀ i, 0 < rho ua ub ua' ub' i
  | 0 => div_pos ha' ha
  | 1 => div_pos hb' hb
  | 2 => one_pos

theorem sum_cw (la lb lc ua ub : ℝ) : ∑ i, cw la lb lc ua ub i = Wall.L la lb lc ua ub := by
  unfold Wall.L
  rw [Fin.sum_univ_three, cw_zero, cw_one, cw_two]

theorem cw_rho_zero {ua : ℝ} (ha : ua ≠ 0) (la lb lc ub ua' ub' : ℝ) :
    cw la lb lc ua ub 0 * (rho ua ub ua' ub' 0)⁻¹ ^ 2 = la * (ua'⁻¹) ^ 2 := by
  have e : ua⁻¹ * (ua / ua') = ua'⁻¹ := by
    rw [div_eq_mul_inv, ← mul_assoc, inv_mul_cancel₀ ha, one_mul]
  rw [cw_zero, rho_zero, inv_div, ← e]
  ring

theorem cw_rho_one {ub : ℝ} (hb : ub ≠ 0) (la lb lc ua ua' ub' : ℝ) :
    cw la lb lc ua ub 1 * (rho ua ub ua' ub' 1)⁻¹ ^ 2 = lb * (ub'⁻¹) ^ 2 := by
  have e : ub⁻¹ * (ub / ub') = ub'⁻¹ := by
    rw [div_eq_mul_inv, ← mul_assoc, inv_mul_cancel₀ hb, one_mul]
  rw [cw_one, rho_one, inv_div, ← e]
  ring

theorem cw_rho_two (la lb lc ua ub ua' ub' : ℝ) :
    cw la lb lc ua ub 2 * (rho ua ub ua' ub' 2)⁻¹ ^ 2 = lc := by
  rw [cw_two, rho_two]
  ring

theorem sum_cw_rho {ua ub : ℝ} (ha : ua ≠ 0) (hb : ub ≠ 0) (la lb lc ua' ub' : ℝ) :
    ∑ i, cw la lb lc ua ub i * (rho ua ub ua' ub' i)⁻¹ ^ 2 = Wall.L la lb lc ua' ub' := by
  unfold Wall.L
  rw [Fin.sum_univ_three, cw_rho_zero ha, cw_rho_one hb, cw_rho_two]

/-- `∂²φ/∂u_b² = -3 λ_b u_b⁻⁴ l^(-3/2) + 3 λ_b² u_b⁻⁶ l^(-5/2)`: the derivative in `u_b` of the
formula for `∂φ/∂u_b` (the mirror of `Wall.hasDerivAt_phi_aa`) -/
theorem hasDerivAt_phi_bb (la lb lc : ℝ) {ua ub : ℝ} (hb : ub ≠ 0)
    (hL : 0 < Wall.L la lb lc ua ub) :
    HasDerivAt (fun v => lb * (v⁻¹) ^ 3 * Wall.phi la lb lc ua v ^ 3)
      (-3 * lb * (ub⁻¹) ^ 4 * Wall.phi la lb lc ua ub ^ 3
        + 3 * lb ^ 2 * (ub⁻¹) ^ 6 * Wall.phi la lb lc ua ub ^ 5) ub := by
  have h1 := ((hasDerivAt_inv hb).fun_pow 3).const_mul lb
  have h := h1.mul ((Wall.hasDerivAt_phi_b la lb lc hb hL).fun_pow 3)
  exact h.congr_deriv (by norm_num; field_simp)

variable {κ : Type*} [Fintype κ]

/-- **The Hessian of `Φ = ∑ₖ qₖ φₖ` in the chart**, as a quadratic form in `(v_a, v_b)`: the
entries are the second derivatives of `Wall.lean` (`hasDerivAt_phi_aa`, `hasDerivAt_phi_ab`) and
`hasDerivAt_phi_bb`. -/
noncomputable def hessForm (q la lb lc : κ → ℝ) (ua ub va vb : ℝ) : ℝ :=
  ∑ k, q k * ((-3 * la k * (ua⁻¹) ^ 4 * Wall.phi (la k) (lb k) (lc k) ua ub ^ 3
        + 3 * la k ^ 2 * (ua⁻¹) ^ 6 * Wall.phi (la k) (lb k) (lc k) ua ub ^ 5) * va ^ 2
      + 2 * (3 * la k * lb k * (ua⁻¹) ^ 3 * (ub⁻¹) ^ 3
        * Wall.phi (la k) (lb k) (lc k) ua ub ^ 5) * va * vb
      + (-3 * lb k * (ub⁻¹) ^ 4 * Wall.phi (la k) (lb k) (lc k) ua ub ^ 3
        + 3 * lb k ^ 2 * (ub⁻¹) ^ 6 * Wall.phi (la k) (lb k) (lc k) ua ub ^ 5) * vb ^ 2)

private theorem swap {ι : Type*} [Fintype ι] (q : κ → ℝ) (w : κ → ι → ι → ℝ) (D : ι → ι → ℝ) :
    ∑ k, q k * (∑ i, ∑ j, w k i j * D i j) = ∑ i, ∑ j, (∑ k, q k * w k i j) * D i j := by
  simp only [Finset.mul_sum, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun k _ => by ring

/-- **The graph form of one source is its Hessian in the chart.** With the edge weights
`cᵢ cⱼ l^(-5/2)` on the triangle of atoms, `∑ᵢⱼ wᵢⱼ (dᵢ - dⱼ)² = -(2/3) Hess φ (v, v)` at
`v = (u_a (d_a - d_c), u_b (d_b - d_c))`. -/
theorem source_form (la lb lc ua ub ra rb p : ℝ) (hA : ua * ra = 1) (hB : ub * rb = 1)
    (key : p ^ 2 * (la * ra ^ 2 + lb * rb ^ 2 + lc) = 1) (c : Fin 3 → ℝ)
    (h0 : c 0 = la * ra ^ 2) (h1 : c 1 = lb * rb ^ 2) (h2 : c 2 = lc) (d : Fin 3 → ℝ) :
    ∑ i, ∑ j, c i * c j * p ^ 5 * (d i - d j) ^ 2
      = -(2 / 3) * ((-3 * la * ra ^ 4 * p ^ 3 + 3 * la ^ 2 * ra ^ 6 * p ^ 5)
            * (ua * (d 0 - d 2)) ^ 2
          + 2 * (3 * la * lb * ra ^ 3 * rb ^ 3 * p ^ 5) * (ua * (d 0 - d 2)) * (ub * (d 1 - d 2))
          + (-3 * lb * rb ^ 4 * p ^ 3 + 3 * lb ^ 2 * rb ^ 6 * p ^ 5)
            * (ub * (d 1 - d 2)) ^ 2) := by
  have hab := Wall.W_ab_alg la lb ua ub ra rb p hA hB
  have hac := Wall.W_ac_alg la lb lc ua ub ra rb p hA hB key
  have hbc := Wall.W_ac_alg lb la lc ub ua rb ra p hB hA (by linear_combination key)
  simp only [Fin.sum_univ_three, h0, h1, h2]
  linear_combination (-2 * (d 0 - d 1) ^ 2) * hab + (-2 * (d 0 - d 2) ^ 2) * hac
    + (-2 * (d 1 - d 2) ^ 2) * hbc

/-- the graph form of the weights at the first point is `-(2/3)` times the Hessian there -/
theorem form_first (q la lb lc : κ → ℝ) {ua ub : ℝ} (ha : ua ≠ 0) (hb : ub ≠ 0)
    (hL : ∀ k, 0 < Wall.L (la k) (lb k) (lc k) ua ub) (d : Fin 3 → ℝ) :
    ∑ i, ∑ j, (∑ k, q k * (cw (la k) (lb k) (lc k) ua ub i * cw (la k) (lb k) (lc k) ua ub j
        / Real.sqrt (∑ i, cw (la k) (lb k) (lc k) ua ub i) ^ 5)) * (d i - d j) ^ 2
      = -(2 / 3) * hessForm q la lb lc ua ub (ua * (d 0 - d 2)) (ub * (d 1 - d 2)) := by
  have sw := swap q (fun k i j => cw (la k) (lb k) (lc k) ua ub i * cw (la k) (lb k) (lc k) ua ub j
      / Real.sqrt (∑ i, cw (la k) (lb k) (lc k) ua ub i) ^ 5) (fun i j => (d i - d j) ^ 2)
  beta_reduce at sw
  rw [← sw, hessForm, Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  have e := source_form (la k) (lb k) (lc k) ua ub ua⁻¹ ub⁻¹
    (Wall.phi (la k) (lb k) (lc k) ua ub) (mul_inv_cancel₀ ha) (mul_inv_cancel₀ hb)
    (Wall.phi_sq_mul (la k) (lb k) (lc k) (hL k)) (cw (la k) (lb k) (lc k) ua ub) rfl rfl rfl d
  have t : ∀ i j : Fin 3, cw (la k) (lb k) (lc k) ua ub i * cw (la k) (lb k) (lc k) ua ub j
        / Real.sqrt (∑ i, cw (la k) (lb k) (lc k) ua ub i) ^ 5 * (d i - d j) ^ 2
      = cw (la k) (lb k) (lc k) ua ub i * cw (la k) (lb k) (lc k) ua ub j
        * Wall.phi (la k) (lb k) (lc k) ua ub ^ 5 * (d i - d j) ^ 2 := by
    intro i j
    rw [sum_cw, Wall.phi]
    ring
  simp only [t]
  rw [e]
  ring

/-- the graph form of the weights at the second point is `-(2/3)` times the Hessian there -/
theorem form_second (q la lb lc : κ → ℝ) {ua ub ua' ub' : ℝ} (ha : ua ≠ 0) (hb : ub ≠ 0)
    (ha' : ua' ≠ 0) (hb' : ub' ≠ 0)
    (hL' : ∀ k, 0 < Wall.L (la k) (lb k) (lc k) ua' ub') (d : Fin 3 → ℝ) :
    ∑ i, ∑ j, (∑ k, q k * (cw (la k) (lb k) (lc k) ua ub i * cw (la k) (lb k) (lc k) ua ub j
        * ((rho ua ub ua' ub' i)⁻¹ ^ 2 * (rho ua ub ua' ub' j)⁻¹ ^ 2)
        / Real.sqrt (∑ i, cw (la k) (lb k) (lc k) ua ub i * (rho ua ub ua' ub' i)⁻¹ ^ 2) ^ 5))
          * (d i - d j) ^ 2
      = -(2 / 3) * hessForm q la lb lc ua' ub' (ua' * (d 0 - d 2)) (ub' * (d 1 - d 2)) := by
  have sw := swap q (fun k i j => cw (la k) (lb k) (lc k) ua ub i * cw (la k) (lb k) (lc k) ua ub j
      * ((rho ua ub ua' ub' i)⁻¹ ^ 2 * (rho ua ub ua' ub' j)⁻¹ ^ 2)
      / Real.sqrt (∑ i, cw (la k) (lb k) (lc k) ua ub i * (rho ua ub ua' ub' i)⁻¹ ^ 2) ^ 5)
    (fun i j => (d i - d j) ^ 2)
  beta_reduce at sw
  rw [← sw, hessForm, Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  have e := source_form (la k) (lb k) (lc k) ua' ub' ua'⁻¹ ub'⁻¹
    (Wall.phi (la k) (lb k) (lc k) ua' ub') (mul_inv_cancel₀ ha') (mul_inv_cancel₀ hb')
    (Wall.phi_sq_mul (la k) (lb k) (lc k) (hL' k))
    (fun i => cw (la k) (lb k) (lc k) ua ub i * (rho ua ub ua' ub' i)⁻¹ ^ 2)
    (cw_rho_zero ha _ _ _ _ _ _) (cw_rho_one hb _ _ _ _ _ _) (cw_rho_two _ _ _ _ _ _ _) d
  beta_reduce at e
  have t : ∀ i j : Fin 3, cw (la k) (lb k) (lc k) ua ub i * cw (la k) (lb k) (lc k) ua ub j
        * ((rho ua ub ua' ub' i)⁻¹ ^ 2 * (rho ua ub ua' ub' j)⁻¹ ^ 2)
        / Real.sqrt (∑ i, cw (la k) (lb k) (lc k) ua ub i * (rho ua ub ua' ub' i)⁻¹ ^ 2) ^ 5
          * (d i - d j) ^ 2
      = cw (la k) (lb k) (lc k) ua ub i * (rho ua ub ua' ub' i)⁻¹ ^ 2
        * (cw (la k) (lb k) (lc k) ua ub j * (rho ua ub ua' ub' j)⁻¹ ^ 2)
        * Wall.phi (la k) (lb k) (lc k) ua' ub' ^ 5 * (d i - d j) ^ 2 := by
    intro i j
    rw [sum_cw_rho ha hb, Wall.phi]
    ring
  simp only [t]
  rw [e]
  ring

/-! ## The quantitative form: the defect dominates the two pairings -/

theorem A1_self (x : ℝ) : baseKernel x x = 0 := by
  unfold baseKernel
  rw [sub_self]
  ring

theorem A2_self (x : ℝ) : tipKernel x x = 0 := by
  unfold tipKernel
  rw [sub_self]
  ring

theorem A1_comm (x y : ℝ) : baseKernel x y = baseKernel y x := by
  unfold baseKernel hom4
  ring

theorem A2_comm (x y : ℝ) : tipKernel x y = tipKernel y x := by
  unfold tipKernel hom4
  ring

/-- a symmetric kernel that vanishes on the diagonal, summed over the triangle of atoms -/
theorem fin3_pairing (c ρ : Fin 3 → ℝ) (K : ℝ → ℝ → ℝ) (hself : ∀ x, K x x = 0)
    (hcomm : ∀ x y, K x y = K y x) :
    ∑ i, ∑ j, c i * c j * K (ρ i) (ρ j)
      = 2 * (c 0 * c 1 * K (ρ 0) (ρ 1) + c 0 * c 2 * K (ρ 0) (ρ 2)
        + c 1 * c 2 * K (ρ 1) (ρ 2)) := by
  simp only [Fin.sum_univ_three, hself]
  rw [hcomm (ρ 1) (ρ 0), hcomm (ρ 2) (ρ 0), hcomm (ρ 2) (ρ 1)]
  ring

/-- the edge weight `W_ab = u_a u_b φ_ab / 3` of one source -/
noncomputable def wab (la lb lc ua ub : ℝ) : ℝ :=
  ua * ub * (3 * la * lb * (ua⁻¹) ^ 3 * (ub⁻¹) ^ 3 * Wall.phi la lb lc ua ub ^ 5) / 3

/-- the edge weight `W_ac = -u_a (u_a φ_aa + u_b φ_ab) / 3` of one source -/
noncomputable def wac (la lb lc ua ub : ℝ) : ℝ :=
  -(ua * (ua * (-3 * la * (ua⁻¹) ^ 4 * Wall.phi la lb lc ua ub ^ 3
        + 3 * la ^ 2 * (ua⁻¹) ^ 6 * Wall.phi la lb lc ua ub ^ 5)
      + ub * (3 * la * lb * (ua⁻¹) ^ 3 * (ub⁻¹) ^ 3 * Wall.phi la lb lc ua ub ^ 5))) / 3

/-- the edge weight `W_bc = -u_b (u_a φ_ab + u_b φ_bb) / 3` of one source -/
noncomputable def wbc (la lb lc ua ub : ℝ) : ℝ :=
  -(ub * (ua * (3 * la * lb * (ua⁻¹) ^ 3 * (ub⁻¹) ^ 3 * Wall.phi la lb lc ua ub ^ 5)
      + ub * (-3 * lb * (ub⁻¹) ^ 4 * Wall.phi la lb lc ua ub ^ 3
        + 3 * lb ^ 2 * (ub⁻¹) ^ 6 * Wall.phi la lb lc ua ub ^ 5))) / 3

theorem wab_eq (la lb lc : ℝ) {ua ub : ℝ} (ha : ua ≠ 0) (hb : ub ≠ 0) :
    wab la lb lc ua ub = la * (ua⁻¹) ^ 2 * (lb * (ub⁻¹) ^ 2) * Wall.phi la lb lc ua ub ^ 5 :=
  Wall.W_ab la lb lc ha hb

theorem wac_eq (la lb lc : ℝ) {ua ub : ℝ} (ha : ua ≠ 0) (hb : ub ≠ 0)
    (hL : 0 < Wall.L la lb lc ua ub) :
    wac la lb lc ua ub = la * (ua⁻¹) ^ 2 * lc * Wall.phi la lb lc ua ub ^ 5 :=
  Wall.W_ac la lb lc ha hb hL

theorem wbc_eq (la lb lc : ℝ) {ua ub : ℝ} (ha : ua ≠ 0) (hb : ub ≠ 0)
    (hL : 0 < Wall.L la lb lc ua ub) :
    wbc la lb lc ua ub = lb * (ub⁻¹) ^ 2 * lc * Wall.phi la lb lc ua ub ^ 5 := by
  have key := Wall.phi_sq_mul la lb lc hL
  unfold Wall.L at key
  have h := Wall.W_ac_alg lb la lc ub ua ub⁻¹ ua⁻¹ (Wall.phi la lb lc ua ub)
    (mul_inv_cancel₀ hb) (mul_inv_cancel₀ ha) (by linear_combination key)
  unfold wbc
  linear_combination h

/-- the certificate of one source: `A¹` against the edge weights at `u`, `A²` against those at
`u'`, at the ratios `(u_a'/u_a, u_b'/u_b, 1)` -/
noncomputable def cert (la lb lc ua ub ua' ub' : ℝ) : ℝ :=
  baseKernel (ua' / ua) (ub' / ub) * wab la lb lc ua ub
    + baseKernel (ua' / ua) 1 * wac la lb lc ua ub
    + baseKernel (ub' / ub) 1 * wbc la lb lc ua ub
    + tipKernel (ua' / ua) (ub' / ub) * wab la lb lc ua' ub'
    + tipKernel (ua' / ua) 1 * wac la lb lc ua' ub'
    + tipKernel (ub' / ub) 1 * wbc la lb lc ua' ub'

/-- **Theorem A for one three-atom source, in the chart**, coefficients of any sign: the defect
`φ(u) + ⟨∇φ(u), u' - u⟩ - φ(u')` is at least the certificate. No sign of the Hessian is used. -/
theorem source_quantitative (la lb lc : ℝ) {ua ub ua' ub' : ℝ} (ha : 0 < ua) (hb : 0 < ub)
    (ha' : 0 < ua') (hb' : 0 < ub') (hL : 0 < Wall.L la lb lc ua ub)
    (hL' : 0 < Wall.L la lb lc ua' ub') :
    cert la lb lc ua ub ua' ub'
      ≤ Wall.phi la lb lc ua ub
        + la * (ua⁻¹) ^ 3 * Wall.phi la lb lc ua ub ^ 3 * (ua' - ua)
        + lb * (ub⁻¹) ^ 3 * Wall.phi la lb lc ua ub ^ 3 * (ub' - ub)
        - Wall.phi la lb lc ua' ub' := by
  have h1 : 0 < ∑ i, cw la lb lc ua ub i := by
    rw [sum_cw]
    exact hL
  have h2 : 0 < ∑ i, cw la lb lc ua ub i * (rho ua ub ua' ub' i)⁻¹ ^ 2 := by
    rw [sum_cw_rho ha.ne' hb.ne']
    exact hL'
  have s := source_certificate (rho ua ub ua' ub') (cw la lb lc ua ub)
    (rho_pos ha hb ha' hb') h1 h2
  have p1 := fin3_pairing (cw la lb lc ua ub) (rho ua ub ua' ub') baseKernel A1_self A1_comm
  have p2 := fin3_pairing (fun i => cw la lb lc ua ub i * (rho ua ub ua' ub' i)⁻¹ ^ 2)
    (rho ua ub ua' ub') tipKernel A2_self A2_comm
  beta_reduce at p2
  have p2' : ∑ i, ∑ j, cw la lb lc ua ub i * cw la lb lc ua ub j
        * ((rho ua ub ua' ub' i)⁻¹ ^ 2 * (rho ua ub ua' ub' j)⁻¹ ^ 2
          * tipKernel (rho ua ub ua' ub' i) (rho ua ub ua' ub' j))
      = ∑ i, ∑ j, cw la lb lc ua ub i * (rho ua ub ua' ub' i)⁻¹ ^ 2
        * (cw la lb lc ua ub j * (rho ua ub ua' ub' j)⁻¹ ^ 2)
        * tipKernel (rho ua ub ua' ub' i) (rho ua ub ua' ub' j) :=
    Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
  rw [p1, p2', p2, sum_cw, sum_cw_rho ha.ne' hb.ne', cw_rho_zero ha.ne', cw_rho_one hb.ne',
    cw_rho_two, Fin.sum_univ_three, cw_zero, cw_one, cw_two, rho_zero, rho_one, rho_two] at s
  unfold cert
  rw [wab_eq la lb lc ha.ne' hb.ne', wac_eq la lb lc ha.ne' hb.ne' hL,
    wbc_eq la lb lc ha.ne' hb.ne' hL, wab_eq la lb lc ha'.ne' hb'.ne',
    wac_eq la lb lc ha'.ne' hb'.ne' hL', wbc_eq la lb lc ha'.ne' hb'.ne' hL',
    Wall.defect_formula la lb lc ha.ne' hb.ne' hL]
  refine le_of_eq_of_le ?_ (le_of_le_of_eq s ?_)
  · unfold Wall.phi
    ring
  · unfold Wall.phi
    ring

/-- **The quantitative certificate for three atoms with signed coefficients.** For
`Φ = ∑ₖ qₖ φₖ`, `qₖ ≥ 0`: `D_Φ(u → u') ≥ ∑ₖ qₖ certₖ`. The right side is linear in the edge
weights, so it is the certificate of `Φ`: `A¹` against the edge weights of `-Hess Φ / 3` at `u`
plus `A²` against those at `u'`. -/
theorem three_atom_quantitative (q la lb lc : κ → ℝ) (hq : ∀ k, 0 ≤ q k)
    {ua ub ua' ub' : ℝ} (ha : 0 < ua) (hb : 0 < ub) (ha' : 0 < ua') (hb' : 0 < ub')
    (hL : ∀ k, 0 < Wall.L (la k) (lb k) (lc k) ua ub)
    (hL' : ∀ k, 0 < Wall.L (la k) (lb k) (lc k) ua' ub') :
    ∑ k, q k * cert (la k) (lb k) (lc k) ua ub ua' ub'
      ≤ ∑ k, q k * (Wall.phi (la k) (lb k) (lc k) ua ub
        + la k * (ua⁻¹) ^ 3 * Wall.phi (la k) (lb k) (lc k) ua ub ^ 3 * (ua' - ua)
        + lb k * (ub⁻¹) ^ 3 * Wall.phi (la k) (lb k) (lc k) ua ub ^ 3 * (ub' - ub)
        - Wall.phi (la k) (lb k) (lc k) ua' ub') :=
  Finset.sum_le_sum fun k _ => mul_le_mul_of_nonneg_left
    (source_quantitative (la k) (lb k) (lc k) ha hb ha' hb' (hL k) (hL' k)) (hq k)

/-! ## The strict form -/

/-- three numbers as a function on the atoms -/
def vec3 (a b c : ℝ) : Fin 3 → ℝ := ![a, b, c]

/-- symmetric weights on the triangle of atoms -/
def tri (a b c : ℝ) : Fin 3 → Fin 3 → ℝ := ![![0, a, b], ![a, 0, c], ![b, c, 0]]

theorem vec3_pos {a b : ℝ} (ha : 0 < a) (hb : 0 < b) : ∀ i, 0 < vec3 a b 1 i
  | 0 => ha
  | 1 => hb
  | 2 => one_pos

theorem tri_sum (a b c : ℝ) (D : Fin 3 → Fin 3 → ℝ) :
    ∑ i, ∑ j, tri a b c i j * D i j
      = a * (D 0 1 + D 1 0) + b * (D 0 2 + D 2 0) + c * (D 1 2 + D 2 1) := by
  simp only [Fin.sum_univ_three]
  show (0 : ℝ) * D 0 0 + a * D 0 1 + b * D 0 2 + (a * D 1 0 + 0 * D 1 1 + c * D 1 2)
    + (b * D 2 0 + c * D 2 1 + 0 * D 2 2) = _
  ring

theorem tri_graph (a b c : ℝ) (d : Fin 3 → ℝ) :
    ∑ i, ∑ j, tri a b c i j * (d i - d j) ^ 2
      = 2 * (a * ((d 0 - d 2) - (d 1 - d 2)) ^ 2 + b * (d 0 - d 2) ^ 2
        + c * (d 1 - d 2) ^ 2) := by
  have h := tri_sum a b c (fun i j => (d i - d j) ^ 2)
  beta_reduce at h
  rw [h]
  ring

theorem tri_A1 (a b c ρa ρb : ℝ) :
    ∑ i, ∑ j, tri a b c i j * baseKernel (vec3 ρa ρb 1 i) (vec3 ρa ρb 1 j)
      = 2 * (baseKernel ρa ρb * a + baseKernel ρa 1 * b + baseKernel ρb 1 * c) := by
  have h := tri_sum a b c (fun i j => baseKernel (vec3 ρa ρb 1 i) (vec3 ρa ρb 1 j))
  beta_reduce at h
  rw [h]
  show a * (baseKernel ρa ρb + baseKernel ρb ρa) + b * (baseKernel ρa 1 + baseKernel 1 ρa)
    + c * (baseKernel ρb 1 + baseKernel 1 ρb) = _
  rw [A1_comm ρb ρa, A1_comm 1 ρa, A1_comm 1 ρb]
  ring

theorem tri_A2 (a b c ρa ρb : ℝ) :
    ∑ i, ∑ j, tri a b c i j * tipKernel (vec3 ρa ρb 1 i) (vec3 ρa ρb 1 j)
      = 2 * (tipKernel ρa ρb * a + tipKernel ρa 1 * b + tipKernel ρb 1 * c) := by
  have h := tri_sum a b c (fun i j => tipKernel (vec3 ρa ρb 1 i) (vec3 ρa ρb 1 j))
  beta_reduce at h
  rw [h]
  show a * (tipKernel ρa ρb + tipKernel ρb ρa) + b * (tipKernel ρa 1 + tipKernel 1 ρa)
    + c * (tipKernel ρb 1 + tipKernel 1 ρb) = _
  rw [A2_comm ρb ρa, A2_comm 1 ρa, A2_comm 1 ρb]
  ring

/-- `A¹` pairs nonnegatively with a nonnegative form on the triangle, in three numbers -/
theorem pairing_nonneg_A1 {ρa ρb : ℝ} (hρa : 0 < ρa) (hρb : 0 < ρb) (a b c : ℝ)
    (hW : ∀ x y : ℝ, 0 ≤ a * (x - y) ^ 2 + b * x ^ 2 + c * y ^ 2) :
    0 ≤ baseKernel ρa ρb * a + baseKernel ρa 1 * b + baseKernel ρb 1 * c := by
  have h := baseKernel_pairing (vec3 ρa ρb 1) (vec3_pos hρa hρb) (tri a b c) (fun d => by
    rw [tri_graph]
    have := hW (d 0 - d 2) (d 1 - d 2)
    linarith)
  rw [tri_A1] at h
  linarith

/-- `A²` pairs nonnegatively with a nonnegative form on the triangle, in three numbers -/
theorem pairing_nonneg_A2 {ρa ρb : ℝ} (hρa : 0 < ρa) (hρb : 0 < ρb) (a b c : ℝ)
    (hW : ∀ x y : ℝ, 0 ≤ a * (x - y) ^ 2 + b * x ^ 2 + c * y ^ 2) :
    0 ≤ tipKernel ρa ρb * a + tipKernel ρa 1 * b + tipKernel ρb 1 * c := by
  have h := tipKernel_pairing (vec3 ρa ρb 1) (vec3_pos hρa hρb) (tri a b c) (fun d => by
    rw [tri_graph]
    have := hW (d 0 - d 2) (d 1 - d 2)
    linarith)
  rw [tri_A2] at h
  linarith

theorem A1_pos {x y : ℝ} (hx : 0 < x) (hy : 0 < y) (h : x ≠ y) : 0 < baseKernel x y := by
  have hS := hom4_pos hx hy
  have hd : 0 < (x - y) ^ 2 :=
    lt_of_le_of_ne (sq_nonneg _) (Ne.symm (pow_ne_zero 2 (sub_ne_zero.mpr h)))
  have h2 : 0 < (x + y) * (2 * x ^ 2 + x * y + 2 * y ^ 2) / (2 * hom4 x y) := by positivity
  have e : baseKernel x y
      = (x - y) ^ 2 * ((x + y) * (2 * x ^ 2 + x * y + 2 * y ^ 2) / (2 * hom4 x y)) := by
    unfold baseKernel
    ring
  rw [e]
  exact mul_pos hd h2

/-- **A positive definite form on the triangle pairs positively with `A¹`** unless the three
ratios are equal: with `ε` the determinant over the trace of its matrix, the form minus
`ε (x² + y²)` is still nonnegative, so the pairing is at least `ε (A¹(ρ_a, 1) + A¹(ρ_b, 1))`. -/
theorem pairing_pos_A1 {ρa ρb : ℝ} (hρa : 0 < ρa) (hρb : 0 < ρb) (a b c : ℝ)
    (hW : ∀ x y : ℝ, (x, y) ≠ (0, 0) → 0 < a * (x - y) ^ 2 + b * x ^ 2 + c * y ^ 2)
    (hne : ρa ≠ 1 ∨ ρb ≠ 1) :
    0 < baseKernel ρa ρb * a + baseKernel ρa 1 * b + baseKernel ρb 1 * c := by
  have h11 : 0 < a + b := by
    have h := hW 1 0 (by simp)
    have e : a * ((1 : ℝ) - 0) ^ 2 + b * 1 ^ 2 + c * 0 ^ 2 = a + b := by ring
    rw [e] at h
    exact h
  have h22 : 0 < a + c := by
    have h := hW 0 1 (by simp)
    have e : a * ((0 : ℝ) - 1) ^ 2 + b * 0 ^ 2 + c * 1 ^ 2 = a + c := by ring
    rw [e] at h
    exact h
  have hdet : 0 < (a + b) * (a + c) - a ^ 2 := by
    have h := hW (a + c) a (by
      intro h
      rw [Prod.mk.injEq] at h
      linarith [h.1])
    have e : a * ((a + c) - a) ^ 2 + b * (a + c) ^ 2 + c * a ^ 2
        = (a + c) * ((a + b) * (a + c) - a ^ 2) := by ring
    rw [e] at h
    exact (mul_pos_iff_of_pos_left h22).mp h
  have htr : 0 < (a + b) + (a + c) := add_pos h11 h22
  obtain ⟨ε, hε⟩ : ∃ ε : ℝ, ε * ((a + b) + (a + c)) = (a + b) * (a + c) - a ^ 2 :=
    ⟨((a + b) * (a + c) - a ^ 2) / ((a + b) + (a + c)), div_mul_cancel₀ _ htr.ne'⟩
  have hεpos : 0 < ε := by
    have h : 0 < ε * ((a + b) + (a + c)) := by
      rw [hε]
      exact hdet
    exact (mul_pos_iff_of_pos_right htr).mp h
  have ham : (a + b - ε) * ((a + b) + (a + c)) = (a + b) ^ 2 + a ^ 2 := by
    linear_combination (-1 : ℝ) * hε
  have hampos : 0 < a + b - ε := by
    have h : 0 < (a + b - ε) * ((a + b) + (a + c)) := by
      rw [ham]
      exact add_pos_of_pos_of_nonneg (pow_pos h11 2) (sq_nonneg a)
    exact (mul_pos_iff_of_pos_right htr).mp h
  have hpsd : ∀ x y : ℝ, 0 ≤ a * (x - y) ^ 2 + (b - ε) * x ^ 2 + (c - ε) * y ^ 2 := by
    intro x y
    have key : (a + b - ε) * (a * (x - y) ^ 2 + (b - ε) * x ^ 2 + (c - ε) * y ^ 2)
        = ((a + b - ε) * x - a * y) ^ 2 + ε ^ 2 * y ^ 2 := by
      linear_combination (-(y ^ 2)) * hε
    have h : 0 ≤ (a + b - ε) * (a * (x - y) ^ 2 + (b - ε) * x ^ 2 + (c - ε) * y ^ 2) := by
      rw [key]
      positivity
    exact (mul_nonneg_iff_of_pos_left hampos).mp h
  have p := pairing_nonneg_A1 hρa hρb a (b - ε) (c - ε) hpsd
  have hpos : 0 < baseKernel ρa 1 + baseKernel ρb 1 := by
    rcases hne with h | h
    · linarith [A1_pos hρa one_pos h, baseKernel_nonneg hρb one_pos]
    · linarith [A1_pos hρb one_pos h, baseKernel_nonneg hρa one_pos]
  linarith [mul_pos hεpos hpos]

/-- the form of the summed edge weights is `-1/3` of the Hessian of `Φ` in the chart -/
theorem edge_form (q la lb lc : κ → ℝ) (ua ub x y : ℝ) :
    (∑ k, q k * wab (la k) (lb k) (lc k) ua ub) * (x - y) ^ 2
      + (∑ k, q k * wac (la k) (lb k) (lc k) ua ub) * x ^ 2
      + (∑ k, q k * wbc (la k) (lb k) (lc k) ua ub) * y ^ 2
      = -(1 / 3) * hessForm q la lb lc ua ub (ua * x) (ub * y) := by
  simp only [hessForm, wab, wac, wbc, Finset.sum_mul, Finset.mul_sum, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun k _ => by ring

/-- the certificate of `Φ`, split into the pairings with its edge weights at the two points -/
theorem cert_split (q la lb lc : κ → ℝ) (ua ub ua' ub' : ℝ) :
    ∑ k, q k * cert (la k) (lb k) (lc k) ua ub ua' ub'
      = baseKernel (ua' / ua) (ub' / ub) * (∑ k, q k * wab (la k) (lb k) (lc k) ua ub)
        + baseKernel (ua' / ua) 1 * (∑ k, q k * wac (la k) (lb k) (lc k) ua ub)
        + baseKernel (ub' / ub) 1 * (∑ k, q k * wbc (la k) (lb k) (lc k) ua ub)
        + tipKernel (ua' / ua) (ub' / ub) * (∑ k, q k * wab (la k) (lb k) (lc k) ua' ub')
        + tipKernel (ua' / ua) 1 * (∑ k, q k * wac (la k) (lb k) (lc k) ua' ub')
        + tipKernel (ub' / ub) 1 * (∑ k, q k * wbc (la k) (lb k) (lc k) ua' ub') := by
  simp only [cert, Finset.mul_sum, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun k _ => by ring

/-- **The certificate for three atoms with signed coefficients.** `Φ = ∑ₖ qₖ φₖ`,
`φₖ = (λᵏ_a u_a⁻² + λᵏ_b u_b⁻² + λᵏ_c)^(-1/2)`, `qₖ ≥ 0`, coefficients of any sign, radicands
positive at `u` and `u'`. If the Hessian of `Φ` in the chart is negative semidefinite at both
points, then `Φ(u) + ⟨∇Φ(u), u' - u⟩ - Φ(u') ≥ 0`. -/
theorem three_atom_certificate (q la lb lc : κ → ℝ) (hq : ∀ k, 0 ≤ q k)
    {ua ub ua' ub' : ℝ} (ha : 0 < ua) (hb : 0 < ub) (ha' : 0 < ua') (hb' : 0 < ub')
    (hL : ∀ k, 0 < Wall.L (la k) (lb k) (lc k) ua ub)
    (hL' : ∀ k, 0 < Wall.L (la k) (lb k) (lc k) ua' ub')
    (hH : ∀ va vb : ℝ, hessForm q la lb lc ua ub va vb ≤ 0)
    (hH' : ∀ va vb : ℝ, hessForm q la lb lc ua' ub' va vb ≤ 0) :
    0 ≤ ∑ k, q k * (Wall.phi (la k) (lb k) (lc k) ua ub
        + la k * (ua⁻¹) ^ 3 * Wall.phi (la k) (lb k) (lc k) ua ub ^ 3 * (ua' - ua)
        + lb k * (ub⁻¹) ^ 3 * Wall.phi (la k) (lb k) (lc k) ua ub ^ 3 * (ub' - ub)
        - Wall.phi (la k) (lb k) (lc k) ua' ub') := by
  have h := three_atom_quantitative q la lb lc hq ha hb ha' hb' hL hL'
  rw [cert_split] at h
  have hρa := div_pos ha' ha
  have hρb := div_pos hb' hb
  have c1 := pairing_nonneg_A1 hρa hρb
    (∑ k, q k * wab (la k) (lb k) (lc k) ua ub)
    (∑ k, q k * wac (la k) (lb k) (lc k) ua ub)
    (∑ k, q k * wbc (la k) (lb k) (lc k) ua ub) (fun x y => by
      rw [edge_form]
      linarith [hH (ua * x) (ub * y)])
  have c2 := pairing_nonneg_A2 hρa hρb
    (∑ k, q k * wab (la k) (lb k) (lc k) ua' ub')
    (∑ k, q k * wac (la k) (lb k) (lc k) ua' ub')
    (∑ k, q k * wbc (la k) (lb k) (lc k) ua' ub') (fun x y => by
      rw [edge_form]
      linarith [hH' (ua' * x) (ub' * y)])
  linarith

/-- The strict form of `three_atom_certificate`, as a statement: if moreover the Hessian is
negative definite at `u` and `u' ≠ u`, then `D(u → u') > 0`. Proved below
(`strict_certificate`). -/
def StrictCertificate : Prop :=
  ∀ (κ : Type) [Fintype κ] (q la lb lc : κ → ℝ), (∀ k, 0 ≤ q k) →
    ∀ ua ub ua' ub' : ℝ, 0 < ua → 0 < ub → 0 < ua' → 0 < ub' → (ua, ub) ≠ (ua', ub') →
    (∀ k, 0 < Wall.L (la k) (lb k) (lc k) ua ub) →
    (∀ k, 0 < Wall.L (la k) (lb k) (lc k) ua' ub') →
    (∀ va vb : ℝ, (va, vb) ≠ (0, 0) → hessForm q la lb lc ua ub va vb < 0) →
    (∀ va vb : ℝ, hessForm q la lb lc ua' ub' va vb ≤ 0) →
    0 < ∑ k, q k * (Wall.phi (la k) (lb k) (lc k) ua ub
        + la k * (ua⁻¹) ^ 3 * Wall.phi (la k) (lb k) (lc k) ua ub ^ 3 * (ua' - ua)
        + lb k * (ub⁻¹) ^ 3 * Wall.phi (la k) (lb k) (lc k) ua ub ^ 3 * (ub' - ub)
        - Wall.phi (la k) (lb k) (lc k) ua' ub')

/-- **The strict certificate.** A function `Φ - ⟨g, u⟩` of the cone has at most one
nondegenerate local maximum, and no other critical point where the Hessian is negative
semidefinite: at two such points `D(u → u') + D(u' → u) = 0`. -/
theorem strict_certificate : StrictCertificate := by
  intro κ _ q la lb lc hq ua ub ua' ub' ha hb ha' hb' hne hL hL' hH hH'
  have hquant := three_atom_quantitative q la lb lc hq ha hb ha' hb' hL hL'
  rw [cert_split] at hquant
  have hρa : 0 < ua' / ua := div_pos ha' ha
  have hρb : 0 < ub' / ub := div_pos hb' hb
  have c1 : 0 < baseKernel (ua' / ua) (ub' / ub) * (∑ k, q k * wab (la k) (lb k) (lc k) ua ub)
      + baseKernel (ua' / ua) 1 * (∑ k, q k * wac (la k) (lb k) (lc k) ua ub)
      + baseKernel (ub' / ub) 1 * (∑ k, q k * wbc (la k) (lb k) (lc k) ua ub) := by
    refine pairing_pos_A1 hρa hρb _ _ _ (fun x y hxy => ?_) ?_
    · rw [edge_form]
      have hne' : (ua * x, ub * y) ≠ (0, 0) := by
        intro h
        rw [Prod.mk.injEq] at h
        apply hxy
        rw [Prod.mk.injEq]
        exact ⟨(mul_eq_zero.mp h.1).resolve_left ha.ne',
          (mul_eq_zero.mp h.2).resolve_left hb.ne'⟩
      linarith [hH (ua * x) (ub * y) hne']
    · by_contra hcon
      have h1 : ua' / ua = 1 := by
        by_contra h
        exact hcon (Or.inl h)
      have h2 : ub' / ub = 1 := by
        by_contra h
        exact hcon (Or.inr h)
      apply hne
      rw [Prod.mk.injEq]
      exact ⟨((div_eq_one_iff_eq ha.ne').mp h1).symm, ((div_eq_one_iff_eq hb.ne').mp h2).symm⟩
  have c2 : 0 ≤ tipKernel (ua' / ua) (ub' / ub)
        * (∑ k, q k * wab (la k) (lb k) (lc k) ua' ub')
      + tipKernel (ua' / ua) 1 * (∑ k, q k * wac (la k) (lb k) (lc k) ua' ub')
      + tipKernel (ub' / ub) 1 * (∑ k, q k * wbc (la k) (lb k) (lc k) ua' ub') := by
    refine pairing_nonneg_A2 hρa hρb _ _ _ (fun x y => ?_)
    rw [edge_form]
    linarith [hH' (ua' * x) (ub' * y)]
  linarith

theorem hessForm_zero (q la lb lc : κ → ℝ) (ua ub : ℝ) : hessForm q la lb lc ua ub 0 0 = 0 := by
  simp [hessForm]

/-- **At most one maximum.** Let `Φ = ∑ₖ qₖ φₖ` be a function of the cone and `u ≠ u'` two points
with the same gradient of `Φ` (two critical points of `Φ - ⟨g, u⟩` for the same `g`). Then the
Hessian of `Φ` cannot be negative definite at `u` and negative semidefinite at `u'`: a function
`Φ - ⟨g, u⟩` has at most one nondegenerate local maximum, and beside one no other critical point
with a negative semidefinite Hessian. -/
theorem no_second_maximum {κ : Type} [Fintype κ] (q la lb lc : κ → ℝ) (hq : ∀ k, 0 ≤ q k)
    {ua ub ua' ub' : ℝ} (ha : 0 < ua) (hb : 0 < ub) (ha' : 0 < ua') (hb' : 0 < ub')
    (hne : (ua, ub) ≠ (ua', ub'))
    (hL : ∀ k, 0 < Wall.L (la k) (lb k) (lc k) ua ub)
    (hL' : ∀ k, 0 < Wall.L (la k) (lb k) (lc k) ua' ub')
    (hga : ∑ k, q k * (la k * (ua⁻¹) ^ 3 * Wall.phi (la k) (lb k) (lc k) ua ub ^ 3)
      = ∑ k, q k * (la k * (ua'⁻¹) ^ 3 * Wall.phi (la k) (lb k) (lc k) ua' ub' ^ 3))
    (hgb : ∑ k, q k * (lb k * (ub⁻¹) ^ 3 * Wall.phi (la k) (lb k) (lc k) ua ub ^ 3)
      = ∑ k, q k * (lb k * (ub'⁻¹) ^ 3 * Wall.phi (la k) (lb k) (lc k) ua' ub' ^ 3))
    (hH : ∀ va vb : ℝ, (va, vb) ≠ (0, 0) → hessForm q la lb lc ua ub va vb < 0)
    (hH' : ∀ va vb : ℝ, hessForm q la lb lc ua' ub' va vb ≤ 0) : False := by
  have s1 := strict_certificate κ q la lb lc hq ua ub ua' ub' ha hb ha' hb' hne hL hL' hH hH'
  have hHw : ∀ va vb : ℝ, hessForm q la lb lc ua ub va vb ≤ 0 := by
    intro va vb
    by_cases h : (va, vb) = (0, 0)
    · rw [Prod.mk.injEq] at h
      rw [h.1, h.2, hessForm_zero]
    · exact (hH va vb h).le
  have s2 := three_atom_certificate q la lb lc hq ha' hb' ha hb hL' hL hH' hHw
  have e : (∑ k, q k * (Wall.phi (la k) (lb k) (lc k) ua ub
          + la k * (ua⁻¹) ^ 3 * Wall.phi (la k) (lb k) (lc k) ua ub ^ 3 * (ua' - ua)
          + lb k * (ub⁻¹) ^ 3 * Wall.phi (la k) (lb k) (lc k) ua ub ^ 3 * (ub' - ub)
          - Wall.phi (la k) (lb k) (lc k) ua' ub'))
        + (∑ k, q k * (Wall.phi (la k) (lb k) (lc k) ua' ub'
          + la k * (ua'⁻¹) ^ 3 * Wall.phi (la k) (lb k) (lc k) ua' ub' ^ 3 * (ua - ua')
          + lb k * (ub'⁻¹) ^ 3 * Wall.phi (la k) (lb k) (lc k) ua' ub' ^ 3 * (ub - ub')
          - Wall.phi (la k) (lb k) (lc k) ua ub))
      = ((∑ k, q k * (la k * (ua⁻¹) ^ 3 * Wall.phi (la k) (lb k) (lc k) ua ub ^ 3))
          - ∑ k, q k * (la k * (ua'⁻¹) ^ 3 * Wall.phi (la k) (lb k) (lc k) ua' ub' ^ 3))
          * (ua' - ua)
        + ((∑ k, q k * (lb k * (ub⁻¹) ^ 3 * Wall.phi (la k) (lb k) (lc k) ua ub ^ 3))
          - ∑ k, q k * (lb k * (ub'⁻¹) ^ 3 * Wall.phi (la k) (lb k) (lc k) ua' ub' ^ 3))
          * (ub' - ub) := by
    simp only [← Finset.sum_add_distrib, ← Finset.sum_sub_distrib, Finset.sum_mul]
    exact Finset.sum_congr rfl fun k _ => by ring
  rw [hga, hgb, sub_self, sub_self, zero_mul, zero_mul, add_zero] at e
  linarith

/-! ## Circle functions and sections of space -/

/-- the chart coordinate `1/r_a` of a point of the plane -/
noncomputable def uA (x y : ℝ) : ℝ := (Real.sqrt ((x + 1) ^ 2 + y ^ 2))⁻¹

/-- the chart coordinate `1/r_b` of a point of the plane -/
noncomputable def uB (x y : ℝ) : ℝ := (Real.sqrt ((x - 1) ^ 2 + y ^ 2))⁻¹

theorem uA_pos (x : ℝ) {y : ℝ} (hy : 0 < y) : 0 < uA x y := by
  have h : 0 < (x + 1) ^ 2 + y ^ 2 := by positivity
  exact inv_pos.mpr (Real.sqrt_pos.mpr h)

theorem uB_pos (x : ℝ) {y : ℝ} (hy : 0 < y) : 0 < uB x y := by
  have h : 0 < (x - 1) ^ 2 + y ^ 2 := by positivity
  exact inv_pos.mpr (Real.sqrt_pos.mpr h)

/-- in the chart, the radicand of a source of `Φ_Q` is `L` with the coefficients of
`Circle.rad_atoms` -/
theorem L_circle (A B C ξ η x y : ℝ) :
    Wall.L (Circle.lamA A B ξ η) (Circle.lamB A B ξ η) (Circle.lamC A C ξ η) (uA x y) (uB x y)
      = Circle.rad A B C ξ η x y := by
  have h1 : 0 ≤ (x + 1) ^ 2 + y ^ 2 := by positivity
  have h2 : 0 ≤ (x - 1) ^ 2 + y ^ 2 := by positivity
  rw [Circle.rad_atoms]
  unfold Wall.L uA uB
  rw [inv_inv, inv_inv, Real.sq_sqrt h1, Real.sq_sqrt h2]

/-- the chart function of one source of `Φ_Q` is `(|x - p|² - 2 η Q(x))^(-1/2)` -/
theorem phi_circle (A B C ξ η x y : ℝ) :
    Wall.phi (Circle.lamA A B ξ η) (Circle.lamB A B ξ η) (Circle.lamC A C ξ η) (uA x y) (uB x y)
      = (Real.sqrt (Circle.rad A B C ξ η x y))⁻¹ := by
  unfold Wall.phi
  rw [L_circle]

/-- **The two-sided certificate (claim C1).** Sources `(ξₖ, ηₖ)` on either side of the wall,
masses `qₖ ≥ 0`, a circle function `Q = A |x|² + B x + C - y`, two points of the upper half
plane where every radicand `|x - pₖ|² - 2 ηₖ Q` is positive. If the Hessian of
`Φ_Q = ∑ qₖ (|x - pₖ|² - 2 ηₖ Q)^(-1/2)` in the chart `u` is negative semidefinite at both
points, then `D_{Φ_Q}(x → x') ≥ 0`. -/
theorem circle_certificate (q ξ η : κ → ℝ) (hq : ∀ k, 0 ≤ q k) (A B C : ℝ) {x y x' y' : ℝ}
    (hy : 0 < y) (hy' : 0 < y')
    (hR : ∀ k, 0 < Circle.rad A B C (ξ k) (η k) x y)
    (hR' : ∀ k, 0 < Circle.rad A B C (ξ k) (η k) x' y')
    (hH : ∀ va vb : ℝ, hessForm q (fun k => Circle.lamA A B (ξ k) (η k))
      (fun k => Circle.lamB A B (ξ k) (η k)) (fun k => Circle.lamC A C (ξ k) (η k))
      (uA x y) (uB x y) va vb ≤ 0)
    (hH' : ∀ va vb : ℝ, hessForm q (fun k => Circle.lamA A B (ξ k) (η k))
      (fun k => Circle.lamB A B (ξ k) (η k)) (fun k => Circle.lamC A C (ξ k) (η k))
      (uA x' y') (uB x' y') va vb ≤ 0) :
    0 ≤ ∑ k, q k * (Wall.phi (Circle.lamA A B (ξ k) (η k)) (Circle.lamB A B (ξ k) (η k))
          (Circle.lamC A C (ξ k) (η k)) (uA x y) (uB x y)
        + Circle.lamA A B (ξ k) (η k) * ((uA x y)⁻¹) ^ 3
          * Wall.phi (Circle.lamA A B (ξ k) (η k)) (Circle.lamB A B (ξ k) (η k))
            (Circle.lamC A C (ξ k) (η k)) (uA x y) (uB x y) ^ 3 * (uA x' y' - uA x y)
        + Circle.lamB A B (ξ k) (η k) * ((uB x y)⁻¹) ^ 3
          * Wall.phi (Circle.lamA A B (ξ k) (η k)) (Circle.lamB A B (ξ k) (η k))
            (Circle.lamC A C (ξ k) (η k)) (uA x y) (uB x y) ^ 3 * (uB x' y' - uB x y)
        - Wall.phi (Circle.lamA A B (ξ k) (η k)) (Circle.lamB A B (ξ k) (η k))
          (Circle.lamC A C (ξ k) (η k)) (uA x' y') (uB x' y')) :=
  three_atom_certificate q _ _ _ hq (uA_pos x hy) (uB_pos x hy) (uA_pos x' hy') (uB_pos x' hy')
    (fun k => lt_of_lt_of_eq (hR k) (L_circle A B C (ξ k) (η k) x y).symm)
    (fun k => lt_of_lt_of_eq (hR' k) (L_circle A B C (ξ k) (η k) x' y').symm) hH hH'

/-- the chart coordinates of a point of space: `1/|X - a|`, `1/|X - b|` -/
noncomputable def vA (X1 X2 X3 : ℝ) : ℝ := (Real.sqrt ((X1 + 1) ^ 2 + X2 ^ 2 + X3 ^ 2))⁻¹

noncomputable def vB (X1 X2 X3 : ℝ) : ℝ := (Real.sqrt ((X1 - 1) ^ 2 + X2 ^ 2 + X3 ^ 2))⁻¹

/-- **Sections of space (claim C3).** At a point of the sphere or plane
`A |X|² + B X₁ + C - X₂ = 0`, the potential `1/|X - p|` of a source `p = (ξ, η, 0)` is the
three-atom function with the coefficients of `Circle.rad_atoms`, in the chart
`(1/|X - a|, 1/|X - b|)`. With `three_atom_certificate` this is the certificate for the
potential of space restricted to the section, sources on both sides. -/
theorem L_section (A B C ξ η X1 X2 X3 : ℝ)
    (hS : A * (X1 ^ 2 + X2 ^ 2 + X3 ^ 2) + B * X1 + C - X2 = 0) :
    Wall.L (Circle.lamA A B ξ η) (Circle.lamB A B ξ η) (Circle.lamC A C ξ η)
        (vA X1 X2 X3) (vB X1 X2 X3)
      = (X1 - ξ) ^ 2 + (X2 - η) ^ 2 + X3 ^ 2 := by
  have h1 : 0 ≤ (X1 + 1) ^ 2 + X2 ^ 2 + X3 ^ 2 := by positivity
  have h2 : 0 ≤ (X1 - 1) ^ 2 + X2 ^ 2 + X3 ^ 2 := by positivity
  rw [Circle.section_atoms A B C ξ η X1 X2 X3 hS]
  unfold Wall.L vA vB
  rw [inv_inv, inv_inv, Real.sq_sqrt h1, Real.sq_sqrt h2]

theorem phi_section (A B C ξ η X1 X2 X3 : ℝ)
    (hS : A * (X1 ^ 2 + X2 ^ 2 + X3 ^ 2) + B * X1 + C - X2 = 0) :
    Wall.phi (Circle.lamA A B ξ η) (Circle.lamB A B ξ η) (Circle.lamC A C ξ η)
        (vA X1 X2 X3) (vB X1 X2 X3)
      = (Real.sqrt ((X1 - ξ) ^ 2 + (X2 - η) ^ 2 + X3 ^ 2))⁻¹ := by
  unfold Wall.phi
  rw [L_section A B C ξ η X1 X2 X3 hS]

end Max.Hypotheses.PolyMax.Scratch.Maxima.Cells.TwoSided

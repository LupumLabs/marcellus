import Max.Hypotheses.PolyMax.Offplane.Three.Lobe
import Max.Hypotheses.PolyMax.Offplane.Three.Triangle.Param
import Max.Hypotheses.PolyMax.Offplane.Three.Triangle.Outer
import Max.Hypotheses.PolyMax.Offplane.Three.Disc.Charge

/-! # The lobe of a triangle: the parameters of the equilibria of any nonzero charges

Three sites s of space, not on one line, with copy p = `Disc.copy s`. Write λ for the weights,
Pᵢ for the point of p minus site i, rᵢ = |Pᵢ|, mᵢ = λᵢ rᵢ³ (`Triangle.cube p i`), Π for the
power and Ξ = `Disc.map p`. `Lobe.ratio s x` is (m₀/m₂, m₁/m₂): the charge map beyond the edge
(`Triangle.beyond`) without the division by Π, so it makes sense on the circumcircle too.
`Lobe.outer p` is the set of parameters of the far region (`Disc.far p`) at which ‖Ξ‖ > 1/3, and
`Lobe.rest p` the set of parameters with nonzero weights at which ‖Ξ‖ > 1/3.

For sites not on one line:

* `Lobe.equilibrium_ratio`: at a parameter with nonzero weights whose ratio is (q₀/q₂, q₁/q₂),
  for charges q with q₂ ≠ 0, the point is an equilibrium of q.
* `Lobe.equilibria_ratio`: the equilibria of nonzero charges q are the points of the parameters
  with nonzero weights whose ratio is (q₀/q₂, q₁/q₂). `Lobe.equilibria_mixed` restates this for
  q₀, q₁ < 0 < q₂. The point is injective in the parameter (`Triangle.point_injective`).
* `Lobe.signs_of_ratio`: at a parameter with nonzero weights whose ratio has two negative
  entries, λ₀λ₁ > 0 > λ₀λ₂.
* `Lobe.ratio_eq_beyond`, `Lobe.ratio_eqOn_beyond`: where Π ≠ 0, in particular on the far
  region, the ratio is the charge map beyond the edge.
* `Lobe.ratio_contDiffAt`: the ratio is twice continuously differentiable at each parameter
  with nonzero weights.
* `Lobe.kernel_any`: at a parameter with nonzero weights the derivative of the ratio kills a
  exactly when δ + 3Ξ conj δ = 0, with δ the displacement along a (`Triangle.shift`).
* `Lobe.ratio_local`: at a parameter with nonzero weights and ‖Ξ‖ ≠ 1/3 the ratio is the map of
  an open partial homeomorphism whose source holds the parameter.
* `Lobe.kernel_third`: at a parameter with nonzero weights and ‖Ξ‖ = 1/3 the derivative of the
  ratio kills a nonzero vector.
* `Lobe.regular_ratio`, `Lobe.regular_mixed`: for nonzero charges q (or q₀, q₁ < 0 < q₂), the
  equilibrium at the point of a parameter with nonzero weights, ratio (q₀/q₂, q₁/q₂) and
  ‖Ξ‖ ≠ 1/3 is nondegenerate.
* `Lobe.crests_eq`: for sites in the plane ⟪v, y⟫ = b with v a unit vector and q₀, q₁ < 0 < q₂,
  the equilibria with weights of nonpositive sum at which the second derivative of the
  potential is negative on the nonzero vectors orthogonal to v are the points of the
  parameters of the lobe whose ratio is (q₀/q₂, q₁/q₂).
* `Lobe.far_of_signs`, `Lobe.lobe_of_signs`, `Lobe.third_far`: a parameter with
  λ₀λ₁ > 0 > λ₀λ₂ lies in the far region if ‖Ξ‖ < 1, in the lobe if ‖Ξ‖ < 1/3, and on the
  frontier of the lobe if ‖Ξ‖ = 1/3. `Lobe.cases_of_signs`: such a parameter is in the lobe, on
  its frontier or in `Lobe.rest p`.
* `Lobe.outer_open`, `Lobe.rest_open`, `Lobe.outer_sub_rest`: the sets `Lobe.outer p` and
  `Lobe.rest p` are open, and the first lies in the second (for any three sites of the plane not
  on one line; the inclusion needs no condition).
* `Lobe.frontier_outer`, `Lobe.frontier_rest`: each point of the frontier of the lobe is in the
  closure of `Lobe.outer p` (for any three sites of the plane not on one line), hence in the
  closure of `Lobe.rest p`.
* `Lobe.caustic_null`, `Lobe.caustic_null_beyond`: the images of the frontier of the lobe of
  the copy under the ratio and under the charge map beyond the edge have measure zero.

Proofs. Let z be an equilibrium of nonzero charges q, with Coulomb weights wᵢ = qᵢ/rᵢ³ and
W = Σ wᵢ ≠ 0 (`Offplane.three_mass`). The parameter with weights w/W has point z, since z is
the barycentre of the sites for w, and mᵢ = qᵢ/W, so its ratio is (q₀/q₂, q₁/q₂). Conversely, at
a parameter with nonzero weights the point is no site (`Disc.off_of_ne`), and a ratio
(q₀/q₂, q₁/q₂) gives qᵢ = k mᵢ with k = q₂/m₂, so the Coulomb weights are k λᵢ and the field is
k Σ λᵢ (z − sᵢ) = 0. A negative mᵢ/m₂ means λᵢλ₂ < 0.

The derivative of (m₀/m₂, m₁/m₂) kills a exactly when the derivatives of the mᵢ along a are one
real multiple of the mᵢ, and as in `Triangle.kernel_eq`, only using that the point is no site,
this happens exactly when δ + 3Ξ conj δ = 0. Then |δ| = 3|Ξ||δ|, so δ = 0 and a = 0 when
3|Ξ| ≠ 1, and the inverse function theorem applies. When |Ξ| = 1/3, δ = 1 − 3Ξ (or δ = i if
3Ξ = 1) is a nonzero solution, and every complex number is a displacement. With
`Triangle.fold_param` the fold of q at z is 9/4 k² (1/9 − ‖Ξ‖²), and the determinant of the
derivative of the field is k times the fold (`Offplane.det_field`). For q₂ > 0 on the lobe,
m₂ < 0 gives k < 0 and ‖Ξ‖ < 1/3 a positive fold, so `Offplane.crest_iff` applies; the converse
is `Triangle.crest_lobe`.

For λ₀λ₁ > 0 > λ₀λ₂ either λ₀, λ₁ < 0, where ‖Ξ‖ > 1 (`Disc.one_lt_of_vertex`), or
λ₀, λ₁ > 0 > λ₂, where ‖Ξ‖ > 1 if Π > 0 (`Disc.one_lt_of_cap`) and ‖Ξ‖ = 1 if Π = 0
(`Disc.one_sub_norm_map_sq`). The far region and the set of nonzero weights are open, and Ξ is
continuous where the point is no site. If a point x of the frontier of the lobe were not in the
closure of `Lobe.outer p`, then ‖Ξ‖² ≤ 1/9 near x, a local maximum at x; but its derivative
2 Re(conj Ξ dΞ) is not zero, since dΞ is onto at x (`Disc.linear_injective_far`) and Ξ ≠ 0. On
the frontier of the lobe the weights are nonzero and ‖Ξ‖ = 1/3, so the derivative of the ratio
has determinant zero, and the Sard lemma of Mathlib gives measure zero; the charge map beyond
the edge agrees with the ratio there.
-/

namespace Max.Hypotheses.PolyMax.Offplane.Lobe

open Triangle ComplexConjugate Electrostatics Challenge Filter Topology
open scoped RealInnerProductSpace

set_option autoImplicit false
noncomputable section

variable {s : Fin 3 → Space} {x : ℝ × ℝ} {q : Fin 3 → ℝ}

/-- (m₀/m₂, m₁/m₂) with mᵢ = λᵢ rᵢ³ for the copy of the sites. It does not divide by the power;
where the power is not zero it is the charge map beyond the edge (`Lobe.ratio_eq_beyond`). -/
def ratio (s : Fin 3 → Space) (x : ℝ × ℝ) : ℝ × ℝ :=
  (cube (Disc.copy s) 0 x / cube (Disc.copy s) 2 x,
    cube (Disc.copy s) 1 x / cube (Disc.copy s) 2 x)

/-- The parameters of the far region at which the map to the disc has norm above 1/3. -/
def outer (p : Fin 3 → ℂ) : Set (ℝ × ℝ) :=
  {x | x ∈ Disc.far p ∧ 1 / 3 < ‖Disc.map p x‖}

/-- The parameters with nonzero weights at which the map to the disc has norm above 1/3. -/
def rest (p : Fin 3 → ℂ) : Set (ℝ × ℝ) :=
  {x | (∀ i, weights x i ≠ 0) ∧ 1 / 3 < ‖Disc.map p x‖}

/-- For sites not on one line, mᵢ = λᵢ rᵢ³ with rᵢ the distance of the point from site i. -/
private theorem cube_eq (line : ¬Collinear ℝ (Set.range s)) (x : ℝ × ℝ) (i : Fin 3) :
    cube (Disc.copy s) i x = weights x i * dist (point s x) (s i) ^ 3 := by
  rw [cube,Disc.dist_copy line]

/-- For sites not on one line and nonzero weights, the point is at positive distance from each
site. -/
private theorem dist_ne (line : ¬Collinear ℝ (Set.range s)) (h : ∀ i, weights x i ≠ 0)
    (i : Fin 3) : dist (point s x) (s i) ≠ 0 := by
  rw [← Disc.dist_copy line]
  exact norm_ne_zero_iff.mpr (sub_ne_zero.mpr (Disc.off_of_ne (Disc.area_copy line) h i))

/-- For sites not on one line and nonzero weights, mᵢ ≠ 0. -/
private theorem cube_ne (line : ¬Collinear ℝ (Set.range s)) (h : ∀ i, weights x i ≠ 0)
    (i : Fin 3) : cube (Disc.copy s) i x ≠ 0 := by
  rw [cube_eq line]
  exact mul_ne_zero (h i) (pow_ne_zero 3 (dist_ne line h i))

/-- For sites not on one line, nonzero weights and q₂ ≠ 0, a ratio (q₀/q₂, q₁/q₂) makes the
Coulomb weights of q at the point equal to q₂/m₂ times the weights. -/
private theorem weight_eq (line : ¬Collinear ℝ (Set.range s)) (h : ∀ i, weights x i ≠ 0)
    (h2 : q 2 ≠ 0) (e : ratio s x = (q 0 / q 2, q 1 / q 2)) (i : Fin 3) :
    weight s q (point s x) i = q 2 / cube (Disc.copy s) 2 x * weights x i := by
  have c2 := cube_ne line h 2
  have e0 := congrArg Prod.fst e
  have e1 := congrArg Prod.snd e
  simp only [ratio] at e0 e1
  rw [div_eq_div_iff c2 h2] at e0 e1
  have key : q i * cube (Disc.copy s) 2 x = q 2 * cube (Disc.copy s) i x := by
    fin_cases i <;> simp only [Fin.zero_eta,Fin.isValue,Fin.mk_one,Fin.reduceFinMk]
    · linear_combination -e0
    · linear_combination -e1
  have r := dist_ne line h i
  have := h 2
  have := dist_ne line h 2
  simp only [cube_eq line] at key c2 ⊢
  rw [weight]
  field_simp
  linear_combination key

/-- For sites not on one line, a parameter with nonzero weights and charges q with q₂ ≠ 0: if
the ratio of the parameter is (q₀/q₂, q₁/q₂) then its point is an equilibrium of q. -/
theorem equilibrium_ratio (line : ¬Collinear ℝ (Set.range s)) (h2 : q 2 ≠ 0)
    (h : ∀ i, weights x i ≠ 0) (e : ratio s x = (q 0 / q 2, q 1 / q 2)) :
    Equilibrium s q (point s x) := by
  refine ⟨fun i => dist_ne_zero.mp (dist_ne line h i),?_⟩
  rw [Electrostatics.field]
  simp only [weight_eq line h h2 e,mul_smul]
  rw [← Finset.smul_sum,point_sub,smul_zero]

/-- For sites not on one line and nonzero charges, an equilibrium z is the point of the
parameter whose weights are the Coulomb weights at z divided by their sum. -/
private theorem param (line : ¬Collinear ℝ (Set.range s)) (nz : ∀ j, q j ≠ 0) {z : Space}
    (hz : z ∈ equilibria q s) :
    ∃ x : ℝ × ℝ, point s x = z ∧ ∀ i, weights x i = weight s q z i / ∑ j, weight s q z j := by
  obtain ⟨W,hW⟩ : ∃ W : ℝ, W = ∑ i, weight s q z i := ⟨_,rfl⟩
  have W0 : W ≠ 0 := hW ▸ three_mass line nz hz
  have mom : W • z = ∑ i, weight s q z i • s i := by
    rw [hW]
    exact centre hz
  obtain ⟨x,hx⟩ : ∃ x : ℝ × ℝ, x = (weight s q z 1 / W, weight s q z 2 / W) := ⟨_,rfl⟩
  have lam (i : Fin 3) : weights x i = weight s q z i / W := by
    rw [hx]
    fin_cases i
    · show 1 - weight s q z 1 / W - weight s q z 2 / W = weight s q z 0 / W
      have e : W = weight s q z 0 + weight s q z 1 + weight s q z 2 := by
        rw [hW,Fin.sum_univ_three]
      field_simp
      linarith
    · rfl
    · rfl
  refine ⟨x,?_,fun i => by rw [lam,hW]⟩
  simp only [point,lam,div_eq_inv_mul,mul_smul]
  rw [← Finset.smul_sum,← mom,smul_smul,inv_mul_cancel₀ W0,one_smul]

/-- The equilibria of nonzero charges q at sites not on one line are the points of the
parameters with nonzero weights whose ratio is (q₀/q₂, q₁/q₂). -/
theorem equilibria_ratio (line : ¬Collinear ℝ (Set.range s)) (nz : ∀ j, q j ≠ 0) :
    equilibria q s =
      point s '' {x | (∀ i, weights x i ≠ 0) ∧ ratio s x = (q 0 / q 2, q 1 / q 2)} := by
  ext z
  constructor
  · intro hz
    obtain ⟨x,hP,hx⟩ := param line nz hz
    have eq := mem_iff.mp hz
    have r (i : Fin 3) : dist z (s i) ≠ 0 := dist_ne_zero.mpr (eq.1 i)
    have W0 := three_mass line nz hz
    have c (i : Fin 3) : cube (Disc.copy s) i x = q i / ∑ j, weight s q z j := by
      rw [cube_eq line,hP,hx,weight]
      have := r i
      field_simp
    refine ⟨x,⟨fun i => ?_,?_⟩,hP⟩
    · rw [hx]
      exact div_ne_zero (div_ne_zero (nz i) (pow_ne_zero 3 (r i))) W0
    · simp only [ratio,c]
      rw [div_div_div_cancel_right₀ W0,div_div_div_cancel_right₀ W0]
  · rintro ⟨x,⟨h,e⟩,rfl⟩
    exact mem_iff.mpr (equilibrium_ratio line (nz 2) h e)

/-- The equilibria of charges q with q₀, q₁ < 0 < q₂ at sites not on one line are the points of
the parameters with nonzero weights whose ratio is (q₀/q₂, q₁/q₂). -/
theorem equilibria_mixed (line : ¬Collinear ℝ (Set.range s)) (h0 : q 0 < 0) (h1 : q 1 < 0)
    (h2 : 0 < q 2) :
    equilibria q s =
      point s '' {x | (∀ i, weights x i ≠ 0) ∧ ratio s x = (q 0 / q 2, q 1 / q 2)} :=
  equilibria_ratio line fun j => by
    fin_cases j
    exacts [h0.ne,h1.ne,h2.ne']

/-- For sites not on one line, at a parameter with nonzero weights whose ratio has two negative
entries, the product of weights 0 and 1 is positive and that of weights 0 and 2 is
negative. -/
theorem signs_of_ratio (line : ¬Collinear ℝ (Set.range s)) (h : ∀ i, weights x i ≠ 0)
    (h0 : (ratio s x).1 < 0) (h1 : (ratio s x).2 < 0) :
    0 < weights x 0 * weights x 1 ∧ weights x 0 * weights x 2 < 0 := by
  have r (i : Fin 3) : 0 < dist (point s x) (s i) ^ 3 :=
    pow_pos ((dist_nonneg).lt_of_ne (dist_ne line h i).symm) 3
  have neg {i : Fin 3} (hi : cube (Disc.copy s) i x / cube (Disc.copy s) 2 x < 0) :
      weights x i * weights x 2 < 0 := by
    rw [cube_eq line,cube_eq line] at hi
    have k : weights x i * dist (point s x) (s i) ^ 3 / (weights x 2 *
        dist (point s x) (s 2) ^ 3) = weights x i / weights x 2 *
          (dist (point s x) (s i) ^ 3 / dist (point s x) (s 2) ^ 3) := by
      rw [mul_div_mul_comm]
    rw [k] at hi
    exact mul_neg_iff.mpr (div_neg_iff.mp (neg_of_mul_neg_left hi (div_pos (r i) (r 2)).le))
  have n0 := neg h0
  have n1 := neg h1
  refine ⟨?_,n0⟩
  have p := mul_pos_of_neg_of_neg n0 n1
  have e : weights x 0 * weights x 2 * (weights x 1 * weights x 2) =
      weights x 0 * weights x 1 * (weights x 2 * weights x 2) := by ring
  rw [e] at p
  exact pos_of_mul_pos_left p (mul_self_nonneg _)

/-- For sites not on one line and a parameter of nonzero power, the ratio is the charge map
beyond the edge. -/
theorem ratio_eq_beyond (line : ¬Collinear ℝ (Set.range s)) (hP : power s x ≠ 0) :
    ratio s x = beyond s x := by
  have e (i : Fin 3) : charge s x i = cube (Disc.copy s) i x / power s x := by
    rw [charge,cube_eq line]
  simp only [ratio,beyond,e,div_div_div_cancel_right₀ hP]

/-- For sites not on one line, the ratio is the charge map beyond the edge on the far region of
the copy. -/
theorem ratio_eqOn_beyond (line : ¬Collinear ℝ (Set.range s)) :
    Set.EqOn (ratio s) (beyond s) (Disc.far (Disc.copy s)) :=
  fun _ hx => ratio_eq_beyond line (power_neg line hx).ne

section Kernel

variable {p : Fin 3 → ℂ}

/-- If the point z is not site i, then with P = z − pᵢ, δ the displacement along a and
ℓ = `Disc.rate a`, (ℓᵢ |P|² + 3 λᵢ Re(δ conj P)) / conj P is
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

/-- If each mᵢ has the derivative Mᵢ at x and m₂(x) ≠ 0, then (m₀/m₂, m₁/m₂) has a derivative
at x, and it kills a exactly when the Mᵢ a are one real multiple of the mᵢ(x). -/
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
  · rintro ⟨h0,h1⟩
    field_simp at h0 h1
    refine ⟨M 2 a / m 2 x,fun i => ?_⟩
    rw [div_mul_eq_mul_div,eq_div_iff h2]
    fin_cases i
    · simp only [Fin.zero_eta,Fin.isValue]
      linear_combination h0
    · simp only [Fin.mk_one,Fin.isValue]
      linear_combination h1
    · simp only [Fin.reduceFinMk,Fin.isValue]
  · rintro ⟨μ,hμ⟩
    simp only [hμ]
    field_simp
    constructor <;> ring

/-- The point minus a site is p₀ − pᵢ plus the displacement. -/
private theorem sub_eq (i : Fin 3) :
    (fun w => Disc.point p w - p i) = fun w => p 0 - p i + disp p w := by
  funext w
  simp [Disc.point,disp_apply,weights,Disc.rate,Fin.sum_univ_three]
  ring

/-- Each weight is twice continuously differentiable. -/
private theorem smooth_weights (i : Fin 3) : ContDiff ℝ 2 fun w : ℝ × ℝ => weights w i := by
  fin_cases i <;> simp [weights] <;> fun_prop

/-- If the point is not site i, mᵢ is twice continuously differentiable at x. -/
private theorem cube_contDiffAt {i : Fin 3} (hp : Disc.point p x ≠ p i) :
    ContDiffAt ℝ 2 (cube p i) x := by
  have hs : ContDiff ℝ 2 fun w => Disc.point p w - p i := by
    rw [sub_eq]
    exact contDiff_const.add (disp p).contDiff
  exact (smooth_weights i).contDiffAt.mul ((hs.contDiffAt.norm ℝ (sub_ne_zero.mpr hp)).pow 3)

end Kernel

/-- For sites not on one line, the ratio is twice continuously differentiable at each parameter
with nonzero weights. -/
theorem ratio_contDiffAt (line : ¬Collinear ℝ (Set.range s)) (h : ∀ i, weights x i ≠ 0) :
    ContDiffAt ℝ 2 (ratio s) x := by
  have hp := Disc.off_of_ne (Disc.area_copy line) h
  have c2 := cube_ne line h 2
  exact ((cube_contDiffAt (hp 0)).div (cube_contDiffAt (hp 2)) c2).prodMk
    ((cube_contDiffAt (hp 1)).div (cube_contDiffAt (hp 2)) c2)

/-- For sites not on one line and a parameter x with nonzero weights, the derivative at x of
the ratio kills a exactly when δ + 3Ξ conj δ = 0, with δ the displacement along a and Ξ the map
to the disc of the copy at x. -/
theorem kernel_any (line : ¬Collinear ℝ (Set.range s)) (h : ∀ i, weights x i ≠ 0)
    (a : ℝ × ℝ) : fderiv ℝ (ratio s) x a = 0 ↔
      shift s a + 3 * Disc.map (Disc.copy s) x * conj (shift s a) = 0 := by
  have ar := Disc.area_copy line
  have hp := Disc.off_of_ne ar h
  choose M hM hMa using fun i => cube_hasFDerivAt (p := Disc.copy s) x i
  obtain ⟨G,hG,hGa⟩ := quotient hM (cube_ne line h 2)
  have hR : HasFDerivAt (ratio s) G x := hG
  rw [hR.fderiv,hGa,shift_eq,← alg ar hp a]
  refine exists_congr fun μ => forall_congr' fun i => ?_
  have r := norm_pos_iff.mpr (sub_ne_zero.mpr (hp i))
  rw [hMa,cube]
  constructor
  · intro k
    refine mul_left_cancel₀ r.ne' ?_
    linear_combination k
  · intro k
    rw [k]
    ring

/-- For sites not on one line and a parameter x with nonzero weights at which the map to the
disc of the copy has norm other than 1/3, the ratio is the map of an open partial
homeomorphism whose source holds x. -/
theorem ratio_local (line : ¬Collinear ℝ (Set.range s)) (h : ∀ i, weights x i ≠ 0)
    (hn : ‖Disc.map (Disc.copy s) x‖ ≠ 1 / 3) :
    ∃ φ : OpenPartialHomeomorph (ℝ × ℝ) (ℝ × ℝ), x ∈ φ.source ∧
      (φ : ℝ × ℝ → ℝ × ℝ) = ratio s := by
  have hd : HasStrictFDerivAt (ratio s) (fderiv ℝ (ratio s) x) x :=
    (ratio_contDiffAt line h).hasStrictFDerivAt (by norm_num)
  have ker : (fderiv ℝ (ratio s) x : ℝ × ℝ →ₗ[ℝ] ℝ × ℝ).ker = ⊥ := by
    refine LinearMap.ker_eq_bot'.mpr fun a ha => shift_eq_zero line ?_
    have k := congrArg norm (eq_neg_of_add_eq_zero_left ((kernel_any line h a).mp ha))
    rw [norm_neg,norm_mul,norm_mul,Complex.norm_conj] at k
    norm_num at k
    by_contra h0
    have n := norm_pos_iff.mpr h0
    have k' : (1 - 3 * ‖Disc.map (Disc.copy s) x‖) * ‖shift s a‖ = 0 := by linarith
    rcases mul_eq_zero.mp k' with z | z
    · exact hn (by linarith)
    · exact n.ne' z
  have surj := LinearMap.range_eq_top.mpr
    (LinearMap.injective_iff_surjective.mp (LinearMap.ker_eq_bot.mp ker))
  have hN : HasStrictFDerivAt (ratio s)
      (ContinuousLinearEquiv.ofBijective (fderiv ℝ (ratio s) x) ker surj :
        ℝ × ℝ →L[ℝ] ℝ × ℝ) x := by
    rw [ContinuousLinearEquiv.coe_ofBijective]
    exact hd
  exact ⟨hN.toOpenPartialHomeomorph (ratio s),hN.mem_toOpenPartialHomeomorph_source,
    hN.toOpenPartialHomeomorph_coe⟩

/-- For sites not on one line and a parameter x with nonzero weights at which the map to the
disc of the copy has norm 1/3, the derivative at x of the ratio kills a nonzero vector. -/
theorem kernel_third (line : ¬Collinear ℝ (Set.range s)) (h : ∀ i, weights x i ≠ 0)
    (hn : ‖Disc.map (Disc.copy s) x‖ = 1 / 3) :
    ∃ a : ℝ × ℝ, a ≠ 0 ∧ fderiv ℝ (ratio s) x a = 0 := by
  set Ξ := Disc.map (Disc.copy s) x
  have h9 : Ξ * conj Ξ = 1 / 9 := by
    rw [Complex.mul_conj',hn]
    norm_num
  obtain ⟨δ,δ0,hδ⟩ : ∃ δ : ℂ, δ ≠ 0 ∧ δ + 3 * Ξ * conj δ = 0 := by
    by_cases h3 : 3 * Ξ = 1
    · refine ⟨Complex.I,Complex.I_ne_zero,?_⟩
      rw [h3,Complex.conj_I]
      ring
    · refine ⟨1 - 3 * Ξ,sub_ne_zero.mpr (Ne.symm h3),?_⟩
      simp only [map_sub,map_one,map_mul,map_ofNat]
      linear_combination -9 * h9
  refine ⟨lift s δ,fun h0 => δ0 ?_,(kernel_any line h _).mpr ?_⟩
  · rw [← shift_lift line δ,h0,shift_eq,map_zero]
  · rw [shift_lift line δ]
    exact hδ

/-- For sites not on one line, nonzero charges q and a parameter with nonzero weights whose
ratio is (q₀/q₂, q₁/q₂) and at which the map to the disc of the copy has norm other than 1/3,
the potential of q has a nondegenerate second derivative at the point of the parameter. -/
theorem regular_ratio (line : ¬Collinear ℝ (Set.range s)) (nz : ∀ j, q j ≠ 0)
    (h : ∀ i, weights x i ≠ 0) (e : ratio s x = (q 0 / q 2, q 1 / q 2))
    (hn : ‖Disc.map (Disc.copy s) x‖ ≠ 1 / 3) :
    HasNondegenerateHessianAt (potential q s) (point s x) := by
  have hw := weight_eq line h (nz 2) e
  have k0 : q 2 / cube (Disc.copy s) 2 x ≠ 0 := div_ne_zero (nz 2) (cube_ne line h 2)
  have W : ∑ j, weight s q (point s x) j = q 2 / cube (Disc.copy s) 2 x := by
    simp only [hw,← Finset.mul_sum,weights_sum,mul_one]
  have eq := equilibrium_ratio line (nz 2) h e
  have ax := eq.1
  obtain ⟨v,hv,b,level⟩ := three_level s
  rw [hessian_iff ax]
  have f := fold_param eq (W ▸ k0) (fun i => by rw [W,hw,mul_div_cancel_left₀ _ k0]) rfl line
  have m : 1 / 9 - ‖Disc.map (Disc.copy s) x‖ ^ 2 ≠ 0 := by
    intro z
    apply hn
    rw [← pow_left_inj₀ (norm_nonneg _) (by norm_num : (0 : ℝ) ≤ 1 / 3) two_ne_zero]
    linarith
  have F : fold s q (point s x) ≠ 0 := by
    rw [f,W]
    exact mul_ne_zero (mul_ne_zero (by norm_num) (pow_ne_zero 2 k0)) m
  have d := det_field (q := q) hv level (on level x) ax
  have u : IsUnit (fderiv ℝ (Electrostatics.field s q) (point s x) : Space →ₗ[ℝ] Space) :=
    (LinearMap.isUnit_iff_isUnit_det _).mpr (isUnit_iff_ne_zero.mpr (by
      rw [← ContinuousLinearMap.det,d,W]
      exact mul_ne_zero k0 F))
  exact (Module.End.isUnit_iff _).mp u

/-- For sites not on one line, charges q with q₀, q₁ < 0 < q₂ and a parameter with nonzero
weights whose ratio is (q₀/q₂, q₁/q₂) and at which the map to the disc of the copy has norm
other than 1/3, the potential of q has a nondegenerate second derivative at the point of the
parameter. -/
theorem regular_mixed (line : ¬Collinear ℝ (Set.range s)) (h0 : q 0 < 0) (h1 : q 1 < 0)
    (h2 : 0 < q 2) (h : ∀ i, weights x i ≠ 0) (e : ratio s x = (q 0 / q 2, q 1 / q 2))
    (hn : ‖Disc.map (Disc.copy s) x‖ ≠ 1 / 3) :
    HasNondegenerateHessianAt (potential q s) (point s x) :=
  regular_ratio line (fun j => by fin_cases j; exacts [h0.ne,h1.ne,h2.ne']) h e hn

/-- Let the sites s, not on one line, lie in the plane where the inner product with the unit
vector v is b, and let the charges q be negative at sites 0 and 1 and positive at site 2. The
equilibria of q with weights of nonpositive sum at which the second derivative of the potential
is negative on the nonzero vectors orthogonal to v are the points of the parameters of the lobe
of the copy whose ratio is (q₀/q₂, q₁/q₂). -/
theorem crests_eq {v : Space} {b : ℝ} (hv : ‖v‖ = 1) (level : ∀ j, ⟪v, s j⟫ = b)
    (line : ¬Collinear ℝ (Set.range s)) (h0 : q 0 < 0) (h1 : q 1 < 0) (h2 : 0 < q 2) :
    {z ∈ Lone.light s q | ∀ u : Space, ⟪v, u⟫ = 0 → u ≠ 0 →
      iteratedFDeriv ℝ 2 (potential q s) z ![u, u] < 0} =
      point s '' {x | x ∈ Disc.lobe (Disc.copy s) ∧ ratio s x = (q 0 / q 2, q 1 / q 2)} := by
  ext z
  constructor
  · rintro ⟨hz,crest⟩
    obtain ⟨x,hx,rfl,k,k0,hq⟩ := crest_lobe hv level line h2 h0 h1 hz crest
    refine ⟨x,⟨hx,?_⟩,rfl⟩
    rw [ratio_eq_beyond line (power_neg line hx.1).ne,hq]
    simp only [beyond,Pi.smul_apply,smul_eq_mul]
    rw [mul_div_mul_left _ _ k0.ne',mul_div_mul_left _ _ k0.ne']
  · rintro ⟨x,⟨hx,e⟩,rfl⟩
    have h : ∀ i, weights x i ≠ 0 := fun i => by
      fin_cases i
      exacts [hx.1.1.ne',hx.1.2.1.ne',hx.1.2.2.1.ne]
    have eq := equilibrium_ratio line h2.ne' h e
    have hw := weight_eq line h h2.ne' e
    have W : ∑ j, weight s q (point s x) j = q 2 / cube (Disc.copy s) 2 x := by
      simp only [hw,← Finset.mul_sum,weights_sum,mul_one]
    have c2 : cube (Disc.copy s) 2 x < 0 := by
      rw [cube_eq line]
      exact mul_neg_of_neg_of_pos hx.1.2.2.1
        (pow_pos ((dist_nonneg).lt_of_ne (dist_ne line h 2).symm) 3)
    have k : q 2 / cube (Disc.copy s) 2 x < 0 := div_neg_of_pos_of_neg h2 c2
    refine ⟨⟨mem_iff.mpr eq,by rw [W]; exact k.le⟩,?_⟩
    rw [crest_iff hv level (on level x) eq.1,W]
    refine ⟨k,?_⟩
    have f := fold_param eq (W ▸ k.ne) (fun i => by rw [W,hw,mul_div_cancel_left₀ _ k.ne]) rfl
      line
    rw [f,W]
    have n := norm_nonneg (Disc.map (Disc.copy s) x)
    have m : 0 < 1 / 9 - ‖Disc.map (Disc.copy s) x‖ ^ 2 := by nlinarith [hx.2]
    have kk : 0 < (q 2 / cube (Disc.copy s) 2 x) ^ 2 := even_two.pow_pos k.ne
    positivity

/-- For sites not on one line, a parameter with the product of weights 0 and 1 positive, the
product of weights 0 and 2 negative and the map to the disc of the copy of norm less than 1 lies
in the far region of the copy. -/
theorem far_of_signs (line : ¬Collinear ℝ (Set.range s)) (h01 : 0 < weights x 0 * weights x 1)
    (h02 : weights x 0 * weights x 2 < 0) (hn : ‖Disc.map (Disc.copy s) x‖ < 1) :
    x ∈ Disc.far (Disc.copy s) := by
  have ar := Disc.area_copy line
  rcases lt_trichotomy (weights x 0) 0 with l0 | l0 | l0
  · have l1 : weights x 1 < 0 := neg_of_mul_pos_right h01 l0.le
    exact absurd hn (not_lt.mpr (Disc.one_lt_of_vertex ar l0 l1).le)
  · rw [l0,zero_mul] at h01
    exact absurd h01 (lt_irrefl 0)
  · have l1 : 0 < weights x 1 := pos_of_mul_pos_right h01 l0.le
    have l2 : weights x 2 < 0 := neg_of_mul_neg_right h02 l0.le
    refine ⟨l0,l1,l2,?_⟩
    rcases lt_trichotomy (Disc.power (Disc.copy s) x) 0 with P | P | P
    · exact P
    · have off := Disc.off_of_ne (x := x) ar fun i => by
        fin_cases i
        exacts [l0.ne',l1.ne',l2.ne]
      have k := Disc.one_sub_norm_map_sq off
      rw [P,mul_zero,zero_div] at k
      have n := norm_nonneg (Disc.map (Disc.copy s) x)
      nlinarith
    · exact absurd hn (not_lt.mpr (Disc.one_lt_of_cap ar l0 l1 l2 P).le)

/-- For sites not on one line, a parameter with the product of weights 0 and 1 positive, the
product of weights 0 and 2 negative and the map to the disc of the copy of norm less than 1/3
lies in the lobe of the copy. -/
theorem lobe_of_signs (line : ¬Collinear ℝ (Set.range s)) (h01 : 0 < weights x 0 * weights x 1)
    (h02 : weights x 0 * weights x 2 < 0) (hn : ‖Disc.map (Disc.copy s) x‖ < 1 / 3) :
    x ∈ Disc.lobe (Disc.copy s) :=
  ⟨far_of_signs line h01 h02 (by linarith),hn⟩

/-- For sites not on one line, a parameter with the product of weights 0 and 1 positive, the
product of weights 0 and 2 negative and the map to the disc of the copy of norm 1/3 lies on the
frontier of the lobe of the copy. -/
theorem third_far (line : ¬Collinear ℝ (Set.range s)) (h01 : 0 < weights x 0 * weights x 1)
    (h02 : weights x 0 * weights x 2 < 0) (hn : ‖Disc.map (Disc.copy s) x‖ = 1 / 3) :
    x ∈ frontier (Disc.lobe (Disc.copy s)) := by
  rw [Disc.lobe_frontier (Disc.area_copy line)]
  exact ⟨far_of_signs line h01 h02 (by rw [hn]; norm_num),hn⟩

/-- For three sites of the plane not on one line, the parameters of the far region at which the
map to the disc has norm above 1/3 form an open set. -/
theorem outer_open {p : Fin 3 → ℂ} (line : Disc.area p ≠ 0) : IsOpen (outer p) :=
  (Disc.continuousOn_far line).norm.isOpen_inter_preimage (Disc.far_open p)
    (isOpen_Ioi (a := (1 / 3 : ℝ)))

/-- For three sites of the plane not on one line, the parameters with nonzero weights at which
the map to the disc has norm above 1/3 form an open set. -/
theorem rest_open {p : Fin 3 → ℂ} (line : Disc.area p ≠ 0) : IsOpen (rest p) := by
  refine isOpen_iff_mem_nhds.mpr fun x hx => ?_
  have hw : ∀ᶠ y in 𝓝 x, ∀ i, weights y i ≠ 0 :=
    eventually_all.mpr fun i => (smooth_weights i).continuous.continuousAt.eventually_ne (hx.1 i)
  have hm : ∀ᶠ y in 𝓝 x, 1 / 3 < ‖Disc.map p y‖ :=
    (Disc.continuousAt_of_ne (Disc.off_of_ne line hx.1)).norm.eventually (lt_mem_nhds hx.2)
  filter_upwards [hw,hm] with y h1 h2
  exact ⟨h1,h2⟩

/-- The parameters of the far region at which the map to the disc has norm above 1/3 lie among
the parameters with nonzero weights at which it has norm above 1/3. -/
theorem outer_sub_rest {p : Fin 3 → ℂ} : outer p ⊆ rest p :=
  fun x hx => ⟨fun i => by fin_cases i; exacts [hx.1.1.ne',hx.1.2.1.ne',hx.1.2.2.1.ne],hx.2⟩

/-- For sites not on one line, a parameter with the product of weights 0 and 1 positive and the
product of weights 0 and 2 negative lies in the lobe of the copy, on its frontier, or among the
parameters with nonzero weights at which the map to the disc of the copy has norm above
1/3. -/
theorem cases_of_signs (line : ¬Collinear ℝ (Set.range s))
    (h01 : 0 < weights x 0 * weights x 1) (h02 : weights x 0 * weights x 2 < 0) :
    x ∈ Disc.lobe (Disc.copy s) ∨ x ∈ frontier (Disc.lobe (Disc.copy s)) ∨
      x ∈ rest (Disc.copy s) := by
  have h : ∀ i, weights x i ≠ 0 := fun i => by
    fin_cases i
    exacts [(left_ne_zero_of_mul h01.ne'),(right_ne_zero_of_mul h01.ne'),
      (right_ne_zero_of_mul h02.ne)]
  rcases lt_trichotomy ‖Disc.map (Disc.copy s) x‖ (1 / 3) with n | n | n
  · exact Or.inl (lobe_of_signs line h01 h02 n)
  · exact Or.inr (Or.inl (third_far line h01 h02 n))
  · exact Or.inr (Or.inr ⟨h,n⟩)

/-- For three sites of the plane not on one line, each point of the frontier of the lobe is in
the closure of the set of parameters of the far region at which the map to the disc has norm
above 1/3. -/
theorem frontier_outer {p : Fin 3 → ℂ} (line : Disc.area p ≠ 0)
    (hx : x ∈ frontier (Disc.lobe p)) : x ∈ closure (outer p) := by
  rw [Disc.lobe_frontier line] at hx
  obtain ⟨hf,hn⟩ := hx
  by_contra hc
  have nhd : (outer p)ᶜ ∈ 𝓝 x := by
    rw [← mem_interior_iff_mem_nhds,interior_compl]
    exact hc
  have loc : IsLocalMax (fun y => ‖Disc.map p y‖ ^ 2) x := by
    filter_upwards [nhd,(Disc.far_open p).mem_nhds hf] with y hy hyf
    have le : ‖Disc.map p y‖ ≤ 1 / 3 := not_lt.mp fun h' => hy ⟨hyf,h'⟩
    rw [hn]
    exact pow_le_pow_left₀ (norm_nonneg _) le 2
  have off : ∀ i, Disc.point p x ≠ p i := Disc.off_of_ne line fun i => by
    fin_cases i
    exacts [hf.1.ne',hf.2.1.ne',hf.2.2.1.ne]
  have d : HasFDerivAt (fun y => ‖Disc.map p y‖ ^ 2) (Disc.normSqLinear p x) x := by
    refine ((hasStrictFDerivAt_norm_sq (Disc.map p x)).comp x
      (Disc.deriv off)).hasFDerivAt.congr_fderiv (ContinuousLinearMap.ext fun h => ?_)
    simp [Disc.normSqLinear_apply,Complex.inner]
    ring
  have z := loc.hasFDerivAt_eq_zero d
  have inj := Disc.linear_injective_far line hf.1 hf.2.1 hf.2.2.1 hf.2.2.2 hn.le
  have surj : Function.Surjective (Disc.linear p x) :=
    (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
      (f := (Disc.linear p x : ℝ × ℝ →ₗ[ℝ] ℂ)) (by simp [Complex.finrank_real_complex])).mp inj
  obtain ⟨h,hh⟩ := surj (Disc.map p x)
  have k := congrArg (fun L : ℝ × ℝ →L[ℝ] ℝ => L h) z
  simp only [Disc.normSqLinear_apply,hh,zero_apply] at k
  rw [mul_comm (conj _),Complex.mul_conj,Complex.ofReal_re] at k
  have n : Complex.normSq (Disc.map p x) = 1 / 9 := by
    rw [← Complex.sq_norm,hn]
    norm_num
  linarith

/-- For sites not on one line, each point of the frontier of the lobe of the copy is in the
closure of the set of parameters with nonzero weights at which the map to the disc of the copy
has norm above 1/3. -/
theorem frontier_rest (line : ¬Collinear ℝ (Set.range s))
    (hx : x ∈ frontier (Disc.lobe (Disc.copy s))) : x ∈ closure (rest (Disc.copy s)) :=
  closure_mono outer_sub_rest (frontier_outer (Disc.area_copy line) hx)

/-- For sites not on one line, the image of the frontier of the lobe of the copy under the
ratio has measure zero. -/
theorem caustic_null (line : ¬Collinear ℝ (Set.range s)) :
    MeasureTheory.volume (ratio s '' frontier (Disc.lobe (Disc.copy s))) = 0 := by
  haveI : MeasureTheory.Measure.IsAddHaarMeasure
      (MeasureTheory.volume : MeasureTheory.Measure (ℝ × ℝ)) :=
    MeasureTheory.Measure.prod.instIsAddHaarMeasure _ _
  have mem {y : ℝ × ℝ} (hy : y ∈ frontier (Disc.lobe (Disc.copy s))) :
      (∀ i, weights y i ≠ 0) ∧ ‖Disc.map (Disc.copy s) y‖ = 1 / 3 := by
    rw [Disc.lobe_frontier (Disc.area_copy line)] at hy
    refine ⟨fun i => ?_,hy.2⟩
    fin_cases i
    exacts [hy.1.1.ne',hy.1.2.1.ne',hy.1.2.2.1.ne]
  refine MeasureTheory.addHaar_image_eq_zero_of_det_fderivWithin_eq_zero MeasureTheory.volume
    (f' := fun y => fderiv ℝ (ratio s) y) (fun y hy => ?_) (fun y hy => ?_)
  · exact ((ratio_contDiffAt line (mem hy).1).differentiableAt
      (by norm_num)).hasFDerivAt.hasFDerivWithinAt
  · obtain ⟨a,a0,ha⟩ := kernel_third line (mem hy).1 (mem hy).2
    refine LinearMap.det_eq_zero_iff_ker_ne_bot.mpr fun hk => a0 ?_
    exact (LinearMap.ker_eq_bot'.mp hk) a ha

/-- For sites not on one line, the image of the frontier of the lobe of the copy under the
charge map beyond the edge has measure zero. -/
theorem caustic_null_beyond (line : ¬Collinear ℝ (Set.range s)) :
    MeasureTheory.volume (beyond s '' frontier (Disc.lobe (Disc.copy s))) = 0 := by
  have sub : frontier (Disc.lobe (Disc.copy s)) ⊆ Disc.far (Disc.copy s) := by
    rw [Disc.lobe_frontier (Disc.area_copy line)]
    exact fun _ hy => hy.1
  rw [← ((ratio_eqOn_beyond line).mono sub).image_eq]
  exact caustic_null line

end

end Max.Hypotheses.PolyMax.Offplane.Lobe

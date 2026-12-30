import Max.Hypotheses.PolyMax.Offplane.Three.Triangle.Rigid
import Max.Hypotheses.PolyMax.Offplane.Three.Disc.Lobe
import Max.Hypotheses.PolyMax.Offplane.Three.Disc.Charge

/-! # The triangle of three charges: crests beyond an edge

Three sites s of space, not on one line, and charges t with an equilibrium z. Write wᵢ for the
Coulomb weights of t at z, rᵢ for the distances of z from the sites and W = Σ wᵢ, and let
W ≠ 0. Let x be the parameter with weights λ = w / W and point z; one exists since z is the
barycentre of the sites for w. Write Ξ for the map of the copy (`Disc.copy`) and A for twice
the signed area of the copy. For (i, j, k) a permutation of (0, 1, 2) the squared sine of the
angle at z between sites i and j is λₖ² A² / (rᵢ² rⱼ²), so `Disc.norm_map_sq_area` for the
copy gives

  fold = 9/4 W² (1/9 − ‖Ξ‖²)

(`Triangle.fold_param`). No sign of the weights and no sign of the power Π of x is assumed.

Let the sites lie in the plane ⟪v, y⟫ = b with v a unit vector, let t₀ and t₁ be negative and
t₂ positive, and let z be an equilibrium with W ≤ 0 at which the second derivative of the
potential is negative on the nonzero vectors orthogonal to v. The charges are nonzero and the
sites are not on one line, so z lies in the plane (`Offplane.three_plane`), and
`Offplane.crest_iff` gives W < 0 and a positive fold. So λ₀, λ₁ > 0 > λ₂ and ‖Ξ‖ < 1/3. Then
‖Ξ‖ < 1, so λ₀ λ₁ λ₂ Π > 0 (`Disc.norm_map_lt_one_iff`) and Π < 0: x is in the lobe of the
copy (`Disc.lobe`), and t = (W Π) • `Triangle.charge s x` with W Π > 0 (`Triangle.crest_lobe`).

`Triangle.beyond s x` is the pair of the charges 0 and 1 of x divided by charge 2, and
`Triangle.Wide s` says that `Triangle.beyond s` is injective on the lobe of the copy. Two such
equilibria of t give two parameters of the lobe, with charges of which t is a positive
multiple, so with the same value of `Triangle.beyond s`. Hence for sites not on one line, in the
plane ⟪v, y⟫ = b with v a unit vector, with a positive charge at site 2 and negative charges at
sites 0 and 1, if `Triangle.Wide` holds then at most one equilibrium has weights of nonpositive
sum and second derivative of the potential negative on the nonzero vectors orthogonal to v
(`Triangle.crest_wide`). This replaces the inequality on the frontier for the sites inverted
about site 2 in `Triangle.crest` by injectivity of `Triangle.beyond` on the lobe of the copy of
the sites themselves (no inversion).
-/

namespace Max.Hypotheses.PolyMax.Offplane.Triangle

open Electrostatics Electrostatics.Kelvin EuclideanGeometry Finset Challenge Lone
open ComplexConjugate
open scoped RealInnerProductSpace

set_option autoImplicit false
noncomputable section

variable {p s : Fin 3 → Space} {q t : Fin 3 → ℝ} {v : Space} {b : ℝ}

/-- Charges 0 and 1 of the point divided by charge 2. -/
def beyond (s : Fin 3 → Space) (x : ℝ × ℝ) : ℝ × ℝ :=
  (charge s x 0 / charge s x 2, charge s x 1 / charge s x 2)

/-- The charge map beyond the edge from site 0 to site 1 is injective on the lobe of the
copy. -/
def Wide (s : Fin 3 → Space) : Prop :=
  Set.InjOn (beyond s) (Disc.lobe (Disc.copy s))

/-- The parameter of site j: weight j is 1 and the other two weights are 0. -/
private def vertex : Fin 3 → ℝ × ℝ :=
  ![(0, 0), (1, 0), (0, 1)]

/-- The point of the parameter of site j is site j. -/
private theorem point_vertex (s : Fin 3 → Space) (j : Fin 3) : point s (vertex j) = s j := by
  fin_cases j <;> simp [point,vertex,weights,Fin.sum_univ_three]

/-- The point of the complex plane of the parameter of site j is site j. -/
private theorem disc_vertex (c : Fin 3 → ℂ) (j : Fin 3) : Disc.point c (vertex j) = c j := by
  fin_cases j <;> simp [Disc.point,vertex,weights,Fin.sum_univ_three]

/-- For sites not on one line, the distance of sites i and j of the copy is that of sites i
and j. -/
private theorem side_copy (line : ¬Collinear ℝ (Set.range s)) (i j : Fin 3) :
    ‖Disc.copy s j - Disc.copy s i‖ = ‖s j - s i‖ := by
  have e := Disc.dist_copy line (vertex j) i
  rwa [point_vertex,disc_vertex,dist_eq_norm] at e

/-- The squared norm of P − Q is ‖P‖² − 2 Re (conj P Q) + ‖Q‖². -/
private theorem norm_sub_sq_c (P Q : ℂ) :
    ‖P - Q‖ ^ 2 = ‖P‖ ^ 2 - 2 * (conj P * Q).re + ‖Q‖ ^ 2 := by
  simp only [Complex.sq_norm,Complex.normSq_apply,Complex.sub_re,Complex.sub_im,Complex.mul_re,
    Complex.conj_re,Complex.conj_im]
  ring

/-- The square of Re (conj P Q) is ‖P‖² ‖Q‖² minus the square of Im (conj P Q). -/
private theorem re_sq_c (P Q : ℂ) :
    (conj P * Q).re ^ 2 = ‖P‖ ^ 2 * ‖Q‖ ^ 2 - (conj P * Q).im ^ 2 := by
  simp only [Complex.sq_norm,Complex.normSq_apply,Complex.mul_re,Complex.mul_im,Complex.conj_re,
    Complex.conj_im]
  ring

/-- For sites not on one line, the squared inner product of the point minus sites i and j is
the product of the squared distances of the point from sites i and j, minus the square of the
imaginary part of the conjugate of the point of the copy minus site i of the copy times the
point of the copy minus site j of the copy. -/
private theorem inner_sq_copy (line : ¬Collinear ℝ (Set.range s)) (x : ℝ × ℝ) (i j : Fin 3) :
    ⟪point s x - s i, point s x - s j⟫ ^ 2 =
      dist (point s x) (s i) ^ 2 * dist (point s x) (s j) ^ 2 -
        (conj (Disc.point (Disc.copy s) x - Disc.copy s i) *
          (Disc.point (Disc.copy s) x - Disc.copy s j)).im ^ 2 := by
  have a := norm_sub_sq_real (point s x - s i) (point s x - s j)
  have c := norm_sub_sq_c (Disc.point (Disc.copy s) x - Disc.copy s i)
    (Disc.point (Disc.copy s) x - Disc.copy s j)
  rw [sub_sub_sub_cancel_left] at a c
  rw [side_copy line,Disc.dist_copy line,Disc.dist_copy line,dist_eq_norm,dist_eq_norm] at c
  have e : ⟪point s x - s i, point s x - s j⟫ =
      (conj (Disc.point (Disc.copy s) x - Disc.copy s i) *
        (Disc.point (Disc.copy s) x - Disc.copy s j)).re := by
    linarith
  rw [e,re_sq_c,Disc.dist_copy line,Disc.dist_copy line]

/-- For sites s not on one line, an equilibrium z of charges t whose Coulomb weights have
nonzero sum W, and a parameter x whose weights are the Coulomb weights divided by W and whose
point is z, the fold of t at z is 9/4 times W² times the difference of 1/9 and the squared norm
of the map of the copy at x. -/
theorem fold_param {z : Space} (eq : Equilibrium s t z) (hW : ∑ i, weight s t z i ≠ 0)
    {x : ℝ × ℝ} (hx : ∀ i, weights x i = weight s t z i / ∑ j, weight s t z j)
    (hz : point s x = z) (line : ¬Collinear ℝ (Set.range s)) :
    fold s t z =
      9 / 4 * (∑ i, weight s t z i) ^ 2 * (1 / 9 - ‖Disc.map (Disc.copy s) x‖ ^ 2) := by
  obtain ⟨W,hW'⟩ : ∃ W : ℝ, W = ∑ i, weight s t z i := ⟨_,rfl⟩
  rw [← hW'] at hW hx ⊢
  have hw (i : Fin 3) : weight s t z i = W * weights x i := by
    rw [hx i]
    field_simp
  subst hz
  have r (i : Fin 3) : dist (point s x) (s i) ≠ 0 := dist_ne_zero.mpr (eq.1 i)
  have off (i : Fin 3) : Disc.point (Disc.copy s) x ≠ Disc.copy s i := fun h =>
    r i (by rw [← Disc.dist_copy line,h,sub_self,norm_zero])
  have diag (i : Fin 3) : ⟪point s x - s i, point s x - s i⟫ = dist (point s x) (s i) ^ 2 := by
    rw [real_inner_self_eq_norm_sq,dist_eq_norm]
  have c01 : ⟪point s x - s 0, point s x - s 1⟫ ^ 2 =
      dist (point s x) (s 0) ^ 2 * dist (point s x) (s 1) ^ 2 -
        weights x 2 ^ 2 * Disc.area (Disc.copy s) ^ 2 := by
    rw [inner_sq_copy line,Disc.cross_zero_one,mul_pow]
  have c02 : ⟪point s x - s 0, point s x - s 2⟫ ^ 2 =
      dist (point s x) (s 0) ^ 2 * dist (point s x) (s 2) ^ 2 -
        weights x 1 ^ 2 * Disc.area (Disc.copy s) ^ 2 := by
    rw [real_inner_comm (point s x - s 2),inner_sq_copy line,Disc.cross_two_zero,mul_pow,
      mul_comm (dist (point s x) (s 2) ^ 2)]
  have c12 : ⟪point s x - s 1, point s x - s 2⟫ ^ 2 =
      dist (point s x) (s 1) ^ 2 * dist (point s x) (s 2) ^ 2 -
        weights x 0 ^ 2 * Disc.area (Disc.copy s) ^ 2 := by
    rw [inner_sq_copy line,Disc.cross_one_two,mul_pow]
  have m := Disc.norm_map_sq_area off
  simp only [Disc.dist_copy line] at m
  simp only [fold,hw,Fin.sum_univ_three,diag,
    real_inner_comm (point s x - s 0) (point s x - s 1),
    real_inner_comm (point s x - s 0) (point s x - s 2),
    real_inner_comm (point s x - s 1) (point s x - s 2),
    c01,c02,c12]
  rw [m]
  have := r 0
  have := r 1
  have := r 2
  simp only [weights,Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_two,
    Matrix.tail_cons,Matrix.head_cons]
  field_simp
  ring

/-- Let the sites s, not on one line, lie in the plane where the inner product with the unit
vector v is b, and let the charges t be negative at sites 0 and 1 and positive at site 2. Each
equilibrium z of t with weights of nonpositive sum at which the second derivative of the
potential is negative on the nonzero vectors orthogonal to v is the point of a parameter of the
lobe of the copy, and t is a positive multiple of the charges of that parameter. -/
theorem crest_lobe (hv : ‖v‖ = 1) (level : ∀ j, ⟪v, s j⟫ = b)
    (line : ¬Collinear ℝ (Set.range s)) (h2 : 0 < t 2) (h0 : t 0 < 0) (h1 : t 1 < 0)
    {z : Space} (hz : z ∈ light s t)
    (crest : ∀ u : Space, ⟪v, u⟫ = 0 → u ≠ 0 →
      iteratedFDeriv ℝ 2 (potential t s) z ![u, u] < 0) :
    ∃ x ∈ Disc.lobe (Disc.copy s), point s x = z ∧ ∃ k : ℝ, 0 < k ∧ t = k • charge s x := by
  have nz (j : Fin 3) : t j ≠ 0 := by
    fin_cases j
    exacts [h0.ne,h1.ne,h2.ne']
  have eq : Equilibrium s t z := mem_iff.mp hz.1
  have r (i : Fin 3) : 0 < dist z (s i) := dist_pos.mpr (eq.1 i)
  obtain ⟨neg,fpos⟩ := (crest_iff hv level (three_plane level line nz hz.1) eq.1).mp crest
  obtain ⟨W,hW⟩ : ∃ W : ℝ, W = ∑ i, weight s t z i := ⟨_,rfl⟩
  rw [← hW] at neg
  have mom : W • z = ∑ i, weight s t z i • s i := by
    rw [hW]
    exact centre hz.1
  obtain ⟨x,hx⟩ : ∃ x : ℝ × ℝ, x = (weight s t z 1 / W, weight s t z 2 / W) := ⟨_,rfl⟩
  have lam (i : Fin 3) : weights x i = weight s t z i / W := by
    rw [hx]
    fin_cases i
    · show 1 - weight s t z 1 / W - weight s t z 2 / W = weight s t z 0 / W
      have e : W = weight s t z 0 + weight s t z 1 + weight s t z 2 := by
        rw [hW,Fin.sum_univ_three]
      have := neg.ne
      field_simp
      linarith
    · rfl
    · rfl
  have hP : point s x = z := by
    simp only [point,lam,div_eq_inv_mul,mul_smul]
    rw [← smul_sum,← mom,smul_smul,inv_mul_cancel₀ neg.ne,one_smul]
  have f := fold_param eq (hW ▸ neg.ne) (fun i => hW ▸ lam i) hP line
  rw [← hW] at f
  have small : ‖Disc.map (Disc.copy s) x‖ < 1 / 3 := by
    rw [f] at fpos
    have d := pos_of_mul_pos_right fpos (by positivity)
    have n := norm_nonneg (Disc.map (Disc.copy s) x)
    nlinarith
  have w (i : Fin 3) : weight s t z i = t i / dist z (s i) ^ 3 := rfl
  have l0 : 0 < weights x 0 := by
    rw [lam,w]
    exact div_pos_of_neg_of_neg (div_neg_of_neg_of_pos h0 (pow_pos (r 0) 3)) neg
  have l1 : 0 < weights x 1 := by
    rw [lam,w]
    exact div_pos_of_neg_of_neg (div_neg_of_neg_of_pos h1 (pow_pos (r 1) 3)) neg
  have l2 : weights x 2 < 0 := by
    rw [lam,w]
    exact div_neg_of_pos_of_neg (div_pos h2 (pow_pos (r 2) 3)) neg
  have off := Disc.off_of_ne (x := x) (Disc.area_copy line) fun i => by
    fin_cases i
    exacts [l0.ne',l1.ne',l2.ne]
  have one := (Disc.norm_map_lt_one_iff (Disc.area_copy line) off).mp (by linarith)
  have Pneg : Disc.power (Disc.copy s) x < 0 :=
    neg_of_mul_pos_right one (mul_neg_of_pos_of_neg (mul_pos l0 l1) l2).le
  have Pn : power s x < 0 := by
    rw [Disc.power_copy_eq line]
    exact Pneg
  refine ⟨x,⟨⟨l0,l1,l2,Pneg⟩,small⟩,hP,W * power s x,mul_pos_of_neg_of_neg neg Pn,?_⟩
  funext i
  have := (r i).ne'
  have := Pn.ne
  have := neg.ne
  rw [Pi.smul_apply,smul_eq_mul,charge,hP,lam,w]
  field_simp

/-- Let the sites p, not on one line, lie in the plane where the inner product with the unit
vector v is b, and let the charges q be positive at site 2 and negative at sites 0 and 1. If the
map taking a parameter to its charges 0 and 1 divided by its charge 2 is injective on the lobe
of the copy, then at most one equilibrium has weights of nonpositive sum and second derivative
of the potential negative on the nonzero vectors orthogonal to v. -/
theorem crest_wide (hv : ‖v‖ = 1) (level : ∀ j, ⟪v, p j⟫ = b)
    (line : ¬Collinear ℝ (Set.range p)) (hk : 0 < q 2) (neg : ∀ j, j ≠ 2 → q j < 0)
    (wide : Wide p) :
    {x ∈ light p q | ∀ u : Space, ⟪v, u⟫ = 0 → u ≠ 0 →
      iteratedFDeriv ℝ 2 (potential q p) x ![u, u] < 0}.Subsingleton := by
  have h0 := neg 0 (by decide)
  have h1 := neg 1 (by decide)
  have ratio {x : ℝ × ℝ} {k : ℝ} (k0 : 0 < k) (hq : q = k • charge p x) :
      beyond p x = (q 0 / q 2, q 1 / q 2) := by
    rw [hq]
    simp only [beyond,Pi.smul_apply,smul_eq_mul]
    rw [mul_div_mul_left _ _ k0.ne',mul_div_mul_left _ _ k0.ne']
  rintro y ⟨hy,cy⟩ z ⟨hz,cz⟩
  obtain ⟨x,hx,ex,k,k0,hq⟩ := crest_lobe hv level line hk h0 h1 hy cy
  obtain ⟨x',hx',ex',k',k0',hq'⟩ := crest_lobe hv level line hk h0 h1 hz cz
  rw [← ex,← ex',wide hx hx' ((ratio k0 hq).trans (ratio k0' hq').symm)]

end

end Max.Hypotheses.PolyMax.Offplane.Triangle

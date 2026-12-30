import Max.Hypotheses.PolyMax.Offplane.Field
import Max.Hypotheses.PolyMax.Offplane.Position
import Max.Hypotheses.PolyMax.Splitting.Coulomb

/-! # The potential with every charge but one positive

Every charge is positive except possibly the one at a marked site. At an
equilibrium off the plane of the sites the weights are an affine
dependency of the sites. Since the inverse square root lies above its
tangent lines, the potential at any point that is not a site is bounded
below by its value at the equilibrium plus a term in the distances of
the two points to the marked site. Among the points at the distance of
the equilibrium from the marked site that are not sites, the potential
is therefore least at the equilibrium.

Suppose the sites are not on one line. At a point that is not a site
and whose weights have nonpositive sum, the Hessian of the potential is
negative on the displacement from the marked site. Every equilibrium
off the plane is then nondegenerate.
-/

namespace Max.Hypotheses.PolyMax.Offplane

open Electrostatics Finset Challenge
open scoped RealInnerProductSpace

set_option autoImplicit false
noncomputable section

variable {n : ℕ} {p : Fin n → Space} {q : Fin n → ℝ} {v x y : Space} {b : ℝ} {k : Fin n}

/-- For positive r and s, the inverse square root at the square of s is at least its
tangent line at the square of r. -/
private theorem tangent {r s : ℝ} (hr : 0 < r) (hs : 0 < s) :
    0 ≤ 1 / s - 1 / r + (s ^ 2 - r ^ 2) / (2 * r ^ 3) := by
  have eq : 1 / s - 1 / r + (s ^ 2 - r ^ 2) / (2 * r ^ 3) =
      (s - r) ^ 2 * (s + 2 * r) / (2 * r ^ 3 * s) := by
    field_simp
    ring
  rw [eq]
  positivity

/-- With every charge but that of site k positive, let x be an equilibrium off the plane of
the sites and y a point that is not a site. The potential at y is at least the potential at
x plus the charge of site k times the height of the inverse square root above its tangent
line at the squared distance from x to site k, taken at the squared distance from y to
site k. -/
theorem support (level : ∀ j, ⟪v, p j⟫ = b) (pos : ∀ j, j ≠ k → 0 < q j)
    (hx : x ∈ equilibria q p) (off : ⟪v, x⟫ ≠ b) (hy : ∀ j, y ≠ p j) :
    potential q p x + q k * (1 / dist y (p k) - 1 / dist x (p k) +
      (dist y (p k) ^ 2 - dist x (p k) ^ 2) / (2 * dist x (p k) ^ 3)) ≤ potential q p y := by
  have w := (equilibrium_iff level off).mp hx
  have away := (mem_iff.mp hx).1
  let T (j : Fin n) := q j * (1 / dist y (p j) - 1 / dist x (p j) +
    (dist y (p j) ^ 2 - dist x (p j) ^ 2) / (2 * dist x (p j) ^ 3))
  have eq : potential q p y - potential q p x = ∑ j, T j := by
    calc _ = ∑ j, T j - 1 / 2 * (∑ j, weight p q x j * dist y (p j) ^ 2 -
          ∑ j, weight p q x j * dist x (p j) ^ 2) := by
          simp only [potential,Kelvin.potential,T,weight,mul_sum,← sum_sub_distrib]
          exact sum_congr rfl fun j _ => by ring
      _ = _ := by rw [moment w,moment w,sub_self,mul_zero,sub_zero]
  have rest : 0 ≤ ∑ j ∈ univ.erase k, T j := sum_nonneg fun j hj =>
    mul_nonneg (pos j (ne_of_mem_erase hj)).le
      (tangent (dist_pos.mpr (away j)) (dist_pos.mpr (hy j)))
  have split := add_sum_erase univ T (mem_univ k)
  linarith

/-- With every charge but that of site k positive, an equilibrium off the plane of the sites
minimizes the potential among the points at its distance from site k that are not sites. -/
theorem lone_min (level : ∀ j, ⟪v, p j⟫ = b) (pos : ∀ j, j ≠ k → 0 < q j)
    (hx : x ∈ equilibria q p) (off : ⟪v, x⟫ ≠ b) (hy : ∀ j, y ≠ p j)
    (same : dist y (p k) = dist x (p k)) : potential q p x ≤ potential q p y := by
  have h := support level pos hx off hy
  rwa [same,sub_self,sub_self,zero_div,add_zero,mul_zero,add_zero] at h

/-- The Hessian of the potential on a repeated direction at a point that is not a site. -/
theorem hessian_self (hy : ∀ j, y ≠ p j) (a : Space) :
    iteratedFDeriv ℝ 2 (potential q p) y ![a, a] =
      3 * ∑ j, q j / dist y (p j) ^ 5 * ⟪y - p j, a⟫ ^ 2 -
        (∑ j, weight p q y j) * ‖a‖ ^ 2 := by
  rw [hessian_apply hy,fderiv_field hy,jacobian_apply,sum_inner,mul_sum,sum_mul,
    ← sum_sub_distrib,← sum_neg_distrib]
  refine sum_congr rfl fun j _ => ?_
  rw [inner_sub_left,real_inner_smul_left,real_inner_smul_left,real_inner_self_eq_norm_sq,weight]
  ring

/-- A vector with equality in the Cauchy-Schwarz inequality against a nonzero vector is a
multiple of it. -/
private theorem parallel {a c : Space} (hc : c ≠ 0)
    (h : ‖a‖ ^ 2 * ‖c‖ ^ 2 - ⟪a, c⟫ ^ 2 = 0) : a = (⟪a, c⟫ / ‖c‖ ^ 2) • c := by
  have hn : ‖c‖ ^ 2 ≠ 0 := pow_ne_zero 2 (norm_ne_zero_iff.mpr hc)
  rw [← sub_eq_zero,← norm_eq_zero,← sq_eq_zero_iff,norm_sub_sq_real,norm_smul,
    real_inner_smul_right,mul_pow,Real.norm_eq_abs,sq_abs]
  field_simp
  linear_combination h

/-- With every charge but that of site k positive and the sites not on one line, the Hessian
of the potential is negative on the displacement from site k at a point that is not a site
and whose weights have nonpositive sum. -/
theorem radial (line : ¬Collinear ℝ (Set.range p)) (pos : ∀ j, j ≠ k → 0 < q j)
    (hy : ∀ j, y ≠ p j) (mass : ∑ j, weight p q y j ≤ 0) :
    iteratedFDeriv ℝ 2 (potential q p) y ![y - p k, y - p k] < 0 := by
  have r (j : Fin n) := dist_pos.mpr (hy j)
  let A (j : Fin n) := ‖y - p j‖ ^ 2 * ‖y - p k‖ ^ 2 - ⟪y - p j, y - p k⟫ ^ 2
  have eq : iteratedFDeriv ℝ 2 (potential q p) y ![y - p k, y - p k] =
      2 * ‖y - p k‖ ^ 2 * ∑ j, weight p q y j - 3 * ∑ j, q j / dist y (p j) ^ 5 * A j := by
    have e : ∑ j, q j / dist y (p j) ^ 5 * A j = ‖y - p k‖ ^ 2 * ∑ j, weight p q y j -
        ∑ j, q j / dist y (p j) ^ 5 * ⟪y - p j, y - p k⟫ ^ 2 := by
      rw [mul_sum,← sum_sub_distrib]
      refine sum_congr rfl fun j _ => ?_
      have ne := (r j).ne'
      simp only [A,weight,← dist_eq_norm]
      field_simp
    rw [hessian_self hy,e]
    ring
  have own : A k = 0 := by
    simp only [A,real_inner_self_eq_norm_sq]
    ring
  have term (j : Fin n) (_ : j ∈ univ) : 0 ≤ q j / dist y (p j) ^ 5 * A j := by
    by_cases h : j = k
    · rw [h,own,mul_zero]
    · refine mul_nonneg (div_pos (pos j h) (pow_pos (r j) 5)).le (sub_nonneg.mpr ?_)
      have cs := real_inner_mul_inner_self_le (y - p j) (y - p k)
      rw [real_inner_self_eq_norm_sq,real_inner_self_eq_norm_sq] at cs
      linarith
  by_contra no
  rw [eq] at no
  have zero : ∑ j, q j / dist y (p j) ^ 5 * A j = 0 := by
    have m := mul_nonpos_of_nonneg_of_nonpos (sq_nonneg ‖y - p k‖) mass
    exact le_antisymm (by linarith) (sum_nonneg term)
  have flat (j : Fin n) : A j = 0 := by
    by_cases h : j = k
    · rw [h,own]
    · exact (mul_eq_zero.mp ((sum_eq_zero_iff_of_nonneg term).mp zero j (mem_univ j))).resolve_left
        (div_pos (pos j h) (pow_pos (r j) 5)).ne'
  refine line ((collinear_iff_exists_forall_eq_smul_vadd _).mpr ⟨y,y - p k,?_⟩)
  rintro _ ⟨j,rfl⟩
  refine ⟨-(⟪y - p j, y - p k⟫ / ‖y - p k‖ ^ 2),?_⟩
  rw [vadd_eq_add,neg_smul,← parallel (sub_ne_zero.mpr (hy k)) (flat j),neg_sub,sub_add_cancel]

/-- With every charge but one positive, an equilibrium off the plane of the sites is
nondegenerate, unless the sites are on one line. -/
theorem lone_regular (hv : ‖v‖ = 1) (level : ∀ j, ⟪v, p j⟫ = b)
    (line : ¬Collinear ℝ (Set.range p)) (pos : ∀ j, j ≠ k → 0 < q j)
    (hx : x ∈ equilibria q p) (off : ⟪v, x⟫ ≠ b) :
    HasNondegenerateHessianAt (potential q p) x := by
  intro a ne
  by_contra! flat
  have away := (mem_iff.mp hx).1
  have mass := ((equilibrium_iff level off).mp hx).1
  have null : fderiv ℝ (field p q) x a = 0 := by
    have h := flat (fderiv ℝ (field p q) x a)
    rwa [hessian_apply away,neg_eq_zero,inner_self_eq_zero] at h
  have form (z : Space) : iteratedFDeriv ℝ 2 (potential q p) x ![z, z] =
      3 * ∑ j, q j / dist x (p j) ^ 5 * ⟪x - p j, z⟫ ^ 2 := by
    rw [hessian_self away,mass,zero_mul,sub_zero]
  have term {z : Space} (hz : ⟪x - p k, z⟫ = 0) (j : Fin n) (_ : j ∈ univ) :
      0 ≤ q j / dist x (p j) ^ 5 * ⟪x - p j, z⟫ ^ 2 := by
    by_cases h : j = k
    · rw [h,hz,zero_pow two_ne_zero,mul_zero]
    · exact mul_nonneg (div_pos (pos j h) (pow_pos (dist_pos.mpr (away j)) 5)).le (sq_nonneg _)
  have slide (t : ℝ) :
      iteratedFDeriv ℝ 2 (potential q p) x ![x - p k + t • a, x - p k + t • a] =
        iteratedFDeriv ℝ 2 (potential q p) x ![x - p k, x - p k] := by
    rw [hessian_apply away,hessian_apply away,map_add,map_smul,null,smul_zero,add_zero,
      inner_add_right,real_inner_smul_right,symmetric_fderiv_field away q (x - p k) a,null,
      inner_zero_right,mul_zero,add_zero]
  have perp : ⟪x - p k, a⟫ = 0 := by
    by_contra c
    have hz : ⟪x - p k, x - p k + (-(‖x - p k‖ ^ 2 / ⟪x - p k, a⟫)) • a⟫ = 0 := by
      rw [inner_add_right,real_inner_smul_right,neg_mul,div_mul_cancel₀ _ c,
        real_inner_self_eq_norm_sq,add_neg_cancel]
    have nonneg := mul_nonneg (by norm_num : (0:ℝ) ≤ 3) (sum_nonneg (term hz))
    rw [← form,slide] at nonneg
    exact (radial line pos away mass.le).not_ge nonneg
  have zero := flat a
  rw [form] at zero
  have each := (sum_eq_zero_iff_of_nonneg (term perp)).mp (by linarith)
  have cut (j : Fin n) : ⟪a, p j⟫ = ⟪a, x⟫ := by
    have h : ⟪x - p j, a⟫ = 0 := by
      by_cases e : j = k
      · rw [e,perp]
      · exact (pow_eq_zero_iff two_ne_zero).mp
          ((mul_eq_zero.mp (each j (mem_univ j))).resolve_left
            (div_pos (pos j e) (pow_pos (dist_pos.mpr (away j)) 5)).ne')
    rw [inner_sub_left,real_inner_comm a x,real_inner_comm a (p j)] at h
    linarith
  have skew : a = ⟪v, a⟫ • v :=
    of_not_not fun skew => line (collinear_of_level hv level skew cut)
  rw [skew,real_inner_smul_right,inner_sub_left,real_inner_comm v x,real_inner_comm v (p k),
    level] at perp
  rcases mul_eq_zero.mp perp with h0 | h0
  · exact ne (by rw [skew,h0,zero_smul])
  · exact off (sub_eq_zero.mp h0)

end
end Max.Hypotheses.PolyMax.Offplane

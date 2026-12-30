import Max.Hypotheses.PolyMax.Offplane.Three.Triangle.Caustic
import Max.Hypotheses.PolyMax.Offplane.Three.Disc.Region
import Max.Hypotheses.PolyMax.Lone.Minimum

/-! # The triangle of three like charges: the parameters of the equilibria

Three sites s of space, not on one line. The ratio of a charge vector t is
(t₁/σ, t₂/σ) with σ = t₀ + t₁ + t₂ (`Triangle.ratio`); the normalised charges of a parameter
are the ratio of its charges (`Triangle.normal_eq`). The ratio does not change under scaling
by a nonzero real (`Triangle.ratio_smul`), and vectors of nonzero sums with one ratio are
multiples of each other by the quotient of the sums (`Triangle.smul_of_ratio`).

For positive weights the charges of the point are positive (`Triangle.charge_pos_of_pos`).
An equilibrium z of positive charges t is the point of a parameter x with positive weights,
and t is a positive multiple of the charges of x (`Triangle.param`): the weights of x are the
Coulomb weights of t at z divided by their sum, as in `Triangle.cover`. This needs no
condition on the sites.

Equilibrium and the sign of the second derivative of the potential pass to positive multiples
of the charges. So the equilibria of positive charges t are the points of the parameters with
positive weights whose normalised charges are the ratio of t (`Triangle.equilibria_eq`), and
those at which the second derivative is positive on the plane of the sites are the points of
the parameters of the region with that ratio (`Triangle.minima_eq`).

At such a parameter x with ‖Ξ x‖ ≠ 1/3, Ξ the map to the disc, the equilibrium is
nondegenerate (`Triangle.regular`): the determinant of the derivative of the field is the sum
of the weights times the fold (`Offplane.det_field`), the sum is positive, and the fold is a
positive multiple of 1/9 − ‖Ξ x‖² (`Disc.fold_eq`).
-/

namespace Max.Hypotheses.PolyMax.Offplane.Triangle

open Electrostatics Finset Challenge
open scoped RealInnerProductSpace

set_option autoImplicit false
noncomputable section

variable {s : Fin 3 → Space} {v : Space} {b : ℝ}

/-- The entries 1 and 2 of a charge vector divided by the sum of its entries. -/
def ratio (t : Fin 3 → ℝ) : ℝ × ℝ :=
  (t 1 / ∑ i, t i, t 2 / ∑ i, t i)

/-- The normalised charges are the ratio of the charges. -/
theorem normal_eq (s : Fin 3 → Space) (x : ℝ × ℝ) : normal s x = ratio (charge s x) :=
  rfl

/-- Scaling by a nonzero real does not change the ratio. -/
theorem ratio_smul {k : ℝ} (hk : k ≠ 0) (t : Fin 3 → ℝ) : ratio (k • t) = ratio t := by
  have hs : ∑ i, (k • t) i = k * ∑ i, t i := by
    rw [mul_sum]
    rfl
  rw [ratio,ratio,hs]
  simp only [Pi.smul_apply,smul_eq_mul]
  rw [mul_div_mul_left _ _ hk,mul_div_mul_left _ _ hk]

/-- Vectors of nonzero sums with one ratio: the first is the second scaled by the quotient of
the sums. -/
theorem smul_of_ratio {t u : Fin 3 → ℝ} (ht : ∑ i, t i ≠ 0) (hu : ∑ i, u i ≠ 0)
    (e : ratio t = ratio u) : t = ((∑ i, t i) / ∑ i, u i) • u := by
  have e1 := congrArg Prod.fst e
  have e2 := congrArg Prod.snd e
  simp only [ratio] at e1 e2
  rw [div_eq_div_iff ht hu] at e1 e2
  simp only [Fin.sum_univ_three] at ht hu e1 e2 ⊢
  funext i
  rw [Pi.smul_apply,smul_eq_mul,div_mul_eq_mul_div,eq_div_iff hu]
  fin_cases i
  · simp only [Fin.zero_eta,Fin.isValue]
    linear_combination -e1 - e2
  · simp only [Fin.mk_one,Fin.isValue]
    linear_combination e1
  · simp only [Fin.reduceFinMk,Fin.isValue]
    linear_combination e2

/-- For sites not on one line and positive weights the charges of the point are positive. -/
theorem charge_pos_of_pos (line : ¬Collinear ℝ (Set.range s)) {x : ℝ × ℝ}
    (hx : x ∈ Disc.inside) (i : Fin 3) : 0 < charge s x i :=
  div_pos (mul_pos (hx i) (pow_pos (dist_pos.mpr (away line hx i)) 3))
    (power_pos_of_pos line hx)

/-- An equilibrium of positive charges at three sites is the point of a parameter with
positive weights, and the charges are a positive multiple of the charges of that
parameter. -/
theorem param {t : Fin 3 → ℝ} {z : Space} (pos : ∀ i, 0 < t i) (eq : Equilibrium s t z) :
    ∃ x ∈ Disc.inside, point s x = z ∧ ∃ k : ℝ, 0 < k ∧ t = k • charge s x := by
  have hz : z ∈ equilibria t s := mem_iff.mpr eq
  have r (i : Fin 3) : 0 < dist z (s i) := dist_pos.mpr (eq.1 i)
  obtain ⟨w,hw⟩ : ∃ w : Fin 3 → ℝ, ∀ i, w i = t i / dist z (s i) ^ 3 := ⟨_,fun _ => rfl⟩
  have wpos (i : Fin 3) : 0 < w i := by
    rw [hw]
    exact div_pos (pos i) (pow_pos (r i) 3)
  obtain ⟨W,hW⟩ : ∃ W : ℝ, W = ∑ i, w i := ⟨_,rfl⟩
  have Wpos : 0 < W := by
    rw [hW]
    exact sum_pos (fun i _ => wpos i) univ_nonempty
  have mom : W • z = ∑ i, w i • s i := by
    have c := centre hz
    simp only [weight,← hw] at c
    rw [hW,c]
  obtain ⟨x,hx⟩ : ∃ x : ℝ × ℝ, x = (w 1 / W, w 2 / W) := ⟨_,rfl⟩
  have lam (i : Fin 3) : weights x i = w i / W := by
    rw [hx]
    fin_cases i
    · show 1 - w 1 / W - w 2 / W = w 0 / W
      rw [hW,Fin.sum_univ_three] at Wpos ⊢
      field_simp
      ring
    · rfl
    · rfl
  have hP : point s x = z := by
    simp only [point,lam,div_eq_inv_mul,mul_smul]
    rw [← smul_sum,← mom,smul_smul,inv_mul_cancel₀ Wpos.ne',one_smul]
  have Ppos : 0 < power s x := by
    simp only [power,hP,lam]
    exact sum_pos (fun i _ => mul_pos (div_pos (wpos i) Wpos) (pow_pos (r i) 2)) univ_nonempty
  have ht : t = (W * power s x) • charge s x := by
    funext i
    have := (r i).ne'
    have := Ppos.ne'
    have := Wpos.ne'
    rw [Pi.smul_apply,smul_eq_mul,charge,hP,lam,hw]
    field_simp
  refine ⟨x,fun i => ?_,hP,W * power s x,mul_pos Wpos Ppos,ht⟩
  rw [lam]
  exact div_pos (wpos i) Wpos

/-- An equilibrium of charges is an equilibrium of each multiple of them. -/
private theorem equilibrium_smul (k : ℝ) {t : Fin 3 → ℝ} {z : Space}
    (eq : Equilibrium s t z) : Equilibrium s (k • t) z := by
  refine ⟨eq.1,?_⟩
  have f : field s (k • t) z = k • field s t z := by
    simp only [field,weight,Pi.smul_apply,smul_eq_mul,mul_div_assoc,mul_smul,smul_sum]
  rw [f,eq.2,smul_zero]

/-- Away from the sites, the second derivative of the potential of k times the charges along
a is k times that of the charges. -/
private theorem hessian_smul (k : ℝ) (t : Fin 3 → ℝ) {z : Space} (az : ∀ i, z ≠ s i)
    (a : Space) : iteratedFDeriv ℝ 2 (Kelvin.potential s (k • t)) z ![a, a] =
      k * iteratedFDeriv ℝ 2 (Kelvin.potential s t) z ![a, a] := by
  have fn : Kelvin.potential s (k • t) = k • Kelvin.potential s t :=
    funext fun y => Frontier.potential_smul s k t y
  rw [fn,iteratedFDeriv_const_smul_apply (Lone.smooth (q := t) az),
    ContinuousMultilinearMap.smul_apply,smul_eq_mul]

/-- For sites not on one line, positive charges t and a parameter with positive weights whose
normalised charges are the ratio of t, t is a positive multiple of the charges of the
parameter. -/
private theorem scale (line : ¬Collinear ℝ (Set.range s)) {t : Fin 3 → ℝ} (pos : ∀ i, 0 < t i)
    {x : ℝ × ℝ} (hx : x ∈ Disc.inside) (e : normal s x = ratio t) :
    ∃ k : ℝ, 0 < k ∧ t = k • charge s x := by
  have ht : 0 < ∑ i, t i := sum_pos (fun i _ => pos i) univ_nonempty
  have hc : 0 < ∑ i, charge s x i :=
    sum_pos (fun i _ => charge_pos_of_pos line hx i) univ_nonempty
  exact ⟨_,div_pos ht hc,smul_of_ratio ht.ne' hc.ne' (e.symm.trans (normal_eq s x))⟩

/-- The equilibria of positive charges at sites not on one line are the points of the
parameters with positive weights whose normalised charges are the ratio of the charges. -/
theorem equilibria_eq (line : ¬Collinear ℝ (Set.range s)) {t : Fin 3 → ℝ} (pos : ∀ i, 0 < t i) :
    equilibria t s = point s '' {x | x ∈ Disc.inside ∧ normal s x = ratio t} := by
  ext z
  constructor
  · intro hz
    obtain ⟨x,hx,rfl,k,hk,e⟩ := param pos (mem_iff.mp hz)
    exact ⟨x,⟨hx,by rw [normal_eq,e,ratio_smul hk.ne']⟩,rfl⟩
  · rintro ⟨x,⟨hx,e⟩,rfl⟩
    obtain ⟨k,-,rfl⟩ := scale line pos hx e
    exact mem_iff.mpr (equilibrium_smul k (equilibrium line hx))

/-- For sites not on one line, in the plane where the inner product with the unit vector v is
b: the equilibria of positive charges at which the second derivative of the potential is
positive on the nonzero vectors orthogonal to v are the points of the parameters of the region
whose normalised charges are the ratio of the charges. -/
theorem minima_eq (hv : ‖v‖ = 1) (level : ∀ i, ⟪v, s i⟫ = b)
    (line : ¬Collinear ℝ (Set.range s)) {t : Fin 3 → ℝ} (pos : ∀ i, 0 < t i) :
    {z | Equilibrium s t z ∧ ∀ a ∈ (ℝ ∙ v)ᗮ, a ≠ 0 →
      0 < iteratedFDeriv ℝ 2 (Kelvin.potential s t) z ![a, a]} =
      point s '' {x | x ∈ region s ∧ normal s x = ratio t} := by
  ext z
  constructor
  · rintro ⟨eq,hess⟩
    obtain ⟨x,hx,rfl,k,hk,e⟩ := cover hv level line pos eq hess
    exact ⟨x,⟨hx,by rw [normal_eq,e,ratio_smul hk.ne']⟩,rfl⟩
  · rintro ⟨x,⟨hx,e⟩,rfl⟩
    obtain ⟨k,hk,rfl⟩ := scale line pos hx.1 e
    refine ⟨equilibrium_smul k (equilibrium line hx.1),fun a ha a0 => ?_⟩
    rw [hessian_smul k _ (away line hx.1)]
    exact mul_pos hk (hessian_pos hv level line hx a
      (Submodule.mem_orthogonal_singleton_iff_inner_right.mp ha) a0)

/-- For sites not on one line, at a parameter with positive weights whose normalised charges
are the ratio of positive charges t, and at which the map to the disc of the copy of the
sites has norm other than 1/3, the potential of t has a nondegenerate second derivative at
the point of the parameter. -/
theorem regular (line : ¬Collinear ℝ (Set.range s)) {t : Fin 3 → ℝ} (pos : ∀ i, 0 < t i)
    {x : ℝ × ℝ} (hx : x ∈ Disc.inside) (e : normal s x = ratio t)
    (off : ‖Disc.map (Disc.copy s) x‖ ≠ 1 / 3) :
    HasNondegenerateHessianAt (potential t s) (point s x) := by
  obtain ⟨k,hk,rfl⟩ := scale line pos hx e
  have ax := away line hx
  obtain ⟨v,hv,b,level⟩ := three_level s
  rw [hessian_iff ax]
  have W : 0 < ∑ j, weight s (k • charge s x) (point s x) j :=
    sum_pos (fun j _ => div_pos (mul_pos hk (charge_pos_of_pos line hx j))
      (pow_pos (dist_pos.mpr (ax j)) 3)) univ_nonempty
  have m : 1 / 9 - ‖Disc.map (Disc.copy s) x‖ ^ 2 ≠ 0 := by
    intro h
    apply off
    rw [← pow_left_inj₀ (norm_nonneg _) (by norm_num : (0 : ℝ) ≤ 1 / 3) two_ne_zero]
    linarith
  have F : fold s (k • charge s x) (point s x) ≠ 0 := by
    rw [fold_smul,Disc.fold_eq line hx]
    exact mul_ne_zero (pow_ne_zero 2 hk.ne')
      (div_ne_zero (mul_ne_zero (by norm_num) m) (pow_ne_zero 2 (power_pos_of_pos line hx).ne'))
  have d := det_field (q := k • charge s x) hv level (on level x) ax
  have u : IsUnit (fderiv ℝ (field s (k • charge s x)) (point s x) : Space →ₗ[ℝ] Space) :=
    (LinearMap.isUnit_iff_isUnit_det _).mpr (isUnit_iff_ne_zero.mpr (by
      rw [← ContinuousLinearMap.det,d]
      exact mul_ne_zero W.ne' F))
  exact (Module.End.isUnit_iff _).mp u

end

end Max.Hypotheses.PolyMax.Offplane.Triangle

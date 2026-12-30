import Max.Hypotheses.PolyMax.Spatial.SphericalGeometry
import Max.Hypotheses.PolyMax.Spatial.Support

/-! # Signed cospherical sites at zero potential

Away from the site sphere, inversion preserves noncoplanarity and gives
the quarter-order bound. On the sphere, the inverted sites are coplanar
and an equilibrium automatically has zero potential.
-/

namespace Max.Hypotheses.PolyMax

open Electrostatics EuclideanGeometry Planar Spatial Finset NormedSpace
open scoped RealInnerProductSpace

set_option autoImplicit false

variable {n : ℕ} {p : Fin n → Space} {q : Fin n → ℝ} {x o : Space} {R : ℝ}

private theorem pair (radius : ∀ i, dist (p i) o = R) (x : Space) (i : Fin n) :
    2 * ⟪x - o, x - p i⟫ = dist x (p i) ^ 2 + dist x o ^ 2 - R ^ 2 := by
  have h : ‖(x - o) - (x - p i)‖ ^ 2 = R ^ 2 := by
    rw [sub_sub_sub_cancel_left, ← dist_eq_norm, radius]
  rw [norm_sub_sq_real] at h
  rw [dist_eq_norm, dist_eq_norm]
  linarith

/-- On the site sphere, the normal component of the field determines the potential. -/
theorem field_normal_on_sphere (away : ∀ i, x ≠ p i) (q : Fin n → ℝ)
    (radius : ∀ i, dist (p i) o = R) (on : dist x o = R) :
    2 * ⟪x - o, field p q x⟫ = Kelvin.potential p q x := by
  rw [field, inner_sum, mul_sum, Kelvin.potential]
  apply sum_congr rfl
  intro i _
  have h := pair radius x i
  rw [on, add_sub_cancel_right] at h
  rw [real_inner_smul_right, mul_left_comm, h, weight]
  have ne := dist_ne_zero.mpr (away i)
  field_simp

/-- Positive charges force an equilibrium strictly inside any containing sphere. -/
theorem equilibrium_inside_sphere [NeZero n] (pos : ∀ i, 0 < q i)
    (radius : ∀ i, dist (p i) o = R) (eq : Equilibrium p q x) : dist x o < R := by
  by_contra! bad
  have h : 0 < ⟪x - o, field p q x⟫ := by
    rw [field, inner_sum]
    apply sum_pos _ univ_nonempty
    intro i _
    have hd := dist_pos.mpr (eq.1 i)
    rw [real_inner_smul_right, weight]
    apply mul_pos (div_pos (pos i) (pow_pos hd _))
    have hr : 0 ≤ R := (radius i) ▸ dist_nonneg
    nlinarith [pair radius x i, pow_le_pow_left₀ hr bad 2]
  simp [eq.2] at h

private theorem full_support (away : ∀ i, x ≠ p i) (hq : ∀ i, q i ≠ 0) :
    supp (fun i => ((q i / dist x (p i) : ℝ) : ℂ)) = univ := by
  ext i
  simpa only [mem_univ, iff_true, mem_supp] using
    Complex.ofReal_ne_zero.mpr (div_ne_zero (hq i) (dist_ne_zero.mpr (away i)))

private theorem inverted_injective (hp : Function.Injective p) (x : Space) :
    Function.Injective (invSite x ∘ p) :=
  fun _ _ h => hp (sub_right_injective (inversion_injective 0 one_ne_zero h))

/-- Noncoplanar spherical sites viewed off their sphere at zero potential. -/
theorem exists_quarter_jet_off_sphere (hp : Function.Injective p) (hq : ∀ i, q i ≠ 0)
    (away : ∀ i, x ≠ p i) (np : ¬Coplanar ℝ (Set.range p))
    (radius : ∀ i, dist (p i) o = R) (off : dist x o ≠ R)
    (mass : Kelvin.potential p q x = 0) :
    ∃ k < min ((n + 1) / 3) (n / 4 + 1), iteratedFDeriv ℝ k (field p q) x ≠ 0 ∧
      iteratedFDeriv ℝ (k + 1) (Kelvin.potential p q) x ≠ 0 := by
  have ne : Nonempty (Fin n) := by
    by_contra hn
    haveI := not_nonempty_iff.mp hn
    exact np (by rw [Set.range_eq_empty]; exact coplanar_empty _ _)
  have hr : 0 ≤ R := (radius ne.some) ▸ dist_nonneg
  have hscale : ‖x - o‖ ^ 2 - R ^ 2 ≠ 0 :=
    sub_ne_zero.mpr ((sq_eq_sq₀ (norm_nonneg _) hr).not.mpr (by rwa [← dist_eq_norm]))
  have sph := transformed_sphere away radius hscale
  have h : ¬ ∀ k < min ((n + 1) / 3) (n / 4 + 1), iteratedFDeriv ℝ k (field p q) x = 0 := by
    intro hz
    have rel := (field_rule away hz).cancel_sphere mass sph
    have np' : ¬Coplanar ℝ ((invSite x ∘ p) ''
        (supp (fun i => ((q i / dist x (p i) : ℝ) : ℂ)) : Set (Fin n))) := by
      rw [full_support away hq, coe_univ, Set.image_univ]
      exact transformed_nonplane away radius hscale np
    have a := quarter_le (inverted_injective hp x) sph rel np'
    have b := rel.triple_le (inverted_injective hp x) sph np'
    rw [full_support away hq, card_univ, Fintype.card_fin] at a b
    omega
  push Not at h
  obtain ⟨k, hk, hne⟩ := h
  exact ⟨k, hk, hne, (potential_jet_succ_eq_zero_iff away q k).not.mpr hne⟩

/-- On the site sphere the half-order bound needs no condition on the potential. -/
theorem exists_half_jet_on_sphere (hp : Function.Injective p) (hq : ∀ i, q i ≠ 0)
    (away : ∀ i, x ≠ p i) (np : ¬Coplanar ℝ (Set.range p))
    (radius : ∀ i, dist (p i) o = R) (on : dist x o = R) :
    ∃ k < n / 2, iteratedFDeriv ℝ k (field p q) x ≠ 0 ∧
      iteratedFDeriv ℝ (k + 1) (Kelvin.potential p q) x ≠ 0 := by
  have big : 2 ≤ n := by
    by_contra! small
    haveI : Subsingleton (Fin n) := ⟨fun i j => Fin.ext (by omega)⟩
    apply np
    rcases Set.eq_empty_or_nonempty (Set.range p) with h | ⟨a, ha⟩
    · rw [h]
      exact coplanar_empty _ _
    exact (coplanar_triple ℝ a a a).subset fun _ h =>
      Set.mem_insert_iff.mpr (Or.inl ((Set.subsingleton_range p) h ha))
  have h : ¬ ∀ k < n / 2, iteratedFDeriv ℝ k (field p q) x = 0 := by
    intro hz
    have zero : field p q x = 0 := by
      rw [← iteratedFDeriv_zero_apply (𝕜 := ℝ) (f := field p q) (x := x) (fun _ => 0),
        hz 0 (by omega), ContinuousMultilinearMap.zero_apply]
    have mass : Kelvin.potential p q x = 0 := by
      rw [← field_normal_on_sphere away q radius on, zero, inner_zero_right, mul_zero]
    have ne : x - o ≠ 0 := by
      haveI : NeZero n := ⟨by omega⟩
      intro e
      have hr : R = 0 := by rw [← on, dist_eq_norm, e, norm_zero]
      exact away 0 ((sub_eq_zero.mp e).trans (dist_eq_zero.mp ((radius 0).trans hr)).symm)
    let b := (2 * ‖x - o‖ ^ 2)⁻¹ • (x - o)
    have hb : ⟪x - o, b⟫ = 1 / 2 := by
      unfold b
      rw [real_inner_smul_right, real_inner_self_eq_norm_sq]
      have nn := norm_ne_zero_iff.mpr ne
      field_simp
    have rel := (field_rule away hz).cancel_surface mass b _ (norm_normalize ne) 0 (by
      intro i
      have e := sphere_identity away radius i
      rw [← dist_eq_norm, on, sub_self, zero_mul, add_zero] at e
      rw [NormedSpace.normalize, real_inner_smul_left, inner_sub_right, hb, zero_mul,
        Function.comp_apply, show ⟪x - o, invSite x (p i)⟫ = 1/2 by linarith]
      ring)
    have nl : ¬Collinear ℝ ((invSite x ∘ p) ''
        (supp (fun i => ((q i / dist x (p i) : ℝ) : ℂ)) : Set (Fin n))) := by
      rw [full_support away hq, coe_univ, Set.image_univ]
      exact fun l => inverted_nonplane away (fun e => np (e.subset (Set.subset_insert _ _)))
        (l.coplanar_insert 0)
    have le := rel.double_le (inverted_injective hp x) nl
    rw [full_support away hq, card_univ, Fintype.card_fin] at le
    omega
  push Not at h
  obtain ⟨k, hk, hne⟩ := h
  exact ⟨k, hk, hne, (potential_jet_succ_eq_zero_iff away q k).not.mpr hne⟩

end Max.Hypotheses.PolyMax

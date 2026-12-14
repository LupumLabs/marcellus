import Mhd.Hall.HallFrozenStencil

/-!
# A directional certificate from an arbitrary Hall trial

Project onto the initial affine curl sector. The discarded normal has zero
current, so the projection preserves directional work and does not couple the
defect to the guide. On this sector solve with the full linearization, freezing
only the magnetic argument of the quadratic remainder. The implicit current
term does zero work, giving a global contraction on displacements.
-/

namespace Mhd.HallMidpoint

open HallAdjoint (Triple hallCross)
open HallGuideCovariance (nativeSize_add_le)
open HallTerminalObservation (nativeSize)
open NativeHallGuide

noncomputable section

variable {Site : Type*} (grid : Grid Site) (k : Site → ℝ)

section Projection

variable [Fintype Site]

private theorem normal_orthogonal {n u : Density Site}
    (hn : current grid n = 0) (hu : u ∈ LinearMap.range (curl grid)) :
    metricPair grid n u = 0 := by
  obtain ⟨a, rfl⟩ := hu
  rw [curl_adjoint, hn]
  simp [metricPair, HallAdjoint.Periodic.pair, HallAdjoint.dot]

private theorem current_zero_of_curl_current_zero {n : Density Site}
    (hn : curl grid (current grid n) = 0) : current grid n = 0 := by
  apply (nativeSize_eq_zero_iff grid _).mp
  apply sq_eq_zero_iff.mp
  rw [nativeSize_sq, ← curl_adjoint, hn]
  simp [metricPair, HallAdjoint.Periodic.pair, HallAdjoint.dot]

/-- Projection onto the initial affine sector leaves the current unchanged.
The normal equation is solved on the curl range, where it has trivial kernel. -/
theorem exists_curl_projection (x₀ c : Density Site) :
    ∃ p, p - x₀ ∈ LinearMap.range (curl grid) ∧ current grid (c - p) = 0 := by
  let V := LinearMap.range (curl grid)
  let A : Module.End ℝ V :=
    ((curl grid).comp (current grid)).restrict (fun u _ ↦ ⟨current grid u, rfl⟩)
  have hi : Function.Injective A := by
    apply LinearMap.ker_eq_bot.mp
    rw [LinearMap.ker_eq_bot']
    intro v hv
    have h : curl grid (current grid v) = 0 := congrArg Subtype.val hv
    apply Subtype.ext
    apply (nativeSize_eq_zero_iff grid _).mp
    apply sq_eq_zero_iff.mp
    rw [nativeSize_sq]
    exact normal_orthogonal grid (current_zero_of_curl_current_zero grid h) v.property
  obtain ⟨v, hv⟩ := (LinearMap.injective_iff_surjective.mp hi)
    ⟨curl grid (current grid (c - x₀)), _, rfl⟩
  have he : curl grid (current grid v) = curl grid (current grid (c - x₀)) :=
    congrArg Subtype.val hv
  refine ⟨v + x₀, by rw [add_sub_cancel_right]; exact v.property, ?_⟩
  apply current_zero_of_curl_current_zero grid
  rw [add_comm, ← sub_sub, map_sub, map_sub, he, sub_self]

theorem DirectionalCoercive.of_current_eq {h α : ℝ} {c p : Density Site}
    (hc : DirectionalCoercive grid k h c α) (hn : current grid (c - p) = 0) :
    DirectionalCoercive grid k h p α := by
  intro d hd
  have he := normal_orthogonal grid hn (rate_in_range grid k d)
  rw [metricPair_sub_left, sub_eq_zero] at he
  rw [← he]
  exact hc d hd

private theorem density_pythagoras {n v : Density Site} (hn : current grid n = 0)
    (hv : v ∈ LinearMap.range (curl grid)) :
    densityL2 (n + v) ^ 2 = densityL2 n ^ 2 + densityL2 v ^ 2 := by
  apply mul_left_cancel₀ (pow_ne_zero 2 (Real.sqrt_pos.mpr grid.volume_pos).ne')
  rw [mul_add, ← mul_pow, ← mul_pow, ← mul_pow, ← nativeSize_eq_densityL2,
    ← nativeSize_eq_densityL2, ← nativeSize_eq_densityL2, nativeSize_sq, nativeSize_sq,
    nativeSize_sq, metricPair_add_left, metricPair_add_right, metricPair_add_right,
    metricPair_comm grid v n, normal_orthogonal grid hn hv, add_zero, zero_add]

end Projection

section Solve

variable (guide : Triple) (h : ℝ) (c : Density Site)

private theorem electric_smul_right (a : ℝ) (u v : Density Site) :
    bilinearElectric grid k u (a • v) = a • bilinearElectric grid k u v := by
  unfold bilinearElectric
  rw [← map_smul (scatter grid)]
  congr 1
  funext q
  simp only [map_smul, Pi.smul_apply]
  refine Prod.ext ?_ (Prod.ext ?_ ?_) <;> simp [hallCross, smul_eq_mul] <;> ring

/-- The linearized residual at `c` with the magnetic argument `z` of the
quadratic correction frozen. It acts on displacements, not total fields. -/
private def correctionMap (z : Density Site) : Module.End ℝ (Density Site) where
  toFun e := frozenOperator grid k guide h (c + z) e - (h / 2) • bilinearRate grid k c e
  map_add' e d := by
    simp only [bilinearRate, bilinearElectric_add_right, map_add, neg_add, smul_add]
    abel
  map_smul' a e := by
    simp only [bilinearRate, electric_smul_right, map_smul, smul_neg,
      RingHom.id_apply, smul_sub]
    rw [smul_comm a]

private theorem correction_diag (x₀ e : Density Site) :
    correctionMap grid k guide h c e e + midpointResidual grid k guide h x₀ c =
      midpointResidual grid k guide h x₀ (c + e) := by
  rw [← frozenOperator_diag, ← frozenOperator_diag, map_add]
  have hd := frozenOperator_change grid k guide h (c + e) c c
  rw [add_sub_cancel_left] at hd
  change frozenOperator grid k guide h (c + e) e - _ + _ = _
  rw [← hd]
  abel

private theorem correction_mem {z e : Density Site}
    (he : correctionMap grid k guide h c z e ∈ LinearMap.range (curl grid)) :
    e ∈ LinearMap.range (curl grid) := by
  let V := LinearMap.range (curl grid)
  have h₁ := V.add_mem he (V.smul_mem (h / 2) (bilinearRate_in_range grid k c e))
  change frozenOperator grid k guide h (c + z) e - _ + _ ∈ V at h₁
  rw [sub_add_cancel] at h₁
  have h₂ := V.add_mem h₁ (V.smul_mem (h / 2)
    (bilinearRate_in_range grid k e (c + z + constant guide)))
  change e - _ + _ ∈ V at h₂
  rwa [sub_add_cancel] at h₂

variable [Fintype Site] {grid k h c} {α : ℝ}

private theorem correction_lower (hc : DirectionalCoercive grid k h c α)
    (z e : Density Site) (he : e ∈ LinearMap.range (curl grid)) :
    α * nativeSize grid e ≤ nativeSize grid (correctionMap grid k guide h c z e) := by
  have hzero : metricPair grid e (bilinearRate grid k e (c + z + constant guide)) = 0 := by
    linarith only [bilinearRate_skew grid k e e (c + z + constant guide)]
  have hw : metricPair grid e (correctionMap grid k guide h c z e) =
      nativeSize grid e ^ 2 + h / 2 * metricPair grid c (rate grid k e) := by
    change metricPair grid e (e - (h / 2) • bilinearRate grid k e (c + z + constant guide) -
      (h / 2) • bilinearRate grid k c e) = _
    rw [metricPair_sub_right, metricPair_sub_right, metricPair_smul_right,
      metricPair_smul_right, hzero, bilinearRate_skew grid k e c e, bilinearRate_self,
      nativeSize_sq]
    ring
  have hcs := (le_abs_self _).trans (abs_metricPair_le grid e (correctionMap grid k guide h c z e))
  rw [hw] at hcs
  rcases (nativeSize_nonneg grid e).eq_or_lt with hz | hpos
  · rw [← hz, mul_zero]
    exact nativeSize_nonneg grid _
  apply le_of_mul_le_mul_left _ hpos
  linarith only [hc e he, hcs]

private theorem correction_bijective (hα : 0 < α) (hc : DirectionalCoercive grid k h c α)
    (z : Density Site) : Function.Bijective (correctionMap grid k guide h c z) := by
  refine (fun hi ↦ ⟨hi, LinearMap.injective_iff_surjective.mp hi⟩) ?_
  rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
  intro e he
  have hv := correction_mem grid k guide h c (z := z) (e := e)
    (he.symm ▸ (LinearMap.range (curl grid)).zero_mem)
  have hl := correction_lower guide hc z e hv
  rw [he, nativeSize_zero] at hl
  exact (nativeSize_eq_zero_iff grid _).mp
    (le_antisymm (nonpos_of_mul_nonpos_right hl hα) (nativeSize_nonneg grid _))

private theorem native_contraction {E : Type*} [AddCommGroup E] [Module ℝ E]
    [FiniteDimensional ℝ E] (p : AddGroupNorm E)
    (hs : ∀ (t : ℝ) (v : E), p (t • v) = |t| * p v) {f : E → E} {q : ℝ}
    (hq : 0 ≤ q) (hlt : q < 1) (hlip : ∀ x y, p (f x - f y) ≤ q * p (x - y)) :
    ∃! u, f u = u := by
  letI : NormedAddCommGroup E := p.toNormedAddCommGroup
  letI : NormedSpace ℝ E := { norm_smul_le := fun t v ↦ (hs t v).le }
  letI := FiniteDimensional.complete ℝ E
  have hcontr : ContractingWith ⟨q, hq⟩ f := by
    refine ⟨hlt, ?_⟩
    rw [lipschitzWith_iff_dist_le_mul]
    intro x y
    rw [dist_eq_norm, dist_eq_norm]
    exact hlip x y
  obtain ⟨u, hu, _, _⟩ := hcontr.exists_fixedPoint 0 (edist_ne_top _ _)
  exact ⟨u, hu, fun _ hv ↦ hcontr.fixedPoint_unique' hv hu⟩

end Solve

variable [Fintype Site]

private theorem density_le_native {u v : Density Site} {a : ℝ}
    (h : nativeSize grid u ≤ a * nativeSize grid v) : densityL2 u ≤ a * densityL2 v := by
  rw [nativeSize_eq_densityL2, nativeSize_eq_densityL2, mul_left_comm a] at h
  exact le_of_mul_le_mul_left h (Real.sqrt_pos.mpr grid.volume_pos)

/-- On the correct affine sector, the residual test yields both existence and
global uniqueness. Only the residual size pays the inverse stencil constant.
No smallness assumption on the trial current or guide is needed. -/
theorem directional_ball_of_residual (guide : Triple) (h : ℝ) (x₀ c : Density Site)
    {K α ρ : ℝ} (hK : 0 ≤ K) (hk : ∀ p, |k p| ≤ K) (hα : 0 < α)
    (hc : c - x₀ ∈ LinearMap.range (curl grid)) (hcoerc : DirectionalCoercive grid k h c α)
    (hres : densityL2 (midpointResidual grid k guide h x₀ c) ≤ ρ)
    (hlt : |h / 2| * K * frozenCurlSq grid * ρ < α ^ 2) :
    ∃ m, midpointResidual grid k guide h x₀ m = 0 ∧ densityL2 (m - c) ≤ ρ / α ∧
      ∀ v, midpointResidual grid k guide h x₀ v = 0 → v = m := by
  let F := midpointResidual grid k guide h x₀ c
  let A := correctionMap grid k guide h c
  let V := LinearMap.range (curl grid)
  have hF : -F ∈ V := V.neg_mem (V.sub_mem hc (V.smul_mem _ (rate_in_range grid k _)))
  have hb : ∀ z, Function.Bijective (A z) := correction_bijective guide hα hcoerc
  choose f hf using fun z ↦ (hb z).2 (-F)
  have hv (z) : f z ∈ V := correction_mem grid k guide h c (z := z) (by rw [hf]; exact hF)
  have hr (z) : densityL2 (f z) ≤ ρ / α := by
    have he := correction_lower guide hcoerc z (f z) (hv z)
    rw [hf, ← neg_one_smul ℝ F, nativeSize_smul, abs_neg, abs_one, one_mul,
      nativeSize_eq_densityL2, nativeSize_eq_densityL2, mul_left_comm] at he
    rw [le_div_iff₀ hα, mul_comm]
    exact (le_of_mul_le_mul_left he (Real.sqrt_pos.mpr grid.volume_pos)).trans hres
  let q := |h / 2| * K * frozenCurlSq grid * ρ / α ^ 2
  have hρ : 0 ≤ ρ := (Real.sqrt_nonneg _).trans hres
  have hC := frozenCurlSq_nonneg grid
  have hq : 0 ≤ q := by unfold q; positivity
  have hq' : q < 1 := (div_lt_one (by positivity : 0 < α ^ 2)).mpr hlt
  have hlip (z w) : nativeSize grid (f z - f w) ≤ q * nativeSize grid (z - w) := by
    have he : A z (f z - f w) = (h / 2) • bilinearRate grid k (f w) (z - w) := by
      rw [map_sub, hf z, ← hf w]
      have hd := frozenOperator_change grid k guide h (c + z) (c + w) (f w)
      rw [add_sub_add_left_eq_sub] at hd
      change frozenOperator grid k guide h (c + w) (f w) - _ -
        (frozenOperator grid k guide h (c + z) (f w) - _) = _
      rw [← hd]
      abel
    apply le_of_mul_le_mul_left _ hα
    refine (correction_lower guide hcoerc z _ (V.sub_mem (hv z) (hv w))).trans ?_
    rw [he, nativeSize_smul]
    have hs := (frozen_bilinear_le grid k hK hk (f w) (z - w)).trans
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (hr w) (mul_nonneg hK hC))
        (nativeSize_nonneg grid _))
    refine (mul_le_mul_of_nonneg_left hs (abs_nonneg _)).trans_eq ?_
    unfold q
    field_simp
  let p : AddGroupNorm (Density Site) :=
    { toFun := nativeSize grid
      map_zero' := nativeSize_zero grid
      neg' := fun v ↦ by rw [← neg_one_smul ℝ v, nativeSize_smul, abs_neg, abs_one, one_mul]
      add_le' := nativeSize_add_le grid
      eq_zero_of_map_eq_zero' := fun v ↦ (nativeSize_eq_zero_iff grid v).mp }
  obtain ⟨u, hu, huniq⟩ := native_contraction p (nativeSize_smul grid) (f := f) hq hq' hlip
  have he := hf u
  rw [hu] at he
  refine ⟨c + u, ?_, ?_, ?_⟩
  · rw [← correction_diag, he, neg_add_cancel]
  · rw [add_sub_cancel_left, ← hu]
    exact hr u
  · intro v hm
    have hd := correction_diag grid k guide h c x₀ (v - c)
    rw [add_sub_cancel, hm] at hd
    have hfix : f (v - c) = v - c := (hb _).1 ((hf _).trans (eq_neg_of_add_eq_zero_left hd).symm)
    rw [← huniq _ hfix, add_sub_cancel]

include grid in
private theorem density_add (u v : Density Site) :
    densityL2 (u + v) ≤ densityL2 u + densityL2 v := by
  apply le_of_mul_le_mul_left _ (Real.sqrt_pos.mpr grid.volume_pos)
  rw [mul_add, ← nativeSize_eq_densityL2, ← nativeSize_eq_densityL2,
    ← nativeSize_eq_densityL2]
  exact nativeSize_add_le grid _ _

include grid in
private theorem density_smul (t : ℝ) (u : Density Site) :
    densityL2 (t • u) = |t| * densityL2 u := by
  apply mul_left_cancel₀ (Real.sqrt_pos.mpr grid.volume_pos).ne'
  rw [mul_left_comm _ |t|, ← nativeSize_eq_densityL2, ← nativeSize_eq_densityL2,
    nativeSize_smul]

private theorem projected_residual (h : ℝ) (x₀ c p : Density Site) {J U ρ : ℝ}
    (hJ : 0 ≤ J) (hc : GatheredCurrentBound grid k c J)
    (hp : p - x₀ ∈ LinearMap.range (curl grid)) (hn : current grid (c - p) = 0)
    (hU : 0 ≤ U) (hU2 : 1 + (|h / 2| * Real.sqrt (frozenCurlSq grid) * J) ^ 2 ≤ U ^ 2)
    (hres : densityL2 (midpointResidual grid k 0 h x₀ c) ≤ ρ) :
    densityL2 (c - p) ≤ ρ ∧ densityL2 (midpointResidual grid k 0 h x₀ p) ≤ U * ρ := by
  let n := c - p
  let w := p - x₀ - (h / 2) • rate grid k c
  let L := |h / 2| * Real.sqrt (frozenCurlSq grid) * J
  have hz : constant (0 : Triple) = (0 : Density Site) := rfl
  have hw : w ∈ LinearMap.range (curl grid) := (LinearMap.range (curl grid)).sub_mem hp
    ((LinearMap.range (curl grid)).smul_mem _ (rate_in_range grid k _))
  have hcres : midpointResidual grid k 0 h x₀ c = n + w := by
    rw [midpointResidual, hz, add_zero]
    unfold n w
    abel
  rw [hcres] at hres
  have hρ : 0 ≤ ρ := (Real.sqrt_nonneg _).trans hres
  have hsq : densityL2 (n + w) ^ 2 ≤ ρ ^ 2 := pow_le_pow_left₀ (Real.sqrt_nonneg _) hres 2
  rw [density_pythagoras grid hn hw] at hsq
  refine ⟨(sq_le_sq₀ (Real.sqrt_nonneg _) hρ).mp
    ((le_add_of_nonneg_right (sq_nonneg _)).trans hsq), ?_⟩
  have he : rate grid k c = bilinearRate grid k c n + rate grid k p := by
    have heq : current grid c = current grid p := sub_eq_zero.mp (by rw [← map_sub, hn])
    have hrate : rate grid k p = bilinearRate grid k c p := by
      rw [← bilinearRate_self, bilinearRate, bilinearRate, bilinearElectric, bilinearElectric, heq]
    rw [hrate, ← bilinearRate_self]
    unfold bilinearRate n
    rw [← neg_add, ← map_add, ← bilinearElectric_add_right, sub_add_cancel]
  have hpRes : midpointResidual grid k 0 h x₀ p =
      w + (h / 2) • bilinearRate grid k c n := by
    rw [midpointResidual, hz, add_zero]
    unfold w
    rw [he, smul_add]
    abel
  rw [hpRes]
  refine (density_add grid _ _).trans ?_
  rw [density_smul grid]
  have hL : |h / 2| * densityL2 (bilinearRate grid k c n) ≤ L * densityL2 n := by
    refine (mul_le_mul_of_nonneg_left (density_le_native grid
      (frozen_bilinear_of_current grid k hJ c n hc)) (abs_nonneg _)).trans_eq ?_
    unfold L
    ring
  refine (add_le_add_right hL _).trans ?_
  apply le_of_sq_le_sq _ (mul_nonneg hU hρ)
  rw [mul_pow U]
  refine le_trans ?_ (mul_le_mul hU2 hsq (add_nonneg (sq_nonneg _) (sq_nonneg _)) (sq_nonneg _))
  nlinarith only [sq_nonneg (densityL2 n - L * densityL2 w)]

/-- A total midpoint trial need not be in the initial affine sector. The
projection costs a factor `U` in the residual. Its normal error is orthogonal
to the remaining correction. -/
theorem directional_ball_midpoint (h : ℝ) (x₀ c : Density Site) {K J α U ρ : ℝ}
    (hK : 0 ≤ K) (hk : ∀ p, |k p| ≤ K) (hJ : 0 ≤ J) (hc : GatheredCurrentBound grid k c J)
    (hα : 0 < α) (hcoerc : DirectionalCoercive grid k h c α)
    (hU : 0 ≤ U) (hU2 : 1 + (|h / 2| * Real.sqrt (frozenCurlSq grid) * J) ^ 2 ≤ U ^ 2)
    (hres : densityL2 (midpointResidual grid k 0 h x₀ c) ≤ ρ)
    (hlt : |h / 2| * K * frozenCurlSq grid * (U * ρ) < α ^ 2) :
    ∃ m, midpointResidual grid k 0 h x₀ m = 0 ∧
      densityL2 (c - m) ^ 2 ≤ ρ ^ 2 + (U * ρ / α) ^ 2 ∧
      ∀ v, midpointResidual grid k 0 h x₀ v = 0 → v = m := by
  obtain ⟨p, hp, hn⟩ := exists_curl_projection grid x₀ c
  obtain ⟨hnr, hpr⟩ := projected_residual grid k h x₀ c p hJ hc hp hn hU hU2 hres
  obtain ⟨m, hm, he, hu⟩ := directional_ball_of_residual grid k 0 h x₀ p hK hk hα hp
    (DirectionalCoercive.of_current_eq grid k hcoerc hn) hpr hlt
  refine ⟨m, hm, ?_, hu⟩
  have hmr : m - x₀ ∈ LinearMap.range (curl grid) := by
    rw [sub_eq_zero.mp hm]
    exact (LinearMap.range (curl grid)).smul_mem _ (rate_in_range grid k _)
  have hv : p - m ∈ LinearMap.range (curl grid) := by
    simpa only [sub_sub_sub_cancel_right] using (LinearMap.range (curl grid)).sub_mem hp hmr
  rw [← sub_add_sub_cancel c p m, density_pythagoras grid hn hv, ← neg_sub m p,
    ← neg_one_smul ℝ, density_smul grid, abs_neg, abs_one, one_mul]
  exact add_le_add (pow_le_pow_left₀ (Real.sqrt_nonneg _) hnr 2)
    (pow_le_pow_left₀ (Real.sqrt_nonneg _) he 2)

/-- Global solvability and endpoint enclosure from the full Faraday defect.
All data are evaluated at the supplied trial. No gauge, projection or sector
membership test is required of the evaluator. -/
theorem directional_ball_endpoint (h : ℝ) (x₀ x : Density Site) {K J α U R : ℝ}
    (hK : 0 ≤ K) (hk : ∀ p, |k p| ≤ K) (hJ : 0 ≤ J)
    (hc : GatheredCurrentBound grid k (midpoint x₀ x) J)
    (hα : 0 < α) (hcoerc : DirectionalCoercive grid k h (midpoint x₀ x) α)
    (hU : 0 ≤ U) (hU2 : 1 + (|h / 2| * Real.sqrt (frozenCurlSq grid) * J) ^ 2 ≤ U ^ 2)
    (hres : densityL2 (faradayResidual grid k h x₀ x) ≤ R)
    (hlt : |h / 2| * K * frozenCurlSq grid * (U * (R / 2)) < α ^ 2) :
    ∃ y, faradayResidual grid k h x₀ y = 0 ∧
      densityL2 (x - y) ^ 2 ≤ R ^ 2 + (U * R / α) ^ 2 ∧
      ∀ v, faradayResidual grid k h x₀ v = 0 → v = y := by
  have hz : constant (0 : Triple) = (0 : Density Site) := rfl
  have hd (v) : faradayResidual grid k h x₀ v =
      (2 : ℝ) • midpointResidual grid k 0 h x₀ (midpoint x₀ v) := by
    simpa only [hz, add_zero] using faradayResidual_eq_two_smul grid k 0 h x₀ v
  have hr : densityL2 (midpointResidual grid k 0 h x₀ (midpoint x₀ x)) ≤ R / 2 := by
    rw [hd, density_smul grid, abs_of_pos (by norm_num : (0 : ℝ) < 2)] at hres
    linarith only [hres]
  obtain ⟨m, hm, he, hu⟩ := directional_ball_midpoint grid k h x₀ (midpoint x₀ x)
    hK hk hJ hc hα hcoerc hU hU2 hr hlt
  refine ⟨(2 : ℝ) • m - x₀, ?_, ?_, ?_⟩
  · have hmid : midpoint x₀ ((2 : ℝ) • m - x₀) = m := by unfold NativeHallGuide.midpoint; module
    rw [hd, hmid, hm, smul_zero]
  · have herr : x - ((2 : ℝ) • m - x₀) = (2 : ℝ) • (midpoint x₀ x - m) := by
      unfold NativeHallGuide.midpoint
      module
    rw [herr, density_smul grid, abs_of_pos (by norm_num : (0 : ℝ) < 2), mul_pow]
    refine (mul_le_mul_of_nonneg_left he (sq_nonneg 2)).trans_eq ?_
    ring
  · intro v hv
    rw [hd] at hv
    have hmid := hu (midpoint x₀ v) ((smul_eq_zero.mp hv).resolve_left (by norm_num))
    rw [← hmid]
    unfold NativeHallGuide.midpoint
    module

/-- info: 'Mhd.HallMidpoint.exists_curl_projection' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms exists_curl_projection

/-- info: 'Mhd.HallMidpoint.directional_ball_of_residual' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms directional_ball_of_residual

/-- info: 'Mhd.HallMidpoint.directional_ball_midpoint' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms directional_ball_midpoint

/-- info: 'Mhd.HallMidpoint.directional_ball_endpoint' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms directional_ball_endpoint

end

end Mhd.HallMidpoint

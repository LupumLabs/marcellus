import Mhd.Hall.HallFrozenSolve
import Mhd.Hall.HallGuideCurrentBound

/-!
# Explicit native stencil bound for frozen Hall iteration

Each nonidentity periodic wrap contributes four times its squared inverse
spacing to the squared current bound. The adjoint curl has the same norm.
The two factors together cost that squared bound in the nonlinear estimate.
-/

namespace Mhd.HallMidpoint

open HallAdjoint (Triple dot hallCross)
open HallAdjoint.Periodic (pair Field)
open HallGuideCovariance (nativeSize_add_le nativeSize_translate)
open HallGuideCurrentBound (densityDifference sum_directional_sq_eq_current_add_divergence)
open HallTerminalObservation (nativeSize)
open NativeHallGuide

noncomputable section

variable {Site : Type*}

/-- Singleton directions have zero difference, irrespective of their spacing. -/
def activeInverseSq (s : Equiv.Perm Site) (d : ℝ) : ℝ := by
  classical
  exact if s = 1 then 0 else d⁻¹ ^ 2

/-- Squared norm budget for either staggered curl. -/
def frozenCurlSq (grid : Grid Site) : ℝ :=
  4 * (activeInverseSq grid.wraps.x grid.spacing.1 +
    activeInverseSq grid.wraps.y grid.spacing.2.1 +
    activeInverseSq grid.wraps.z grid.spacing.2.2)

theorem frozenCurlSq_nonneg (grid : Grid Site) : 0 ≤ frozenCurlSq grid := by
  have hn (s : Equiv.Perm Site) (d : ℝ) : 0 ≤ activeInverseSq s d := by
    unfold activeInverseSq
    split <;> positivity
  unfold frozenCurlSq
  exact mul_nonneg (by norm_num) (add_nonneg (add_nonneg (hn ..) (hn ..)) (hn ..))

variable [Fintype Site]

/-- Euclidean norm of physical density samples, without the cell volume. -/
def densityL2 (u : Density Site) : ℝ := Real.sqrt (pair u u)

theorem nativeSize_eq_densityL2 (grid : Grid Site) (v : Density Site) :
    nativeSize grid v = Real.sqrt grid.volume * densityL2 v :=
  Real.sqrt_mul grid.volume_pos.le _

private theorem densityL2_nonneg (u : Density Site) : 0 ≤ densityL2 u :=
  Real.sqrt_nonneg _

private theorem densityL2_le_of_nativeSize (grid : Grid Site) {u v : Density Site}
    (h : nativeSize grid u ≤ nativeSize grid v) : densityL2 u ≤ densityL2 v := by
  rw [nativeSize_eq_densityL2, nativeSize_eq_densityL2] at h
  exact le_of_mul_le_mul_left h (Real.sqrt_pos.mpr grid.volume_pos)

private theorem difference_sq (grid : Grid Site) (s : Equiv.Perm Site)
    (d : ℝ) (v : Density Site) :
    nativeSize grid (densityDifference s d v) ^ 2 ≤
      4 * activeInverseSq s d * nativeSize grid v ^ 2 := by
  by_cases hs : s = 1
  · subst s
    have he : v ∘ (1 : Equiv.Perm Site) = v := rfl
    simp only [activeInverseSq, if_true, densityDifference, he, sub_self, smul_zero,
      nativeSize_zero, mul_zero, zero_mul, zero_pow (by decide : 2 ≠ 0), le_refl]
  have hsub : nativeSize grid (v ∘ s - v) ≤ 2 * nativeSize grid v := by
    rw [sub_eq_add_neg]
    refine (nativeSize_add_le grid _ _).trans_eq ?_
    rw [nativeSize_translate, ← neg_one_smul ℝ v, nativeSize_smul, abs_neg, abs_one,
      one_mul, two_mul]
  rw [densityDifference, nativeSize_smul, mul_pow, sq_abs, activeInverseSq, if_neg hs]
  refine (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (nativeSize_nonneg grid _) hsub 2)
    (sq_nonneg _)).trans_eq ?_
  ring

theorem frozen_current_le (grid : Grid Site) (v : Density Site) :
    nativeSize grid (current grid v) ≤ Real.sqrt (frozenCurlSq grid) * nativeSize grid v := by
  apply le_of_sq_le_sq _ (mul_nonneg (Real.sqrt_nonneg _) (nativeSize_nonneg grid _))
  rw [mul_pow, Real.sq_sqrt (frozenCurlSq_nonneg grid)]
  have hdiv : 0 ≤ grid.volume * scalarPair (divergence grid v) (divergence grid v) :=
    mul_nonneg grid.volume_pos.le (Finset.sum_nonneg fun _ _ ↦ mul_self_nonneg _)
  have he := sum_directional_sq_eq_current_add_divergence grid v
  unfold HallSpectralTail.currentSize at he
  unfold frozenCurlSq
  linarith only [hdiv, he, difference_sq grid grid.wraps.x grid.spacing.1 v,
    difference_sq grid grid.wraps.y grid.spacing.2.1 v,
    difference_sq grid grid.wraps.z grid.spacing.2.2 v]

private def componentSq (f : Site → ℝ) : ℝ := ∑ q, f q ^ 2

private theorem average_le (s : Equiv.Perm Site) (f : Site → ℝ) :
    componentSq (forwardAverage s f) ≤ componentSq f := by
  have hshift : (∑ q, f (s q) ^ 2) = componentSq f := Equiv.sum_comp s (fun q ↦ f q ^ 2)
  calc
    _ ≤ ∑ q, (f q ^ 2 + f (s q) ^ 2) / 2 := by
      refine Finset.sum_le_sum fun q _ ↦ ?_
      rw [forwardAverage_apply]
      nlinarith only [sq_nonneg (f q - f (s q))]
    _ = _ := by
      rw [← Finset.sum_div, Finset.sum_add_distrib, hshift]
      unfold componentSq
      ring

private theorem densityL2_components (v : Density Site) :
    densityL2 v = Real.sqrt (componentSq v.x + componentSq v.y + componentSq v.z) := by
  simp only [densityL2, pair, dot, componentSq, Field.x, Field.y, Field.z,
    Finset.sum_add_distrib, pow_two]

private theorem gather_le (grid : Grid Site) (v : Density Site) :
    densityL2 (gatherEdges grid v) ≤ densityL2 v := by
  rw [densityL2_components, densityL2_components]
  apply Real.sqrt_le_sqrt
  exact add_le_add (add_le_add
    ((average_le _ _).trans (average_le _ v.x))
    ((average_le _ _).trans (average_le _ v.y)))
    ((average_le _ _).trans (average_le _ v.z))

private theorem paired_le (grid : Grid Site) (v : Density Site) :
    densityL2 (gatherEdges grid (pairing grid v)) ≤ densityL2 v := by
  refine (gather_le grid _).trans ?_
  rw [densityL2_components, densityL2_components]
  apply Real.sqrt_le_sqrt
  exact add_le_add (add_le_add
    ((average_le _ _).trans ((average_le _ _).trans (average_le _ v.x)))
    ((average_le _ _).trans ((average_le _ _).trans (average_le _ v.y))))
    ((average_le _ _).trans ((average_le _ _).trans (average_le _ v.z)))

private theorem dot_nonneg (a : Triple) : 0 ≤ dot a a :=
  add_nonneg (add_nonneg (mul_self_nonneg _) (mul_self_nonneg _)) (mul_self_nonneg _)

theorem densityL2_sq (u : Density Site) : densityL2 u ^ 2 = pair u u :=
  Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ dot_nonneg _)

private theorem cross_le (k : Site → ℝ) {J : ℝ} (hJ : 0 ≤ J) (u v : Density Site)
    (hu : ∀ p, k p ^ 2 * dot (u p) (u p) ≤ J ^ 2) :
    densityL2 (fun p ↦ hallCross (k p) (u p) (v p)) ≤ J * densityL2 v := by
  apply le_of_sq_le_sq _ (mul_nonneg hJ (densityL2_nonneg _))
  rw [densityL2_sq, mul_pow, densityL2_sq]
  unfold pair
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun p _ ↦ ?_
  have hcross (a b : Triple) (l : ℝ) :
      dot (hallCross l a b) (hallCross l a b) ≤ l ^ 2 * dot a a * dot b b := by
    have he : dot (hallCross l a b) (hallCross l a b) =
        l ^ 2 * dot a a * dot b b - (l * dot a b) ^ 2 := by
      unfold dot hallCross
      ring
    rw [he]
    exact sub_le_self _ (sq_nonneg _)
  exact (hcross _ _ _).trans (mul_le_mul_of_nonneg_right (hu p) (dot_nonneg _))

private theorem adjoint_le (grid : Grid Site)
    (A B : Module.End ℝ (Density Site)) {L : ℝ} (hL : 0 ≤ L)
    (hadj : ∀ x y, metricPair grid x (A y) = metricPair grid (B x) y)
    (hB : ∀ x, nativeSize grid (B x) ≤ L * nativeSize grid x) (v : Density Site) :
    nativeSize grid (A v) ≤ L * nativeSize grid v := by
  rcases (nativeSize_nonneg grid (A v)).eq_or_lt with hz | hp
  · rw [← hz]
    exact mul_nonneg hL (nativeSize_nonneg grid _)
  apply le_of_mul_le_mul_left _ hp
  calc
    _ = metricPair grid (B (A v)) v := by rw [← hadj, ← nativeSize_sq, sq]
    _ ≤ nativeSize grid (B (A v)) * nativeSize grid v :=
      (le_abs_self _).trans (abs_metricPair_le grid _ _)
    _ ≤ L * nativeSize grid (A v) * nativeSize grid v :=
      mul_le_mul_of_nonneg_right (hB _) (nativeSize_nonneg grid _)
    _ = _ := by ring

private theorem current_density_le (grid : Grid Site) (u : Density Site) :
    densityL2 (gatherEdges grid (current grid u)) ≤
      Real.sqrt (frozenCurlSq grid) * densityL2 u := by
  refine (gather_le grid _).trans ?_
  apply le_of_mul_le_mul_left _ (Real.sqrt_pos.mpr grid.volume_pos)
  rw [← nativeSize_eq_densityL2, mul_left_comm, ← nativeSize_eq_densityL2]
  exact frozen_current_le grid _

private theorem curl_scatter_le (grid : Grid Site) (u : Density Site) :
    nativeSize grid (curl grid (scatter grid u)) ≤
      Real.sqrt (frozenCurlSq grid) * nativeSize grid u := by
  refine (adjoint_le grid (curl grid) (current grid) (Real.sqrt_nonneg _)
    (curl_adjoint grid) (frozen_current_le grid) _).trans ?_
  apply mul_le_mul_of_nonneg_left _ (Real.sqrt_nonneg _)
  have hg (v : Density Site) : nativeSize grid (gatherEdges grid v) ≤ 1 * nativeSize grid v := by
    rw [one_mul, nativeSize_eq_densityL2, nativeSize_eq_densityL2]
    exact mul_le_mul_of_nonneg_left (gather_le grid _) (Real.sqrt_nonneg _)
  simpa only [one_mul] using adjoint_le grid (scatter grid) (gatherEdges grid)
    zero_le_one (scatter_adjoint grid) hg u

/-- Maximum weighted current at the collocated cross product sites. -/
def GatheredCurrentBound (grid : Grid Site) (k : Site → ℝ) (u : Density Site) (J : ℝ) : Prop :=
  let a := gatherEdges grid (current grid u)
  ∀ p, k p ^ 2 * dot (a p) (a p) ≤ J ^ 2

/-- The measured current can replace one of the two inverse estimates. -/
theorem frozen_bilinear_of_current (grid : Grid Site) (k : Site → ℝ) {J : ℝ}
    (hJ : 0 ≤ J) (u v : Density Site) (hu : GatheredCurrentBound grid k u J) :
    nativeSize grid (bilinearRate grid k u v) ≤
      Real.sqrt (frozenCurlSq grid) * J * nativeSize grid v := by
  let a := gatherEdges grid (current grid u)
  let b := gatherEdges grid (pairing grid v)
  let w : Density Site := fun p ↦ hallCross (k p) (a p) (b p)
  change nativeSize grid (-(curl grid (scatter grid w))) ≤ _
  rw [← neg_one_smul ℝ, nativeSize_smul, abs_neg, abs_one, one_mul]
  refine (curl_scatter_le grid w).trans ?_
  rw [nativeSize_eq_densityL2, nativeSize_eq_densityL2]
  have hw : densityL2 w ≤ J * densityL2 v :=
    (cross_le k hJ a b hu).trans (mul_le_mul_of_nonneg_left (paired_le grid v) hJ)
  refine (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left hw (Real.sqrt_nonneg grid.volume))
    (Real.sqrt_nonneg (frozenCurlSq grid))).trans_eq ?_
  ring

/-- The magnetic argument carries the physical volume weight. The current
argument uses the unweighted Euclidean norm, as in the stencil budget. -/
theorem frozen_bilinear_le (grid : Grid Site) (k : Site → ℝ)
    {K : ℝ} (hK : 0 ≤ K) (hk : ∀ p, |k p| ≤ K) (u v : Density Site) :
    nativeSize grid (bilinearRate grid k u v) ≤
      K * frozenCurlSq grid * densityL2 u * nativeSize grid v := by
  let a := gatherEdges grid (current grid u)
  have ha : GatheredCurrentBound grid k u (K * densityL2 a) := by
    intro p
    have hu : dot (a p) (a p) ≤ ∑ i, dot (a i) (a i) :=
      Finset.single_le_sum (f := fun i ↦ dot (a i) (a i))
        (fun i _ ↦ dot_nonneg (a i)) (Finset.mem_univ p)
    have hkp : k p ^ 2 ≤ K ^ 2 := by
      rw [← sq_abs (k p)]
      exact pow_le_pow_left₀ (abs_nonneg _) (hk p) 2
    rw [mul_pow, densityL2_sq]
    exact mul_le_mul hkp hu (dot_nonneg _) (sq_nonneg _)
  refine (frozen_bilinear_of_current grid k (mul_nonneg hK (densityL2_nonneg a)) u v ha).trans ?_
  refine (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (current_density_le grid u) hK)
      (Real.sqrt_nonneg (frozenCurlSq grid))) (nativeSize_nonneg grid v)).trans_eq ?_
  conv_rhs => rw [← Real.sq_sqrt (frozenCurlSq_nonneg grid)]
  ring

/-- A certificate centered on a trial midpoint pays only for its largest
weighted gathered current and a correction proportional to the trial radius.
The radius and residual inputs are both in unweighted density coordinates. -/
theorem frozen_stencil_of_current (grid : Grid Site) (k : Site → ℝ) (guide : Triple)
    {K J r q : ℝ} (hK : 0 ≤ K) (hk : ∀ p, |k p| ≤ K) (h : ℝ) (x₀ c : Density Site)
    (hJ : 0 ≤ J) (hc : GatheredCurrentBound grid k c J) (hr : 0 ≤ r)
    (hq : |h / 2| * (Real.sqrt (frozenCurlSq grid) * J + K * frozenCurlSq grid * r) ≤ q)
    (hlt : q < 1) (hres : densityL2 (midpointResidual grid k guide h x₀ c) ≤ (1 - q) * r) :
    ∃ m, FrozenSolution grid k guide h x₀ c (Real.sqrt grid.volume * r) q m := by
  have hC := mul_nonneg hK (frozenCurlSq_nonneg grid)
  have hq₀ : 0 ≤ q := (mul_nonneg (abs_nonneg _)
    (add_nonneg (mul_nonneg (Real.sqrt_nonneg _) hJ) (mul_nonneg hC hr))).trans hq
  refine frozen_of_residual ?_ (mul_nonneg (Real.sqrt_nonneg _) hr) hq₀ hlt ?_
  · intro u hu d
    rw [nativeSize_eq_densityL2] at hu
    have hr' := le_of_mul_le_mul_left hu (Real.sqrt_pos.mpr grid.volume_pos)
    have hd : bilinearRate grid k u d =
        bilinearRate grid k c d + bilinearRate grid k (u - c) d := by
      unfold bilinearRate
      rw [← neg_add, ← map_add, ← bilinearElectric_add_left, add_sub_cancel]
    have he := (frozen_bilinear_le grid k hK hk (u - c) d).trans
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hr' hC) (nativeSize_nonneg grid _))
    rw [hd]
    refine le_trans ?_ (mul_le_mul_of_nonneg_right hq (nativeSize_nonneg grid d))
    rw [mul_assoc, add_mul]
    exact mul_le_mul_of_nonneg_left ((nativeSize_add_le grid _ _).trans
      (add_le_add (frozen_bilinear_of_current grid k hJ c d hc) he)) (abs_nonneg _)
  · rw [nativeSize_eq_densityL2, mul_left_comm (1 - q)]
    exact mul_le_mul_of_nonneg_left hres (Real.sqrt_nonneg _)

/-- info: 'Mhd.HallMidpoint.frozen_stencil_of_current' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms frozen_stencil_of_current

/-- Dimensionless contraction factor in density coordinates. -/
def frozenFactor (grid : Grid Site) (K h : ℝ) (x₀ : Density Site) : ℝ :=
  |h / 2| * K * frozenCurlSq grid * densityL2 x₀

theorem frozenFactor_nonneg (grid : Grid Site) {K : ℝ} (hK : 0 ≤ K)
    (h : ℝ) (x₀ : Density Site) : 0 ≤ frozenFactor grid K h x₀ :=
  mul_nonneg (mul_nonneg (mul_nonneg (abs_nonneg _) hK) (frozenCurlSq_nonneg grid))
    (densityL2_nonneg _)

theorem frozen_stencil_bound (grid : Grid Site) (k : Site → ℝ)
    {K : ℝ} (hK : 0 ≤ K) (hk : ∀ p, |k p| ≤ K) (h : ℝ) (x₀ : Density Site) :
    FrozenBound grid k h 0 (nativeSize grid x₀) (frozenFactor grid K h x₀) := by
  intro u hu d
  rw [sub_zero] at hu
  have hu' := densityL2_le_of_nativeSize grid hu
  have hc := mul_nonneg hK (frozenCurlSq_nonneg grid)
  calc
    _ ≤ |h / 2| * (K * frozenCurlSq grid * densityL2 x₀ * nativeSize grid d) :=
      mul_le_mul_of_nonneg_left ((frozen_bilinear_le grid k hK hk u d).trans
        (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hu' hc) (nativeSize_nonneg grid _)))
        (abs_nonneg _)
    _ = _ := by unfold frozenFactor; ring

/-- One scalar inequality certifies a unique step at every parameter through
the requested step. No guide strength enters that inequality. -/
theorem frozen_stencil_branch (grid : Grid Site) (k : Site → ℝ) (guide : Triple)
    {K : ℝ} (hK : 0 ≤ K) (hk : ∀ p, |k p| ≤ K) (h : ℝ) (x₀ : Density Site)
    (hlt : frozenFactor grid K h x₀ < 1) :
    ∃ b : ℝ → Density Site, b 0 = x₀ ∧
      ∀ t, |t| ≤ |h| →
        FrozenSolution grid k guide t x₀ 0 (nativeSize grid x₀) (frozenFactor grid K h x₀) (b t) ∧
        ∀ s, |s| ≤ |h| → nativeSize grid (b t - b s) ≤
          |(t - s) / 2| * nativeSize grid (rate grid k (b t + constant guide)) /
            (1 - frozenFactor grid K h x₀) :=
  frozen_anchored_branch guide (frozen_stencil_bound grid k hK hk h x₀) le_rfl
    (frozenFactor_nonneg grid hK h x₀) hlt

/-- The Euclidean norm of the full Faraday defect bounds the total endpoint
error, even if the trial endpoint lies outside the initial fluctuation ball. -/
theorem FrozenSolution.faraday_error {grid : Grid Site} {k : Site → ℝ} {guide : Triple}
    {h r q : ℝ} {x₀ c m : Density Site}
    (S : FrozenSolution grid k guide h x₀ c r q m) (x : Density Site) :
    densityL2 (x - ((2 : ℝ) • m - x₀ + constant guide)) ≤
      densityL2 (faradayResidual grid k h (x₀ + constant guide) x) / (1 - q) := by
  let v := x - constant guide
  have hx : v + constant guide = x := sub_add_cancel _ _
  have herr : x - ((2 : ℝ) • m - x₀ + constant guide) =
      (2 : ℝ) • (midpoint x₀ v - m) := by
    unfold v NativeHallGuide.midpoint
    module
  have hfar := faradayResidual_eq_two_smul grid k guide h x₀ v
  rw [hx] at hfar
  apply le_of_mul_le_mul_left _ (Real.sqrt_pos.mpr grid.volume_pos)
  rw [← nativeSize_eq_densityL2, ← mul_div_assoc, ← nativeSize_eq_densityL2,
    herr, hfar, nativeSize_smul, nativeSize_smul, mul_div_assoc]
  exact mul_le_mul_of_nonneg_left (S.error _) (abs_nonneg _)

/-- A runtime certificate in total density coordinates. A positive lower gap
`g` selects the trial radius `R / g`. The full Faraday residual is twice the
midpoint residual, hence the radius test needs only `g ≤ 2 * (1 - Q)`. -/
theorem frozen_current_enclosure (grid : Grid Site) (k : Site → ℝ)
    {K J R g Q E : ℝ} (hK : 0 ≤ K) (hk : ∀ p, |k p| ≤ K) (h : ℝ) (x₀ x : Density Site)
    (hJ : 0 ≤ J) (hc : GatheredCurrentBound grid k (midpoint x₀ x) J)
    (hR : densityL2 (faradayResidual grid k h x₀ x) ≤ R) (hg : 0 < g)
    (hQ : |h / 2| * (Real.sqrt (frozenCurlSq grid) * J + K * frozenCurlSq grid * (R / g)) ≤ Q)
    (hlt : Q < 1) (hgap : g ≤ 2 * (1 - Q)) (hE : R / (1 - Q) ≤ E) :
    ∃ y, faradayResidual grid k h x₀ y = 0 ∧ densityL2 (x - y) ≤ E ∧
      FrozenSolution grid k 0 h x₀ (midpoint x₀ x) (Real.sqrt grid.volume * (R / g)) Q
        (midpoint x₀ y) := by
  have hz : constant (0 : Triple) = (0 : Density Site) := rfl
  have hfar (v : Density Site) : faradayResidual grid k h x₀ v =
      (2 : ℝ) • midpointResidual grid k 0 h x₀ (midpoint x₀ v) := by
    simpa only [hz, add_zero] using faradayResidual_eq_two_smul grid k 0 h x₀ v
  have htwo : densityL2 (faradayResidual grid k h x₀ x) =
      2 * densityL2 (midpointResidual grid k 0 h x₀ (midpoint x₀ x)) := by
    apply mul_left_cancel₀ (Real.sqrt_pos.mpr grid.volume_pos).ne'
    rw [← nativeSize_eq_densityL2, hfar, nativeSize_smul, abs_of_pos (by norm_num : (0 : ℝ) < 2),
      nativeSize_eq_densityL2, mul_left_comm]
  have hr := div_nonneg ((densityL2_nonneg _).trans hR) hg.le
  have hmid : densityL2 (midpointResidual grid k 0 h x₀ (midpoint x₀ x)) ≤ (1 - Q) * (R / g) := by
    have hrad := mul_le_mul_of_nonneg_right hgap hr
    rw [mul_div_cancel₀ _ hg.ne'] at hrad
    linarith only [htwo, hR, hrad]
  obtain ⟨m, S⟩ := frozen_stencil_of_current grid k 0 hK hk h x₀ (midpoint x₀ x)
    hJ hc hr hQ hlt hmid
  have he : midpoint x₀ ((2 : ℝ) • m - x₀) = m := by
    unfold NativeHallGuide.midpoint
    module
  refine ⟨(2 : ℝ) • m - x₀, ?_, ?_, ?_⟩
  · rw [hfar, he, S.root, smul_zero]
  · have herr := S.faraday_error x
    rw [hz, add_zero, add_zero] at herr
    exact herr.trans ((div_le_div_of_nonneg_right hR (sub_pos.mpr hlt).le).trans hE)
  · rw [he]
    exact S

/-- info: 'Mhd.HallMidpoint.frozen_current_enclosure' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms frozen_current_enclosure

/-- The certified endpoint solves the full equation and the residual bound
applies to every candidate in total density coordinates. -/
theorem frozen_stencil_endpoint (grid : Grid Site) (k : Site → ℝ) (guide : Triple)
    {K : ℝ} (hK : 0 ≤ K) (hk : ∀ p, |k p| ≤ K) (h : ℝ) (x₀ : Density Site)
    (hlt : frozenFactor grid K h x₀ < 1) :
    ∃ y, faradayResidual grid k h (x₀ + constant guide) y = 0 ∧
      ∀ x, densityL2 (x - y) ≤
        densityL2 (faradayResidual grid k h (x₀ + constant guide) x) /
          (1 - frozenFactor grid K h x₀) := by
  obtain ⟨b, _, hb⟩ := frozen_stencil_branch grid k guide hK hk h x₀ hlt
  have S := (hb h le_rfl).1
  refine ⟨(2 : ℝ) • b h - x₀ + constant guide, ?_, S.faraday_error⟩
  have he : midpoint x₀ ((2 : ℝ) • b h - x₀) = b h := by
    unfold NativeHallGuide.midpoint
    module
  rw [faradayResidual_eq_two_smul, he, S.root, smul_zero]

/-- Outward enclosures for the contraction factor and the residual suffice.
The proposed error budget may include arbitrary extra rounding slack. -/
theorem frozen_stencil_enclosure (grid : Grid Site) (k : Site → ℝ) (guide : Triple)
    {K : ℝ} (hK : 0 ≤ K) (hk : ∀ p, |k p| ≤ K) (h : ℝ) (x₀ x : Density Site)
    {Q R E : ℝ} (hQ : frozenFactor grid K h x₀ ≤ Q) (hlt : Q < 1)
    (hR : densityL2 (faradayResidual grid k h (x₀ + constant guide) x) ≤ R)
    (hE : R / (1 - Q) ≤ E) :
    ∃ y, faradayResidual grid k h (x₀ + constant guide) y = 0 ∧ densityL2 (x - y) ≤ E := by
  obtain ⟨y, hy, he⟩ := frozen_stencil_endpoint grid k guide hK hk h x₀ (hQ.trans_lt hlt)
  refine ⟨y, hy, (he x).trans (le_trans ?_ hE)⟩
  exact div_le_div₀ ((densityL2_nonneg _).trans hR) hR
    (sub_pos.mpr hlt) (sub_le_sub_left hQ 1)

/-- info: 'Mhd.HallMidpoint.frozen_stencil_enclosure' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms frozen_stencil_enclosure

/-- info: 'Mhd.HallMidpoint.frozen_bilinear_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms frozen_bilinear_le

/-- info: 'Mhd.HallMidpoint.frozen_stencil_branch' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms frozen_stencil_branch

/-- info: 'Mhd.HallMidpoint.frozen_stencil_endpoint' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms frozen_stencil_endpoint

end

end Mhd.HallMidpoint

import Mhd.Hall.HallMidpointDirectional
import Mhd.Hall.HallGuideCovariance
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Topology.MetricSpace.Contracting

/-!
# Frozen magnetic factor iteration for the native Hall midpoint

The current remains implicit, including the full skew contribution from the guide.
A bound on the current in a ball about a trial midpoint will suffice for global
convergence from an arbitrary initial guess.
-/

namespace Mhd.HallMidpoint

open HallAdjoint (Triple)
open HallGuideCovariance (nativeSize_add_le)
open HallTerminalObservation (nativeSize)
open NativeHallGuide

noncomputable section

variable {Site : Type*} (grid : Grid Site) (k : Site → ℝ) (guide : Triple) (h : ℝ)

/-- Freeze only the second argument of the bilinear rate. -/
def frozenOperator (z : Density Site) : Module.End ℝ (Density Site) where
  toFun v := v - (h / 2) • bilinearRate grid k v (z + constant guide)
  map_add' u v := by
    simp only [bilinearRate, bilinearElectric_add_left, map_add, neg_add, smul_add]
    abel
  map_smul' a v := by
    simp only [bilinearRate, bilinearElectric_smul_left, map_smul, smul_neg,
      RingHom.id_apply, smul_sub]
    rw [smul_comm a]

theorem frozenOperator_diag (x₀ z : Density Site) :
    frozenOperator grid k guide h z z - x₀ = midpointResidual grid k guide h x₀ z := by
  change z - (h / 2) • bilinearRate grid k z (z + constant guide) - x₀ =
    z - x₀ - (h / 2) • bilinearRate grid k (z + constant guide) (z + constant guide)
  simp only [bilinearRate, bilinearElectric_add_left, bilinearElectric_constant_left, add_zero]
  abel

theorem frozenOperator_change (z w u : Density Site) :
    frozenOperator grid k guide h w u - frozenOperator grid k guide h z u =
      (h / 2) • bilinearRate grid k u (z - w) := by
  have he : bilinearElectric grid k u (z + constant guide) =
      bilinearElectric grid k u (z - w) + bilinearElectric grid k u (w + constant guide) := by
    rw [← bilinearElectric_add_right, ← add_assoc, sub_add_cancel]
  change (u - (h / 2) • bilinearRate grid k u (w + constant guide)) -
    (u - (h / 2) • bilinearRate grid k u (z + constant guide)) = _
  simp only [bilinearRate, he, map_add, neg_add, smul_add]
  abel

variable [Fintype Site]

theorem frozenOperator_expansive (z v : Density Site) :
    nativeSize grid v ≤ nativeSize grid (frozenOperator grid k guide h z v) := by
  have hzero : metricPair grid v (bilinearRate grid k v (z + constant guide)) = 0 := by
    linarith only [bilinearRate_skew grid k v v (z + constant guide)]
  have hw : metricPair grid v (frozenOperator grid k guide h z v) = nativeSize grid v ^ 2 := by
    change metricPair grid v (v - (h / 2) • bilinearRate grid k v (z + constant guide)) = _
    rw [metricPair_sub_right, metricPair_smul_right, hzero, mul_zero, sub_zero, nativeSize_sq]
  have hle := (le_abs_self _).trans
    (abs_metricPair_le grid v (frozenOperator grid k guide h z v))
  rw [hw] at hle
  nlinarith only [hle, nativeSize_nonneg grid v,
    nativeSize_nonneg grid (frozenOperator grid k guide h z v)]

theorem frozenOperator_bijective (z : Density Site) :
    Function.Bijective (frozenOperator grid k guide h z) := by
  refine (fun hi ↦ ⟨hi, LinearMap.injective_iff_surjective.mp hi⟩) ?_
  intro u v huv
  have hle := frozenOperator_expansive grid k guide h z (u - v)
  rw [map_sub, huv, sub_self, nativeSize_zero] at hle
  exact sub_eq_zero.mp ((nativeSize_eq_zero_iff grid _).mp
    (le_antisymm hle (nativeSize_nonneg grid _)))

/-- The exact solve exists for every real step, frozen field and signed coefficient. -/
def frozenStep (x₀ z : Density Site) : Density Site :=
  (frozenOperator_bijective grid k guide h z).2 x₀ |>.choose

theorem frozenStep_spec (x₀ z : Density Site) :
    frozenOperator grid k guide h z (frozenStep grid k guide h x₀ z) = x₀ :=
  ((frozenOperator_bijective grid k guide h z).2 x₀).choose_spec

theorem frozenStep_size (x₀ z : Density Site) :
    nativeSize grid (frozenStep grid k guide h x₀ z) ≤ nativeSize grid x₀ :=
  (frozenOperator_expansive grid k guide h z _).trans_eq
    (congrArg (nativeSize grid) (frozenStep_spec grid k guide h x₀ z))

/-- The current factor needs control only inside the certified ball. -/
def FrozenBound (c : Density Site) (r q : ℝ) : Prop :=
  ∀ u, nativeSize grid (u - c) ≤ r → ∀ d,
    |h / 2| * nativeSize grid (bilinearRate grid k u d) ≤ q * nativeSize grid d

variable {grid k guide h} {x₀ c m : Density Site} {r q : ℝ}

/-- Compare an arbitrary trial solve with a reference solve. Both algebraic
residuals enter with coefficient one. -/
theorem frozen_compare (hb : FrozenBound grid k h c r q)
    (z w y u : Density Site) (hu : nativeSize grid (u - c) ≤ r) :
    nativeSize grid (y - u) ≤
      nativeSize grid (frozenOperator grid k guide h z y - x₀) +
      nativeSize grid (x₀ - frozenOperator grid k guide h w u) +
      q * nativeSize grid (z - w) := by
  refine (frozenOperator_expansive grid k guide h z _).trans ?_
  have he : frozenOperator grid k guide h z (y - u) =
      (frozenOperator grid k guide h z y - x₀) + (x₀ - frozenOperator grid k guide h w u) +
      (h / 2) • bilinearRate grid k u (z - w) := by
    rw [map_sub, ← frozenOperator_change grid k guide h]
    abel
  rw [he]
  refine (nativeSize_add_le grid _ _).trans (add_le_add (nativeSize_add_le grid _ _) ?_)
  rw [nativeSize_smul]
  exact hb u hu _

private theorem frozen_lipschitz (hb : FrozenBound grid k h c r q)
    (z w : Density Site) (hu : nativeSize grid (frozenStep grid k guide h x₀ w - c) ≤ r) :
    nativeSize grid (frozenStep grid k guide h x₀ z - frozenStep grid k guide h x₀ w) ≤
      q * nativeSize grid (z - w) := by
  simpa only [frozenStep_spec, sub_self, nativeSize_zero, zero_add] using
    frozen_compare (guide := guide) (x₀ := x₀) hb z w (frozenStep grid k guide h x₀ z) _ hu

private theorem ball_fixed {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] {f : E → E} {a : E}
    (hr : 0 ≤ r) (hq : 0 ≤ q) (hlt : q < 1)
    (hmaps : ∀ x, ‖x - a‖ ≤ r → ‖f x - a‖ ≤ r)
    (hlip : ∀ x y, ‖f y - a‖ ≤ r → ‖f x - f y‖ ≤ q * ‖x - y‖) :
    ∃ u, ‖u - a‖ ≤ r ∧ f u = u := by
  letI := FiniteDimensional.complete ℝ E
  let B := Metric.closedBall a r
  haveI : CompleteSpace B := Metric.isClosed_closedBall.completeSpace_coe
  have he (x : E) : x ∈ B ↔ ‖x - a‖ ≤ r := by rw [Metric.mem_closedBall, dist_eq_norm]
  let g : B → B := fun x ↦ ⟨f x, (he _).2 (hmaps _ ((he _).1 x.2))⟩
  have hcontr : ContractingWith ⟨q, hq⟩ g := by
    refine ⟨hlt, ?_⟩
    rw [lipschitzWith_iff_dist_le_mul]
    intro x y
    rw [Subtype.dist_eq, Subtype.dist_eq, dist_eq_norm, dist_eq_norm]
    exact hlip x y ((he _).1 (g y).2)
  obtain ⟨u, hu, _, _⟩ := hcontr.exists_fixedPoint ⟨a, Metric.mem_closedBall_self hr⟩
    (edist_ne_top _ _)
  exact ⟨u, (he _).1 u.2, congrArg Subtype.val hu⟩

private theorem norm_ball_fixed {E : Type*} [AddCommGroup E] [Module ℝ E]
    [FiniteDimensional ℝ E] (p : AddGroupNorm E)
    (hs : ∀ (t : ℝ) (v : E), p (t • v) = |t| * p v) {f : E → E} {a : E}
    (hr : 0 ≤ r) (hq : 0 ≤ q) (hlt : q < 1)
    (hmaps : ∀ x, p (x - a) ≤ r → p (f x - a) ≤ r)
    (hlip : ∀ x y, p (f y - a) ≤ r → p (f x - f y) ≤ q * p (x - y)) :
    ∃ u, p (u - a) ≤ r ∧ f u = u := by
  letI : NormedAddCommGroup E := p.toNormedAddCommGroup
  letI : NormedSpace ℝ E := { norm_smul_le := fun t v ↦ (hs t v).le }
  exact ball_fixed (a := a) (f := f) hr hq hlt hmaps hlip

/-- A self-map and local current bound produce an actual native nonlinear root. -/
theorem frozen_exists (hb : FrozenBound grid k h c r q)
    (hr : 0 ≤ r) (hq : 0 ≤ q) (hlt : q < 1)
    (hmaps : ∀ z, nativeSize grid (z - c) ≤ r →
      nativeSize grid (frozenStep grid k guide h x₀ z - c) ≤ r) :
    ∃ u, nativeSize grid (u - c) ≤ r ∧ midpointResidual grid k guide h x₀ u = 0 := by
  let p : AddGroupNorm (Density Site) :=
    { toFun := nativeSize grid
      map_zero' := nativeSize_zero grid
      neg' := fun v ↦ by rw [← neg_one_smul ℝ v, nativeSize_smul, abs_neg, abs_one, one_mul]
      add_le' := nativeSize_add_le grid
      eq_zero_of_map_eq_zero' := fun v ↦ (nativeSize_eq_zero_iff grid v).mp }
  obtain ⟨u, hu, hf⟩ := norm_ball_fixed p (nativeSize_smul grid)
    (a := c) (f := frozenStep grid k guide h x₀)
    hr hq hlt hmaps (frozen_lipschitz hb)
  refine ⟨u, hu, ?_⟩
  have hs := frozenStep_spec grid k guide h x₀ u
  rw [hf] at hs
  rw [← frozenOperator_diag, hs, sub_self]

/-- Conclusions for one nonlinear step. Uniqueness and both error estimates
are global. Only the reference solution has to lie in the certified ball. -/
structure FrozenSolution (grid : Grid Site) (k : Site → ℝ) (guide : Triple)
    (h : ℝ) (x₀ c : Density Site) (r q : ℝ) (m : Density Site) : Prop where
  root : midpointResidual grid k guide h x₀ m = 0
  radius : nativeSize grid (m - c) ≤ r
  unique : ∀ v, midpointResidual grid k guide h x₀ v = 0 → v = m
  error : ∀ v, nativeSize grid (v - m) ≤
    nativeSize grid (midpointResidual grid k guide h x₀ v) / (1 - q)
  inexact : ∀ z y, nativeSize grid (y - m) ≤
    nativeSize grid (frozenOperator grid k guide h z y - x₀) + q * nativeSize grid (z - m)
  geometric : ∀ z (n : ℕ), nativeSize grid ((frozenStep grid k guide h x₀)^[n] z - m) ≤
    q ^ n * nativeSize grid (z - m)

theorem frozen_solution (hb : FrozenBound grid k h c r q)
    (hq : 0 ≤ q) (hlt : q < 1) (hr : nativeSize grid (m - c) ≤ r)
    (hm : midpointResidual grid k guide h x₀ m = 0) :
    FrozenSolution grid k guide h x₀ c r q m := by
  have hs : frozenOperator grid k guide h m m = x₀ :=
    sub_eq_zero.mp ((frozenOperator_diag grid k guide h x₀ m).trans hm)
  have hi (z y : Density Site) : nativeSize grid (y - m) ≤
      nativeSize grid (frozenOperator grid k guide h z y - x₀) + q * nativeSize grid (z - m) := by
    simpa only [hs, sub_self, nativeSize_zero, add_zero] using
      frozen_compare (guide := guide) (x₀ := x₀) hb z m y m hr
  have he (v : Density Site) : nativeSize grid (v - m) ≤
      nativeSize grid (midpointResidual grid k guide h x₀ v) / (1 - q) := by
    have hv := hi v v
    rw [frozenOperator_diag] at hv
    rw [le_div_iff₀ (sub_pos.mpr hlt)]
    linarith only [hv]
  refine ⟨hm, hr, ?_, he, hi, ?_⟩
  · intro v hv
    have hle := he v
    rw [hv, nativeSize_zero, zero_div] at hle
    exact sub_eq_zero.mp ((nativeSize_eq_zero_iff grid _).mp
      (le_antisymm hle (nativeSize_nonneg grid _)))
  · intro z n
    induction n with
    | zero => simp
    | succ n ih =>
      rw [Function.iterate_succ_apply', pow_succ', mul_assoc]
      refine (hi ((frozenStep grid k guide h x₀)^[n] z) _).trans ?_
      rw [frozenStep_spec, sub_self, nativeSize_zero, zero_add]
      exact mul_le_mul_of_nonneg_left ih hq

/-- Certification about a trial midpoint. No strict slack in the radius is needed. -/
theorem frozen_of_residual (hb : FrozenBound grid k h c r q)
    (hr : 0 ≤ r) (hq : 0 ≤ q) (hlt : q < 1)
    (hres : nativeSize grid (midpointResidual grid k guide h x₀ c) ≤ (1 - q) * r) :
    ∃ u, FrozenSolution grid k guide h x₀ c r q u := by
  have hmaps (z : Density Site) (hz : nativeSize grid (z - c) ≤ r) :
      nativeSize grid (frozenStep grid k guide h x₀ z - c) ≤ r := by
    have hc : nativeSize grid (c - c) ≤ r := by rwa [sub_self, nativeSize_zero]
    refine (frozen_compare (guide := guide) (x₀ := x₀) hb z c
      (frozenStep grid k guide h x₀ z) c hc).trans ?_
    rw [frozenStep_spec, sub_self, nativeSize_zero, zero_add, ← neg_sub,
      frozenOperator_diag, ← neg_one_smul ℝ, nativeSize_smul, abs_neg, abs_one, one_mul]
    linarith only [hres, mul_le_mul_of_nonneg_left hz hq]
  obtain ⟨u, hu, hm⟩ := frozen_exists hb hr hq hlt hmaps
  exact ⟨u, frozen_solution hb hq hlt hu hm⟩

/-- For any guide, the initial fluctuation ball is already invariant.
There is no residual smallness test and no restriction on the starting guess. -/
theorem frozen_of_initial_ball (guide : Triple)
    (hb : FrozenBound grid k h 0 r q) (hx : nativeSize grid x₀ ≤ r)
    (hq : 0 ≤ q) (hlt : q < 1) :
    ∃ u, FrozenSolution grid k guide h x₀ 0 r q u := by
  have hmaps (z : Density Site) (_ : nativeSize grid (z - 0) ≤ r) :
      nativeSize grid (frozenStep grid k guide h x₀ z - 0) ≤ r := by
    rw [sub_zero]
    exact (frozenStep_size grid k guide h x₀ z).trans hx
  obtain ⟨u, hu, hm⟩ := frozen_exists hb ((nativeSize_nonneg grid x₀).trans hx) hq hlt hmaps
  exact ⟨u, frozen_solution hb hq hlt hu hm⟩

open Filter Topology

theorem FrozenSolution.converges (S : FrozenSolution grid k guide h x₀ c r q m)
    (hq : 0 ≤ q) (hlt : q < 1) (z : Density Site) :
    Tendsto (fun n : ℕ ↦ nativeSize grid ((frozenStep grid k guide h x₀)^[n] z - m))
      atTop (𝓝 0) := by
  refine squeeze_zero (fun _ ↦ nativeSize_nonneg grid _) (S.geometric z) ?_
  simpa only [zero_mul] using
    (tendsto_pow_atTop_nhds_zero_of_lt_one hq hlt).mul_const (nativeSize grid (z - m))

/-- The endpoint bound certifies the whole branch through zero, in both time
directions. The secant estimate uses the rate at the reference point only. -/
theorem frozen_anchored_branch (guide : Triple)
    (hb : FrozenBound grid k h 0 r q) (hx : nativeSize grid x₀ ≤ r)
    (hq : 0 ≤ q) (hlt : q < 1) :
    ∃ b : ℝ → Density Site, b 0 = x₀ ∧
      ∀ t, |t| ≤ |h| → FrozenSolution grid k guide t x₀ 0 r q (b t) ∧
        ∀ s, |s| ≤ |h| → nativeSize grid (b t - b s) ≤
          |(t - s) / 2| * nativeSize grid (rate grid k (b t + constant guide)) / (1 - q) := by
  have hex (t : ℝ) : ∃ u, |t| ≤ |h| → FrozenSolution grid k guide t x₀ 0 r q u := by
    by_cases ht : |t| ≤ |h|
    · have hbt : FrozenBound grid k t 0 r q := by
        intro u hu d
        refine le_trans ?_ (hb u hu d)
        apply mul_le_mul_of_nonneg_right _ (nativeSize_nonneg grid _)
        rw [abs_div, abs_div]
        exact div_le_div_of_nonneg_right ht (abs_nonneg _)
      obtain ⟨u, hu⟩ := frozen_of_initial_ball guide hbt hx hq hlt
      exact ⟨u, fun _ ↦ hu⟩
    · exact ⟨x₀, fun hle ↦ (ht hle).elim⟩
  choose b hsol using hex
  refine ⟨b, ?_, fun t ht ↦ ⟨hsol t ht, ?_⟩⟩
  · simpa only [midpointResidual, zero_div, zero_smul, sub_zero, sub_eq_zero] using
      (hsol 0 (by rw [abs_zero]; exact abs_nonneg _)).root
  · intro s hs
    have he : midpointResidual grid k guide s x₀ (b t) =
        ((t - s) / 2) • rate grid k (b t + constant guide) := by
      rw [midpointResidual, sub_eq_zero.mp (hsol t ht).root, ← sub_smul, sub_div]
    refine ((hsol s hs).error (b t)).trans_eq ?_
    rw [he, nativeSize_smul]

/-- info: 'Mhd.HallMidpoint.frozenOperator_bijective' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms frozenOperator_bijective

/-- info: 'Mhd.HallMidpoint.frozen_of_residual' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms frozen_of_residual

/-- info: 'Mhd.HallMidpoint.FrozenSolution.converges' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FrozenSolution.converges

/-- info: 'Mhd.HallMidpoint.frozen_anchored_branch' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms frozen_anchored_branch

end

end Mhd.HallMidpoint

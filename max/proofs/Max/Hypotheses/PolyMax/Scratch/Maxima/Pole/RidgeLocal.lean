import Max.Hypotheses.PolyMax.Scratch.Maxima.Pole.RidgeBranch
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff
import Mathlib.Analysis.Convex.Topology
import Mathlib.Topology.Connected.Clopen

/-! # Local existence and uniqueness of the ridge graph

Use position and the normal multiplier on a circle as unknowns. The equations are
the in-plane field with this multiplier, the plane constraint, and squared radius.
Replace the normal field component by the plane constraint before applying the
inverse function theorem. This works even when the sum of Coulomb weights is zero
or the charged Hessian is singular in the plane.
-/

namespace Max.Hypotheses.PolyMax.Scratch.Maxima.Pole.RidgeLocal

open Electrostatics Challenge Filter Topology Function Ridge RidgeBranch NormedSpace
open scoped RealInnerProductSpace

set_option autoImplicit false
noncomputable section

variable {n : ℕ} {p : Fin n → Space} {q : Fin n → ℝ} {k : Fin n}
  {v x : Space} {b r : ℝ} {Y : Space × ℝ}

private def force (p : Fin n → Space) (q : Fin n → ℝ) (k : Fin n) (Y : Space × ℝ) :=
  field p (update q k 0) Y.1 + Y.2 • (Y.1 - p k)

private def chart (p : Fin n → Space) (q : Fin n → ℝ) (k : Fin n) (v : Space)
    (b : ℝ) (Y : Space × ℝ) : Space × ℝ :=
  (force p q k Y + (⟪v, Y.1⟫ - b - ⟪v, force p q k Y⟫) • v, ‖Y.1 - p k‖ ^ 2)

private def lift (p : Fin n → Space) (q : Fin n → ℝ) (k : Fin n) (x : Space) : Space × ℝ :=
  (x, charge p q k x / dist x (p k) ^ 3)

private theorem lift_smooth (away : ∀ j, x ≠ p j) (q : Fin n → ℝ) (k : Fin n) :
    ContDiffAt ℝ 1 (lift p q k) x := by
  have hr : ContDiffAt ℝ 1 (fun y => dist y (p k)) x :=
    contDiffAt_id.dist ℝ contDiffAt_const (away k)
  have hq : ContDiffAt ℝ 1 (charge p q k) x :=
    hr.neg.mul ((analyticAt_field away (update q k 0)).contDiffAt.inner ℝ
      (contDiffAt_id.sub contDiffAt_const))
  exact contDiffAt_id.prodMk (hq.div (hr.pow 3) (pow_ne_zero 3 (dist_ne_zero.mpr (away k))))

private theorem chart_smooth (away : ∀ j, Y.1 ≠ p j) (q : Fin n → ℝ) (k : Fin n)
    (v : Space) (b : ℝ) : ContDiffAt ℝ 1 (chart p q k v b) Y := by
  have hf : ContDiffAt ℝ 1 (force p q k) Y :=
    (((analyticAt_field away (update q k 0)).contDiffAt).comp Y contDiffAt_fst).add
      (contDiffAt_snd.smul (contDiffAt_fst.sub contDiffAt_const))
  exact (hf.add ((((contDiffAt_const.inner ℝ contDiffAt_fst).sub contDiffAt_const).sub
    (contDiffAt_const.inner ℝ hf)).smul contDiffAt_const)).prodMk
      ((contDiffAt_fst.sub contDiffAt_const).norm_sq (𝕜 := ℝ))

private theorem chart_deriv (away : ∀ j, Y.1 ≠ p j) (q : Fin n → ℝ) (k : Fin n)
    (v : Space) (b : ℝ) (w : Space × ℝ) :
    fderiv ℝ (chart p q k v b) Y w =
      let d := fderiv ℝ (field p (update q k 0)) Y.1 w.1 +
        (Y.2 • w.1 + w.2 • (Y.1 - p k))
      (d + (⟪v, w.1⟫ - ⟪v, d⟫) • v, 2 * ⟪Y.1 - p k, w.1⟫) := by
  have h1 := hasFDerivAt_fst (𝕜 := ℝ) (p := Y)
  have h2 := hasFDerivAt_snd (𝕜 := ℝ) (p := Y)
  have hr := h1.sub_const (p k)
  have hf := ((hasStrictFDerivAt_field (q := update q k 0) away).hasFDerivAt.comp Y h1).add
    (h2.fun_smul hr)
  have hv (z : Space) := (innerSL ℝ v).hasFDerivAt (x := z)
  have hg := (((hv _).comp Y h1).sub_const b).sub ((hv _).comp Y hf)
  have d := (hf.add (hg.smul_const v)).prodMk hr.norm_sq
  have hd : fderiv ℝ (chart p q k v b) Y = _ := d.fderiv
  rw [hd, fderiv_field away]
  simp only [ContinuousLinearMap.prod_apply, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.smulRight_apply, innerSL_apply_apply, add_apply, sub_apply,
    smul_apply, two_smul, two_mul]
  rfl

private theorem chart_injective (hv : ‖v‖ = 1) (level : ∀ j, ⟪v, p j⟫ = b)
    (h : Point p q k v b x) :
    Function.Injective (fderiv ℝ (chart p q k v b) (lift p q k x)) := by
  let A := fderiv ℝ (chart p q k v b) (lift p q k x)
  change Function.Injective A.toLinearMap
  apply LinearMap.ker_eq_bot.mp
  apply LinearMap.ker_eq_bot'.mpr
  intro w hw
  change fderiv ℝ (chart p q k v b) (lift p q k x) w = 0 at hw
  rw [chart_deriv (Y := lift p q k x) h.1] at hw
  let L := fderiv ℝ (field p (update q k 0)) x
  let c := charge p q k x / dist x (p k) ^ 3
  let d := L w.1 + (c • w.1 + w.2 • (x - p k))
  have h1 : d + (⟪v, w.1⟫ - ⟪v, d⟫) • v = 0 := congrArg Prod.fst hw
  have h2 : 2 * ⟪x - p k, w.1⟫ = 0 := congrArg Prod.snd hw
  have hwv : ⟪v, w.1⟫ = 0 := by
    have hz := congrArg (fun u => ⟪v, u⟫) h1
    simp only [inner_add_right, real_inner_smul_right, real_inner_self_eq_norm_sq,
      hv, inner_zero_right] at hz
    linarith
  have hwr := (mul_eq_zero.mp h2).resolve_left two_ne_zero
  have hd (u : Space) (hu : ⟪v, u⟫ = 0) : ⟪d, u⟫ = 0 := by
    have hz := congrArg (fun z => ⟪z, u⟫) h1
    simpa only [inner_add_left, real_inner_smul_left, hu, mul_zero, add_zero,
      inner_zero_left] using hz
  have hzero : w.1 = 0 := by
    by_contra ne
    have hen := h.2.2.2 w.1 hwv hwr ne
    rw [hessian_apply h.1] at hen
    have hn := hd w.1 hwv
    simp only [d, inner_add_left, real_inner_smul_left, hwr, real_inner_self_eq_norm_sq] at hn
    change -⟪L w.1, w.1⟫ < c * ‖w.1‖ ^ 2 at hen
    linarith
  have hrad : ⟪v, x - p k⟫ = 0 := by
    rw [inner_sub_right, h.2.1, level, sub_self]
  have hn := hd (x - p k) hrad
  simp only [d, hzero, map_zero, smul_zero, zero_add, real_inner_smul_left,
    real_inner_self_eq_norm_sq] at hn
  have ht := (mul_eq_zero.mp hn).resolve_right
    (pow_ne_zero 2 (norm_ne_zero_iff.mpr (sub_ne_zero.mpr (h.1 k))))
  exact Prod.ext hzero ht

private theorem chart_lift (level : ∀ j, ⟪v, p j⟫ = b) (h : Point p q k v b x) :
    chart p q k v b (lift p q k x) = (0, dist x (p k) ^ 2) := by
  have hF : force p q k (lift p q k x) = 0 := by
    have he := (mem_iff.mp ((point_iff level).mp h).1).2
    rw [field_change p q k _ 0, sub_zero] at he
    exact he
  rw [chart, hF, inner_zero_right, sub_zero]
  simp only [lift, h.2.1, sub_self, zero_smul, add_zero, dist_eq_norm]

private theorem chart_zero (hv : ‖v‖ = 1) (level : ∀ j, ⟪v, p j⟫ = b)
    (away : ∀ j, Y.1 ≠ p j) (hr : 0 < r) (h : chart p q k v b Y = (0, r ^ 2)) :
    dist Y.1 (p k) = r ∧ ⟪v, Y.1⟫ = b ∧ Angular p q k v Y.1 := by
  have h1 : force p q k Y + (⟪v, Y.1⟫ - b - ⟪v, force p q k Y⟫) • v = 0 :=
    congrArg Prod.fst h
  have h2 : ‖Y.1 - p k‖ ^ 2 = r ^ 2 := congrArg Prod.snd h
  have plane : ⟪v, Y.1⟫ = b := by
    have hz := congrArg (fun u => ⟪v, u⟫) h1
    simp only [inner_add_right, real_inner_smul_right, real_inner_self_eq_norm_sq,
      hv, inner_zero_right] at hz
    linarith
  have hrad : ⟪v, force p q k Y⟫ = 0 := by
    simp only [force, field, inner_sum, inner_add_right, real_inner_smul_right, inner_sub_right,
      plane, level, sub_self, mul_zero, Finset.sum_const_zero, add_zero]
  rw [plane, hrad, sub_self, sub_zero, zero_smul, add_zero] at h1
  refine ⟨?_, plane, ?_⟩
  · rw [← dist_eq_norm] at h2
    exact (sq_eq_sq₀ (dist_pos.mpr (away k)).le hr.le).mp h2
  · intro z _ hz
    have hz' := congrArg (fun u => ⟪u, z⟫) h1
    simpa only [force, inner_add_left, real_inner_smul_left, hz, mul_zero, add_zero,
      inner_zero_left] using hz'

private def form (p : Fin n → Space) (q : Fin n → ℝ) (k : Fin n) (y z : Space) :=
  ⟪fderiv ℝ (field p (update q k 0)) y z, z⟫ + (lift p q k y).2 * ‖z‖ ^ 2

private theorem form_iff (away : ∀ j, x ≠ p j) (q : Fin n → ℝ) (k : Fin n) (z : Space) :
    0 < form p q k x z ↔
      iteratedFDeriv ℝ 2 (potential (update q k 0) p) x ![z, z] <
        charge p q k x / dist x (p k) ^ 3 * ‖z‖ ^ 2 := by
  rw [form, hessian_apply away, neg_lt_iff_pos_add, add_comm]
  rfl

private theorem form_cont (away : ∀ j, x ≠ p j) (q : Fin n → ℝ) (k : Fin n) (z : Space) :
    ContinuousAt (fun y : Space × Space => form p q k y.1 y.2) (x, z) := by
  have hf : ContDiffAt ℝ 1 (field p (update q k 0)) x :=
    (analyticAt_field away _).contDiffAt
  have hL := hf.continuousAt_fderiv one_ne_zero
  have hw := (lift_smooth away q k).continuousAt.snd
  exact (((hL.comp_of_eq continuousAt_fst rfl).clm_apply continuousAt_snd).inner
    continuousAt_snd).add ((hw.comp_of_eq continuousAt_fst rfl).mul
      (continuousAt_snd.norm.pow 2))

/-- Near a ridge point, every other in-plane angular stationary point is still a
nondegenerate circle maximum. This is uniform over all unit tangent directions. -/
theorem point_near (h : Point p q k v b x) :
    ∀ᶠ y in 𝓝 x, ⟪v, y⟫ = b → Angular p q k v y → Point p q k v b y := by
  have ha : ∀ᶠ y in 𝓝 x, ∀ j, y ≠ p j :=
    eventually_all.mpr fun j => eventually_ne_nhds (h.1 j)
  let K := Metric.sphere (0 : Space) 1 ∩ {u | ⟪v, u⟫ = 0}
  have compact : IsCompact K :=
    (isCompact_sphere _ _).inter_right (isClosed_eq (by fun_prop) continuous_const)
  have uniform : ∀ᶠ y in 𝓝 x, ∀ u ∈ K, ⟪y - p k, u⟫ = 0 → 0 < form p q k y u := by
    apply compact.eventually_forall_of_forall_eventually
    intro u hu
    by_cases ht : ⟪x - p k, u⟫ = 0
    · have ne : u ≠ 0 := by
        have hn : ‖u‖ = 1 := by simpa only [Metric.mem_sphere, dist_zero_right] using hu.1
        exact norm_ne_zero_iff.mp (hn.trans_ne one_ne_zero)
      have hp := (form_iff h.1 q k u).mpr (h.2.2.2 u hu.2 ht ne)
      filter_upwards [(form_cont h.1 q k u).eventually (lt_mem_nhds hp)] with y hy _
      exact hy
    · have hc : Continuous (fun y : Space × Space => ⟪y.1 - p k, y.2⟫) := by fun_prop
      filter_upwards [(hc.tendsto (x, u)).eventually (eventually_ne_nhds ht)] with y hy eq
      exact (hy eq).elim
  filter_upwards [ha, uniform] with y hy hu plane ang
  refine ⟨hy, plane, ang, ?_⟩
  intro z hv hz ne
  apply (form_iff hy q k z).mp
  have mem : normalize z ∈ K := by
    refine ⟨?_, ?_⟩
    · rw [Metric.mem_sphere, dist_zero_right, norm_normalize ne]
    · change ⟪v, normalize z⟫ = 0
      rw [NormedSpace.normalize, real_inner_smul_right, hv, mul_zero]
  have ht : ⟪y - p k, normalize z⟫ = 0 := by
    rw [NormedSpace.normalize, real_inner_smul_right, hz, mul_zero]
  have pos := hu _ mem ht
  have homog : form p q k y z = ‖z‖ ^ 2 * form p q k y (normalize z) := by
    conv_lhs => rw [← norm_smul_normalize z]
    simp only [form, map_smul, real_inner_smul_left, real_inner_smul_right, norm_smul,
      Real.norm_eq_abs, abs_norm]
    ring
  rw [homog]
  exact mul_pos (sq_pos_of_pos (norm_pos_iff.mpr ne)) pos

/-- Every regular circle maximum lies on an open radius graph. In a neighborhood of
the point this graph contains all ridge points, so the local continuation is unique. -/
theorem exists_branch (hv : ‖v‖ = 1) (level : ∀ j, ⟪v, p j⟫ = b)
    (h : Point p q k v b x) :
    ∃ (X : ℝ → Space) (D : Set ℝ), Branch p q k v b X D ∧ dist x (p k) ∈ D ∧
      X (dist x (p k)) = x ∧ ∀ᶠ y in 𝓝 x, Point p q k v b y → X (dist y (p k)) = y := by
  let F := chart p q k v b
  let y := lift p q k x
  let L := fderiv ℝ F y
  have inj : Function.Injective L.toLinearMap := chart_injective hv level h
  let e := ContinuousLinearEquiv.ofBijective L (LinearMap.ker_eq_bot.mpr inj)
    (LinearMap.range_eq_top.mpr (LinearMap.injective_iff_surjective.mp inj))
  have hd : ContDiffAt ℝ 1 F y := chart_smooth (Y := y) h.1 q k v b
  have he : HasFDerivAt F (e : _ →L[ℝ] _) y := (hd.differentiableAt one_ne_zero).hasFDerivAt
  let H := hd.localInverse he one_ne_zero
  have hl : ∀ᶠ z in 𝓝 y, H (F z) = z :=
    (hd.hasStrictFDerivAt' he one_ne_zero).eventually_left_inverse
  have hr : ∀ᶠ w in 𝓝 (F y), F (H w) = w :=
    (hd.hasStrictFDerivAt' he one_ne_zero).eventually_right_inverse
  let R := dist x (p k)
  let g (r : ℝ) : Space × ℝ := (0, r ^ 2)
  let X (r : ℝ) := (H (g r)).1
  have h0 : g R = F y := (chart_lift level h).symm
  have origin : X R = x := by
    change (H (g R)).1 = x
    rw [h0, hl.self_of_nhds]
    rfl
  have hg : ContDiffAt ℝ 1 g R := contDiffAt_const.prodMk (contDiffAt_id.pow 2)
  have hH : ContDiffAt ℝ 1 H (g R) := by
    rw [h0]
    exact hd.to_localInverse he one_ne_zero
  have hX : ContDiffAt ℝ 1 X R := (hH.comp R hg).fst
  have hc : Tendsto X (𝓝 R) (𝓝 x) := origin ▸ hX.continuousAt
  have ht : Tendsto g (𝓝 R) (𝓝 (F y)) := h0 ▸ hg.continuousAt
  have ha : ∀ᶠ z in 𝓝 x, ∀ j, z ≠ p j :=
    eventually_all.mpr fun j => eventually_ne_nhds (h.1 j)
  have hR : 0 < R := dist_pos.mpr (h.1 k)
  have near : ∀ᶠ r in 𝓝 R, ContDiffAt ℝ 1 X r ∧ dist (X r) (p k) = r ∧
      Point p q k v b (X r) := by
    filter_upwards [hX.eventually (by simp), hc.eventually ha, hc.eventually (point_near h),
      ht.eventually hr, lt_mem_nhds hR] with r smooth away good chartEq pos
    have eq := chart_zero (Y := H (g r)) hv level away pos chartEq
    exact ⟨smooth, eq.1, good eq.2.1 eq.2.2⟩
  obtain ⟨a, c, inside, sub⟩ := mem_nhds_iff_exists_Ioo_subset.mp near
  refine ⟨X, Set.Ioo a c, ⟨level, isOpen_Ioo, convex_Ioo .., fun _ hz => (sub hz).1,
    fun _ hz => (sub hz).2.1, fun _ hz => (sub hz).2.2⟩, inside, origin, ?_⟩
  filter_upwards [(lift_smooth h.1 q k).continuousAt.eventually hl] with z hz ridge
  have eq : F (lift p q k z) = g (dist z (p k)) := chart_lift level ridge
  rw [eq] at hz
  exact congrArg Prod.fst hz

/-- The ridge characterization now has no branch-existence assumption. -/
theorem maximum_iff_branch (hv : ‖v‖ = 1) (level : ∀ j, ⟪v, p j⟫ = b) (a : ℝ) :
    Maximum p (update q k a) v b x ↔
      ∃ (X : ℝ → Space) (D : Set ℝ) (r : ℝ), Branch p q k v b X D ∧ r ∈ D ∧
        X r = x ∧ strength p q k X r = a ∧ deriv (strength p q k X) r < 0 := by
  constructor
  · intro hm
    obtain ⟨X, D, h, hr, hx, _⟩ := exists_branch hv level (point_of_maximum level hm)
    exact ⟨X, D, _, h, hr, hx, (maximum_iff h hr).mp (by rwa [hx])⟩
  · rintro ⟨X, D, r, h, hr, rfl, ha, hd⟩
    exact (maximum_iff h hr).mpr ⟨ha, hd⟩

variable {X Z : ℝ → Space} {D E : Set ℝ}

/-- Two radius graphs through the same ridge point agree throughout their common
interval of definition. -/
theorem agree (hv : ‖v‖ = 1) (hX : Branch p q k v b X D) (hZ : Branch p q k v b Z E)
    (hr : r ∈ D ∩ E) (eq : X r = Z r) : Set.EqOn X Z (D ∩ E) := by
  let P (s t : ℝ) := (X s = Z s ↔ X t = Z t)
  have near (s) (hs : s ∈ D ∩ E) : ∀ᶠ t in 𝓝[D ∩ E] s, P s t := by
    have cx := (hX.smooth s hs.1).continuousAt
    have cz := (hZ.smooth s hs.2).continuousAt
    by_cases h : X s = Z s
    · obtain ⟨W, _, _, _, _, hw⟩ := exists_branch hv hX.level (hX.point s hs.1)
      have hz : Tendsto Z (𝓝 s) (𝓝 (X s)) := h.symm ▸ cz
      refine eventually_nhdsWithin_iff.mpr ?_
      filter_upwards [cx.eventually hw, hz.eventually hw] with t hx hz ht
      have ex := hx (hX.point t ht.1)
      have ez := hz (hZ.point t ht.2)
      rw [hX.rad t ht.1] at ex
      rw [hZ.rad t ht.2] at ez
      exact iff_of_true h (ex.symm.trans ez)
    · refine eventually_nhdsWithin_of_eventually_nhds ?_
      filter_upwards [(cx.sub cz).eventually_ne (sub_ne_zero.mpr h)] with t ht
      exact iff_of_false h (sub_ne_zero.mp ht)
  intro t ht
  have all := (hX.convex.inter hZ.convex).isPreconnected.induction₂ P near
    (fun _ _ _ _ _ _ a b => a.trans b) (fun _ _ _ _ a => a.symm) hr ht
  exact all.mp eq

/-- Branches whose images meet can be glued into one branch with exactly the union image. -/
theorem glue (hv : ‖v‖ = 1) (hX : Branch p q k v b X D) (hZ : Branch p q k v b Z E)
    (inter : (X '' D ∩ Z '' E).Nonempty) :
    ∃ W : ℝ → Space, Branch p q k v b W (D ∪ E) ∧ W '' (D ∪ E) = X '' D ∪ Z '' E := by
  classical
  obtain ⟨_, ⟨r, hr, rfl⟩, ⟨s, hs, eq⟩⟩ := inter
  have he : s = r := by rw [← hZ.rad s hs, eq, hX.rad r hr]
  subst s
  have same := agree hv hX hZ ⟨hr, hs⟩ eq.symm
  let W := D.piecewise X Z
  have eX : Set.EqOn W X D := fun _ h => Set.piecewise_eq_of_mem _ _ _ h
  have eZ : Set.EqOn W Z E := by
    intro t ht
    by_cases h : t ∈ D
    · exact (eX h).trans (same ⟨h, ht⟩)
    · exact Set.piecewise_eq_of_notMem _ _ _ h
  refine ⟨W, ⟨hX.level, hX.isOpen.union hZ.isOpen, ?_, ?_, ?_, ?_⟩, ?_⟩
  · exact (hX.convex.isPreconnected.union' ⟨r, hr, hs⟩ hZ.convex.isPreconnected).convex
  · rintro t (ht | ht)
    · exact (hX.smooth t ht).congr_of_eventuallyEq
        (Filter.Eventually.mono (hX.isOpen.mem_nhds ht) fun _ h => eX h)
    · exact (hZ.smooth t ht).congr_of_eventuallyEq
        (Filter.Eventually.mono (hZ.isOpen.mem_nhds ht) fun _ h => eZ h)
  · rintro t (ht | ht)
    · rw [eX ht, hX.rad t ht]
    · rw [eZ ht, hZ.rad t ht]
  · rintro t (ht | ht)
    · rw [eX ht]
      exact hX.point t ht
    · rw [eZ ht]
      exact hZ.point t ht
  · rw [Set.image_union, eX.image_eq, eZ.image_eq]

end
end Max.Hypotheses.PolyMax.Scratch.Maxima.Pole.RidgeLocal

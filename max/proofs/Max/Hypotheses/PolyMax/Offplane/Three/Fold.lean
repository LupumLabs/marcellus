import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
import Mathlib.LinearAlgebra.FiniteDimensional.Basic

/-! # Level sets near a fold

Two local facts about real functions A, μ, B on the plane ℝ × ℝ near a point y, with κ a
vector of the plane and dF y the derivative `fderiv ℝ F y`. The picture: a region μ > 0 with
frontier μ = 0, a map (A, B) of the plane that is injective near each point of the region and
folds along the frontier, κ the kernel direction of its derivative at y, and A = 0 the
preimage of a line.

A fold point that the line crosses (`Fold.injOn`). Let A and μ be C¹ at y, B continuous at
each point near y, A y = μ y = 0, dA y κ = 0, dA y ≠ 0 and dμ y κ ≠ 0. Let (A, B) be
injective on a neighbourhood of each point z near y with μ z > 0. Then B is injective on the
points z of some neighbourhood of y with A z = 0 and μ z ≥ 0. The derivative of (A, μ) at y
is invertible, so (A, μ) is a homeomorphism near y. The points in question form the arc
m ↦ (A, μ)⁻¹ (0, m), 0 ≤ m < ε. Along it B is continuous, and injective near each m > 0, as
(A, B) is there and A = 0 on the arc. So B is injective on the arc.

That last step is a fact of one variable (`Fold.injOn_of_local`): a real function continuous
on an order connected set of ℝ and injective on a neighbourhood of each interior point of the
set is injective on the set. A common value at a < b gives an extremum over [a, b] at an
interior point, but near that point the function is strictly monotone.

A cusp where the line is not tangent (`Fold.isolated`). Let A and μ be C² at y,
A y = μ y = 0, dA y κ = 0, dA y ≠ 0, κ ≠ 0 and dμ y = c dA y for a real c. Let N = μ - c A
have a negative second derivative at 0 along the line t ↦ y + t κ (`iteratedDeriv 2`). Then
some neighbourhood of y meets the set of z with μ z ≥ 0 and A z = 0 at most in y. For a
functional ℓ with ℓ κ = 1 the map (A, ℓ) is a C² diffeomorphism near y, and A = 0 near y is
the C² curve γ s = (A, ℓ)⁻¹ (0, ℓ y + s), with γ' 0 = κ. As dN y = 0, the second derivative of
N ∘ γ at 0 is the second derivative of N at y on (κ, κ), the same as along the line. So
N ∘ γ < 0 near 0 away from 0, by a strict second derivative test, and μ = N where A = 0.
-/

namespace Max.Hypotheses.PolyMax.Offplane.Fold

open Set Filter Topology

set_option autoImplicit false

/-- A function continuous on an order connected set of the line and injective near each
interior point of the set is injective on the set. -/
theorem injOn_of_local {h : ℝ → ℝ} {I : Set ℝ} (hI : I.OrdConnected) (hc : ContinuousOn h I)
    (loc : ∀ m ∈ interior I, ∃ U ∈ 𝓝 m, InjOn h U) : InjOn h I := by
  have key : ∀ a ∈ I, ∀ b ∈ I, a < b → h a ≠ h b := by
    intro a ha b hb hab e
    have sub := hI.out ha hb
    obtain ⟨c, hc', ext⟩ := exists_Ioo_extr_on_Icc hab (hc.mono sub) e
    have ci : c ∈ interior I := mem_interior_iff_mem_nhds.2
      (mem_of_superset (Ioo_mem_nhds hc'.1 hc'.2) (Ioo_subset_Icc_self.trans sub))
    obtain ⟨U, hU, inj⟩ := loc c ci
    obtain ⟨l, u, ⟨lc, cu⟩, hlu⟩ :=
      mem_nhds_iff_exists_Ioo_subset.1 (inter_mem hU (Icc_mem_nhds hc'.1 hc'.2))
    set p := (l + c) / 2 with hp
    set q := (c + u) / 2 with hq
    have pq : Icc p q ⊆ U ∩ Icc a b :=
      fun x hx => hlu ⟨by linarith [hx.1], by linarith [hx.2]⟩
    have pm : p ∈ Icc p q := left_mem_Icc.2 (by linarith)
    have qm : q ∈ Icc p q := right_mem_Icc.2 (by linarith)
    have cm : c ∈ Icc p q := ⟨by linarith, by linarith⟩
    have pab := (pq pm).2
    have qab := (pq qm).2
    rcases (hc.mono (pq.trans (inter_subset_right.trans sub))).strictMonoOn_of_injOn_Icc'
      (by linarith) (inj.mono (pq.trans inter_subset_left)) with m | m
    · have l1 := m pm cm (by linarith)
      have l2 := m cm qm (by linarith)
      rcases ext with mn | mx
      · linarith [isMinOn_iff.1 mn p pab]
      · linarith [isMaxOn_iff.1 mx q qab]
    · have l1 := m pm cm (by linarith)
      have l2 := m cm qm (by linarith)
      rcases ext with mn | mx
      · linarith [isMinOn_iff.1 mn q qab]
      · linarith [isMaxOn_iff.1 mx p pab]
  intro a ha b hb e
  by_contra ne
  rcases lt_or_gt_of_ne ne with lt | lt
  · exact key a ha b hb lt e
  · exact key b hb a ha lt e.symm

/-- A functional on the plane in coordinates. -/
private lemma apply_eq (f : ℝ × ℝ →L[ℝ] ℝ) (v : ℝ × ℝ) :
    f v = v.1 * f (1, 0) + v.2 * f (0, 1) := by
  conv_lhs => rw [show v = v.1 • ((1 : ℝ), (0 : ℝ)) + v.2 • ((0 : ℝ), (1 : ℝ)) by ext <;> simp]
  rw [map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul]

/-- Two functionals on the plane, the first nonzero and zero at κ, the second nonzero at κ,
form an invertible linear map. -/
private lemma pair {φ ψ : ℝ × ℝ →L[ℝ] ℝ} {κ : ℝ × ℝ} (φ0 : φ ≠ 0) (φκ : φ κ = 0)
    (ψκ : ψ κ ≠ 0) : ∃ L : (ℝ × ℝ) ≃L[ℝ] ℝ × ℝ, (L : ℝ × ℝ →L[ℝ] ℝ × ℝ) = φ.prod ψ := by
  have inj : Function.Injective (φ.prod ψ) := by
    refine (injective_iff_map_eq_zero _).2 fun v hv => ?_
    have h1 : φ v = 0 := by simpa using congrArg Prod.fst hv
    have h2 : ψ v = 0 := by simpa using congrArg Prod.snd hv
    rw [apply_eq φ κ] at φκ
    rw [apply_eq ψ κ] at ψκ
    rw [apply_eq φ v] at h1
    rw [apply_eq ψ v] at h2
    have pq : φ (1, 0) ≠ 0 ∨ φ (0, 1) ≠ 0 := by
      by_contra! h
      exact φ0 (ContinuousLinearMap.ext fun w => by rw [apply_eq, h.1, h.2]; simp)
    have D : κ.1 * v.2 - κ.2 * v.1 = 0 := by
      rcases pq with p | q
      · exact mul_left_cancel₀ p (by linear_combination v.2 * φκ - κ.2 * h1)
      · exact mul_left_cancel₀ q (by linear_combination κ.1 * h1 - v.1 * φκ)
    have v1 : v.1 = 0 := mul_left_cancel₀ ψκ (by linear_combination κ.1 * h2 - ψ (0, 1) * D)
    have v2 : v.2 = 0 := mul_left_cancel₀ ψκ (by linear_combination κ.2 * h2 + ψ (1, 0) * D)
    exact Prod.ext v1 v2
  have surj : Function.Surjective (φ.prod ψ) :=
    LinearMap.injective_iff_surjective (f := (φ.prod ψ : ℝ × ℝ →ₗ[ℝ] ℝ × ℝ)).1 inj
  exact ⟨.ofBijective (φ.prod ψ) (LinearMap.ker_eq_bot.2 inj) (LinearMap.range_eq_top.2 surj),
    ContinuousLinearEquiv.coe_ofBijective _ _ _⟩

/-- Let A, μ be C¹ at y, B continuous near y, A y = μ y = 0, dA y κ = 0, dA y ≠ 0,
dμ y κ ≠ 0, and (A, B) injective near each point z near y with μ z > 0. Then B is injective
on the points z of a neighbourhood of y with μ z ≥ 0 and A z = 0. -/
theorem injOn {A μ B : ℝ × ℝ → ℝ} {y κ : ℝ × ℝ} (hA : ContDiffAt ℝ 1 A y)
    (hμ : ContDiffAt ℝ 1 μ y) (hB : ∀ᶠ z in 𝓝 y, ContinuousAt B z) (Ay : A y = 0)
    (μy : μ y = 0) (Aκ : fderiv ℝ A y κ = 0) (A0 : fderiv ℝ A y ≠ 0)
    (μκ : fderiv ℝ μ y κ ≠ 0)
    (loc : ∀ᶠ z in 𝓝 y, 0 < μ z → ∃ U ∈ 𝓝 z, InjOn (fun w => (A w, B w)) U) :
    ∃ W ∈ 𝓝 y, InjOn B (W ∩ {z | 0 ≤ μ z ∧ A z = 0}) := by
  obtain ⟨L, hL⟩ := pair A0 Aκ μκ
  have sΨ : HasStrictFDerivAt (fun z => (A z, μ z)) (L : ℝ × ℝ →L[ℝ] ℝ × ℝ) y := by
    rw [hL]; exact (hA.hasStrictFDerivAt one_ne_zero).prodMk (hμ.hasStrictFDerivAt one_ne_zero)
  set e := sΨ.toOpenPartialHomeomorph _
  have ecoe (z : ℝ × ℝ) : e z = (A z, μ z) := rfl
  have ys : y ∈ e.source := sΨ.mem_toOpenPartialHomeomorph_source
  have ey : e y = (0, 0) := by rw [ecoe, Ay, μy]
  have yt : ((0 : ℝ), (0 : ℝ)) ∈ e.target := ey ▸ e.map_source ys
  have ey' : e.symm (0, 0) = y := by rw [← ey]; exact e.left_inv ys
  obtain ⟨V, hV, hVB⟩ := (hB.and loc).exists_mem
  have hT : e.target ∩ e.symm ⁻¹' V ∈ 𝓝 ((0 : ℝ), (0 : ℝ)) :=
    inter_mem (e.open_target.mem_nhds yt)
      ((e.continuousAt_symm yt).preimage_mem_nhds (by rw [ey']; exact hV))
  have line : Continuous fun m : ℝ => ((0 : ℝ), m) := continuous_const.prodMk continuous_id
  obtain ⟨ε, ε0, hε⟩ := Metric.eventually_nhds_iff.1 (line.continuousAt (x := 0)
    |>.preimage_mem_nhds hT)
  set γ : ℝ → ℝ × ℝ := fun m => e.symm (0, m)
  have mem : ∀ m ∈ Ico 0 ε, ((0 : ℝ), m) ∈ e.target ∧ γ m ∈ V := fun m hm =>
    hε (by rw [Real.dist_eq, sub_zero, abs_of_nonneg hm.1]; exact hm.2)
  have Aγ : ∀ m ∈ Ico 0 ε, A (γ m) = 0 ∧ μ (γ m) = m := fun m hm =>
    Prod.ext_iff.1 (e.right_inv (mem m hm).1)
  have cγ : ∀ m ∈ Ico 0 ε, ContinuousAt γ m := fun m hm =>
    (e.continuousAt_symm (mem m hm).1).comp line.continuousAt
  have inj : InjOn (B ∘ γ) (Ico 0 ε) := by
    refine injOn_of_local ordConnected_Ico
      (fun m hm => ((hVB _ (mem m hm).2).1.comp (cγ m hm)).continuousWithinAt) ?_
    intro m hm
    rw [interior_Ico] at hm
    have hm' : m ∈ Ico 0 ε := Ioo_subset_Ico_self hm
    obtain ⟨U, hU, iU⟩ := (hVB _ (mem m hm').2).2 (by rw [(Aγ m hm').2]; exact hm.1)
    refine ⟨γ ⁻¹' U ∩ Ioo 0 ε, inter_mem (cγ m hm' hU) (isOpen_Ioo.mem_nhds hm), ?_⟩
    intro a ha b hb hab
    have a' := Aγ a (Ioo_subset_Ico_self ha.2)
    have b' := Aγ b (Ioo_subset_Ico_self hb.2)
    have := iU ha.1 hb.1 (Prod.ext (by simp [a'.1, b'.1]) hab)
    rw [← a'.2, ← b'.2, this]
  refine ⟨e.source ∩ {z | μ z < ε}, inter_mem (e.open_source.mem_nhds ys)
    (hμ.continuousAt.preimage_mem_nhds (Iio_mem_nhds (μy ▸ ε0))), ?_⟩
  have back : ∀ z ∈ (e.source ∩ {z | μ z < ε}) ∩ {z | 0 ≤ μ z ∧ A z = 0},
      γ (μ z) = z ∧ μ z ∈ Ico 0 ε := by
    rintro z ⟨⟨zs, zε⟩, z0, zA⟩
    refine ⟨?_, z0, zε⟩
    have : e z = (0, μ z) := by rw [ecoe, zA]
    simp only [γ, ← this]
    exact e.left_inv zs
  intro z hz w hw hzw
  rw [← (back z hz).1, ← (back w hw).1]
  congr 1
  refine inj (back z hz).2 (back w hw).2 ?_
  simp only [Function.comp, (back z hz).1, (back w hw).1]
  exact hzw

/-- Let N be C² at γ 0, γ have derivative γ' near 0 and γ' have derivative v at 0. Near 0,
N ∘ γ has derivative dN (γ s) (γ' s), and that has derivative
d²N (γ 0) (γ' 0) (γ' 0) + dN (γ 0) v at 0. -/
private lemma second {N : ℝ × ℝ → ℝ} {γ γ' : ℝ → ℝ × ℝ} {y v : ℝ × ℝ}
    (hN : ContDiffAt ℝ 2 N y) (γ0 : γ 0 = y) (dγ : ∀ᶠ s in 𝓝 0, HasDerivAt γ (γ' s) s)
    (dγ' : HasDerivAt γ' v 0) :
    (∀ᶠ s in 𝓝 0, HasDerivAt (N ∘ γ) (fderiv ℝ N (γ s) (γ' s)) s) ∧
      HasDerivAt (fun s => fderiv ℝ N (γ s) (γ' s))
        (fderiv ℝ (fderiv ℝ N) y (γ' 0) (γ' 0) + fderiv ℝ N y v) 0 := by
  subst γ0
  have d1 : ∀ᶠ z in 𝓝 (γ 0), DifferentiableAt ℝ N z :=
    (hN.eventually (by simp)).mono fun z h => h.differentiableAt two_ne_zero
  have d2 : DifferentiableAt ℝ (fderiv ℝ N) (γ 0) :=
    (hN.fderiv_right (m := 1) (by norm_num)).differentiableAt one_ne_zero
  refine ⟨?_, ?_⟩
  · filter_upwards [dγ, dγ.self_of_nhds.continuousAt.tendsto.eventually d1] with s h1 h2
    exact h2.hasFDerivAt.comp_hasDerivAt s h1
  · exact (d2.hasFDerivAt.comp_hasDerivAt 0 dγ.self_of_nhds).clm_apply dγ'

/-- A strict second derivative test: if g has derivative g' near 0, g' 0 = 0 and g' has a
negative derivative at 0, then g s < g 0 for s ≠ 0 near 0. -/
private lemma lt_of_deriv {g g' : ℝ → ℝ} {d : ℝ} (dg : ∀ᶠ s in 𝓝 0, HasDerivAt g (g' s) s)
    (g0 : g' 0 = 0) (dg' : HasDerivAt g' d 0) (d0 : d < 0) : ∀ᶠ s in 𝓝[≠] 0, g s < g 0 := by
  have sl : ∀ᶠ s in 𝓝[≠] (0 : ℝ), slope g' 0 s < 0 :=
    dg'.tendsto_slope.eventually (eventually_lt_nhds d0)
  rw [eventually_nhdsWithin_iff] at sl ⊢
  obtain ⟨δ, δ0, hδ⟩ := Metric.eventually_nhds_iff.1 (dg.and sl)
  have H : ∀ x, |x| < δ → HasDerivAt g (g' x) x ∧ (x ≠ 0 → g' x / x < 0) := by
    intro x hx
    refine ⟨(hδ (by rwa [Real.dist_eq, sub_zero])).1, fun x0 => ?_⟩
    have := (hδ (by rwa [Real.dist_eq, sub_zero])).2 x0
    rwa [slope_def_field, g0, sub_zero, sub_zero] at this
  refine Metric.eventually_nhds_iff.2 ⟨δ, δ0, fun s hs ns => ?_⟩
  rw [Real.dist_eq, sub_zero] at hs
  have ns : s ≠ 0 := ns
  rcases lt_or_gt_of_ne ns with neg | pos
  · have sub : ∀ x ∈ Icc s 0, |x| < δ := fun x hx => by
      rw [abs_lt] at hs ⊢; constructor <;> linarith [hx.1, hx.2]
    obtain ⟨c, ⟨sc, c0⟩, hc⟩ := exists_hasDerivAt_eq_slope g g' neg
      (continuousOn_of_forall_continuousAt fun x hx => (H x (sub x hx)).1.continuousAt)
      (fun x hx => (H x (sub x (Ioo_subset_Icc_self hx))).1)
    have h1 := (H c (sub c ⟨sc.le, c0.le⟩)).2 c0.ne
    rw [hc] at h1
    rcases div_neg_iff.1 h1 with ⟨h2, -⟩ | ⟨-, h2⟩
    · rcases div_pos_iff.1 h2 with ⟨h3, -⟩ | ⟨-, h3⟩
      · linarith
      · linarith
    · linarith
  · have sub : ∀ x ∈ Icc 0 s, |x| < δ := fun x hx => by
      rw [abs_lt] at hs ⊢; constructor <;> linarith [hx.1, hx.2]
    obtain ⟨c, ⟨c0, cs⟩, hc⟩ := exists_hasDerivAt_eq_slope g g' pos
      (continuousOn_of_forall_continuousAt fun x hx => (H x (sub x hx)).1.continuousAt)
      (fun x hx => (H x (sub x (Ioo_subset_Icc_self hx))).1)
    have h1 := (H c (sub c ⟨c0.le, cs.le⟩)).2 c0.ne'
    rw [hc] at h1
    rcases div_neg_iff.1 h1 with ⟨-, h2⟩ | ⟨h2, -⟩
    · linarith
    · rcases div_neg_iff.1 h2 with ⟨-, h3⟩ | ⟨h3, -⟩
      · linarith
      · linarith

/-- Let A, μ be C² at y, A y = μ y = 0, dA y κ = 0, dA y ≠ 0, κ ≠ 0, dμ y = c dA y, and let
μ - c A have a negative second derivative at 0 along t ↦ y + t κ. Then a neighbourhood of y
meets the set of z with μ z ≥ 0 and A z = 0 at most in y. -/
theorem isolated {A μ : ℝ × ℝ → ℝ} {y κ : ℝ × ℝ} {c : ℝ} (hA : ContDiffAt ℝ 2 A y)
    (hμ : ContDiffAt ℝ 2 μ y) (Ay : A y = 0) (μy : μ y = 0) (Aκ : fderiv ℝ A y κ = 0)
    (A0 : fderiv ℝ A y ≠ 0) (κ0 : κ ≠ 0) (par : fderiv ℝ μ y = c • fderiv ℝ A y)
    (neg : iteratedDeriv 2 (fun t : ℝ => μ (y + t • κ) - c * A (y + t • κ)) 0 < 0) :
    ∃ W ∈ 𝓝 y, W ∩ {z | 0 ≤ μ z ∧ A z = 0} ⊆ {y} := by
  set N : ℝ × ℝ → ℝ := fun z => μ z - c * A z with hNdef
  have hN : ContDiffAt ℝ 2 N y := hμ.sub (contDiffAt_const.mul hA)
  have dN : fderiv ℝ N y = 0 := by
    have h : HasFDerivAt N (fderiv ℝ μ y - c • fderiv ℝ A y) y :=
      (hμ.differentiableAt two_ne_zero).hasFDerivAt.sub
        ((hA.differentiableAt two_ne_zero).hasFDerivAt.const_mul c)
    rw [h.fderiv, par, sub_self]
  -- the second derivative along the line through y in the direction κ
  have hline := second (N := N) (γ := fun t : ℝ => y + t • κ) (γ' := fun _ => κ) (v := 0) hN
    (by simp) (Eventually.of_forall fun s => by
      simpa using ((hasDerivAt_id s).smul_const κ).const_add y) (hasDerivAt_const _ _)
  have hq : fderiv ℝ (fderiv ℝ N) y κ κ < 0 := by
    have e2 : deriv (N ∘ fun t : ℝ => y + t • κ) =ᶠ[𝓝 0]
        fun s => fderiv ℝ N (y + s • κ) κ := hline.1.mono fun s h => h.deriv
    have := (hline.2.congr_of_eventuallyEq e2).deriv
    rw [iteratedDeriv_succ, iteratedDeriv_one] at neg
    have neg' : deriv (deriv (N ∘ fun t : ℝ => y + t • κ)) 0 < 0 := neg
    rw [this, map_zero, add_zero] at neg'
    exact neg'
  -- a functional ℓ with ℓ κ = 1 and the map Φ = (A, ℓ)
  obtain ⟨ℓ, ℓκ⟩ : ∃ ℓ : ℝ × ℝ →L[ℝ] ℝ, ℓ κ = 1 := by
    by_cases h : κ.1 = 0
    · have h2 : κ.2 ≠ 0 := fun h2 => κ0 (Prod.ext h h2)
      exact ⟨κ.2⁻¹ • ContinuousLinearMap.snd ℝ ℝ ℝ, by simp [h2]⟩
    · exact ⟨κ.1⁻¹ • ContinuousLinearMap.fst ℝ ℝ ℝ, by simp [h]⟩
  obtain ⟨L, hL⟩ := pair A0 Aκ (ψ := ℓ) (by rw [ℓκ]; exact one_ne_zero)
  have dΦ : HasFDerivAt (fun z => (A z, ℓ z)) (L : ℝ × ℝ →L[ℝ] ℝ × ℝ) y := by
    rw [hL]; exact (hA.differentiableAt two_ne_zero).hasFDerivAt.prodMk ℓ.hasFDerivAt
  have cΦ : ContDiffAt ℝ 2 (fun z => (A z, ℓ z)) y := hA.prodMk ℓ.contDiff.contDiffAt
  have sΦ := cΦ.hasStrictFDerivAt' dΦ two_ne_zero
  set e := sΦ.toOpenPartialHomeomorph _
  have ecoe (z : ℝ × ℝ) : e z = (A z, ℓ z) := rfl
  have ys : y ∈ e.source := sΦ.mem_toOpenPartialHomeomorph_source
  have ey : e y = (0, ℓ y) := by rw [ecoe, Ay]
  have yt : ((0 : ℝ), ℓ y) ∈ e.target := ey ▸ e.map_source ys
  have ey' : e.symm (0, ℓ y) = y := by rw [← ey]; exact e.left_inv ys
  -- the curve γ through y in A = 0
  set p : ℝ → ℝ × ℝ := fun s => (0, ℓ y + s)
  have p0 : p 0 = (0, ℓ y) := by simp [p]
  have hp (s : ℝ) : HasDerivAt p (0, 1) s :=
    (hasDerivAt_const s (0 : ℝ)).prodMk ((hasDerivAt_id s).const_add (ℓ y))
  set γ := e.symm ∘ p
  have γ0 : γ 0 = y := by simp only [γ, Function.comp, p0, ey']
  have cγ : ContDiffAt ℝ 2 γ 0 := by
    have h1 : ContDiffAt ℝ 2 e.symm (p 0) := by
      rw [p0]; exact e.contDiffAt_symm yt (by rw [ey']; exact dΦ) (by rw [ey']; exact cΦ)
    exact h1.comp 0 (contDiff_const.prodMk (contDiff_const.add contDiff_id)).contDiffAt
  have dγ0 : HasDerivAt γ κ 0 := by
    have h := e.hasFDerivAt_symm yt (by rw [ey']; exact dΦ)
    rw [← p0] at h
    have := h.comp_hasDerivAt 0 (hp 0)
    have hκ : L.symm (0, 1) = κ := by
      rw [ContinuousLinearEquiv.symm_apply_eq, ← ContinuousLinearEquiv.coe_coe, hL]
      simp [Aκ, ℓκ]
    rwa [ContinuousLinearEquiv.coe_coe, hκ] at this
  have dγ : ∀ᶠ s in 𝓝 0, HasDerivAt γ (fderiv ℝ γ s 1) s :=
    (cγ.eventually (by simp)).mono fun s h =>
      (h.differentiableAt two_ne_zero).hasFDerivAt.hasDerivAt
  have dγ' : HasDerivAt (fun s => fderiv ℝ γ s 1) (deriv (fun s => fderiv ℝ γ s 1) 0) 0 :=
    (((cγ.fderiv_right (m := 1) (by norm_num)).differentiableAt one_ne_zero).clm_apply
      (differentiableAt_const _)).hasDerivAt
  have γ'0 : fderiv ℝ γ 0 1 = κ := by rw [fderiv_apply_one_eq_deriv, dγ0.deriv]
  have hcurve := second hN γ0 dγ dγ'
  have hlt := lt_of_deriv hcurve.1 (by rw [γ0, dN]; rfl) hcurve.2
    (by rw [γ'0, dN]; simpa using hq)
  -- μ < 0 on the curve away from y
  have tgt : ∀ᶠ s in 𝓝 (0 : ℝ), p s ∈ e.target :=
    (continuous_const.prodMk (continuous_const.add continuous_id) : Continuous p).continuousAt
      |>.preimage_mem_nhds (by rw [add_zero]; exact e.open_target.mem_nhds yt)
  have hev : ∀ᶠ s in 𝓝 (0 : ℝ), s ≠ 0 → μ (γ s) < 0 := by
    filter_upwards [eventually_nhdsWithin_iff.1 hlt, tgt] with s h1 h2 hs
    have h3 := h1 hs
    have Aγ : A (γ s) = 0 := (Prod.ext_iff.1 (e.right_inv h2)).1
    simp only [Function.comp_apply, hNdef, γ0, Ay, μy, Aγ] at h3
    simpa using h3
  obtain ⟨P, hP, hPs⟩ := hev.exists_mem
  have hℓ : ContinuousAt (fun z => ℓ z - ℓ y) y := (ℓ.continuous.sub continuous_const).continuousAt
  refine ⟨e.source ∩ (fun z => ℓ z - ℓ y) ⁻¹' P,
    inter_mem (e.open_source.mem_nhds ys) (hℓ.preimage_mem_nhds (by rw [sub_self]; exact hP)), ?_⟩
  rintro z ⟨⟨zs, zP⟩, z0, zA⟩
  have hz : γ (ℓ z - ℓ y) = z := by
    have : p (ℓ z - ℓ y) = e z := by rw [ecoe, zA]; simp [p]
    simp only [γ, Function.comp, this]
    exact e.left_inv zs
  rw [mem_singleton_iff]
  by_contra hne
  have := hPs (ℓ z - ℓ y) zP (fun h => hne (by rw [← hz, h, γ0]))
  rw [hz] at this
  linarith

end Max.Hypotheses.PolyMax.Offplane.Fold

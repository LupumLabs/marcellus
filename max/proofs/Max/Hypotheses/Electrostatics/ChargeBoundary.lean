import Max.Hypotheses.Electrostatics.OneCharge

/-! # Limits of count jumps on a fixed support

A count change forces a degenerate equilibrium along the charge segment.
Even if some charges vanish, such equilibria can reach a site only if the
field of the remaining charges vanishes there.
-/

namespace Max.Hypotheses.Electrostatics.ChargeBoundary

set_option autoImplicit false
noncomputable section
open Filter Topology OneCharge

variable {ι V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

/-- Spatial Jacobian of one Coulomb contribution, away from its site. -/
def siteJacobian (p : ι → V) (q : ι → ℝ) (x : V) (i : ι) : V →L[ℝ] V :=
  weight p q x i • ContinuousLinearMap.id ℝ V -
    (3 * q i / dist x (p i) ^ 5) • (innerSL ℝ (x - p i)).smulRight (x - p i)

variable {p : ι → V} {q : ι → ℝ} {x : V}

private theorem siteJacobian_sq (i : ι) (away : x ≠ p i) (v : V) :
    ‖siteJacobian p q x i v‖ ^ 2 = (‖weight p q x i‖ * ‖v‖) ^ 2 +
      3 * (weight p q x i * inner ℝ v (x - p i) / dist x (p i)) ^ 2 := by
  have hd := (dist_pos.mpr away).ne'
  simp only [siteJacobian, sub_apply, smul_apply,
    ContinuousLinearMap.id_apply, ContinuousLinearMap.smulRight_apply, innerSL_apply_apply,
    smul_smul, norm_sub_sq_real, real_inner_smul_left, real_inner_smul_right,
    real_inner_comm v (x - p i), norm_smul, ← dist_eq_norm x (p i),
    mul_pow, Real.norm_eq_abs, sq_abs]
  unfold weight
  field_simp
  ring

private theorem term_lower (i : ι) (away : x ≠ p i) (v : V) :
    ‖weight p q x i‖ * ‖v‖ ≤ ‖siteJacobian p q x i v‖ := by
  apply (sq_le_sq₀ (mul_nonneg (norm_nonneg _) (norm_nonneg _)) (norm_nonneg _)).mp
  rw [siteJacobian_sq i away]
  exact le_add_of_nonneg_right (by positivity)

private theorem term_upper (i : ι) (away : x ≠ p i) :
    ‖siteJacobian p q x i‖ ≤ 2 * ‖weight p q x i‖ := by
  apply ContinuousLinearMap.opNorm_le_bound _ (by positivity)
  intro v
  apply (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp
  rw [siteJacobian_sq i away]
  have h : (weight p q x i * inner ℝ v (x - p i) / dist x (p i)) ^ 2 ≤
      (‖weight p q x i‖ * ‖v‖) ^ 2 := by
    rw [sq_le_sq, abs_of_nonneg (mul_nonneg (norm_nonneg _) (norm_nonneg _)), abs_div,
      abs_mul, abs_of_nonneg dist_nonneg, div_le_iff₀ (dist_pos.mpr away),
      mul_assoc, Real.norm_eq_abs, dist_eq_norm]
    exact mul_le_mul_of_nonneg_left (abs_real_inner_le_norm _ _) (abs_nonneg _)
  linarith

private theorem continuous_term (i : ι) (away : x ≠ p i) :
    ContinuousAt (fun z : (ι → ℝ) × V => siteJacobian p z.1 z.2 i) (q, x) := by
  have hd := (dist_pos.mpr away).ne'
  have hx : Continuous (fun z : (ι → ℝ) × V => z.2 - p i) :=
    continuous_snd.sub continuous_const
  have hq : Continuous (fun z : (ι → ℝ) × V => z.1 i) :=
    (continuous_apply i).comp continuous_fst
  have hr : Continuous (fun z : (ι → ℝ) × V => dist z.2 (p i)) :=
    continuous_snd.dist continuous_const
  have hc := ((ContinuousLinearMap.smulRightL ℝ V V).continuous.comp
    ((innerSL ℝ).continuous.comp hx)).clm_apply hx
  exact ((hq.continuousAt.div (hr.pow 3).continuousAt (pow_ne_zero 3 hd)).smul
    continuousAt_const).sub (((continuousAt_const.mul hq.continuousAt).div
      (hr.pow 5).continuousAt (pow_ne_zero 5 hd)).smul hc.continuousAt)

private theorem tendsto_partial {r : ℕ → ι → ℝ} {y : ℕ → V}
    (hr : Tendsto r atTop (𝓝 q)) (hy : Tendsto y atTop (𝓝 x)) (s : Finset ι)
    (away : ∀ i ∈ s, x ≠ p i) :
    Tendsto (fun n => ∑ i ∈ s, siteJacobian p (r n) (y n) i) atTop
      (𝓝 (∑ i ∈ s, siteJacobian p q x i)) := by
  refine tendsto_finsetSum (f := fun i n => siteJacobian p (r n) (y n) i)
    (a := siteJacobian p q x) s ?_
  intro i hi
  have ht := (continuous_term (p := p) (q := q) (x := x) i (away i hi)).tendsto
  simpa only [Function.comp_def] using ht.comp (hr.prodMk_nhds hy)

variable [Fintype ι] [FiniteDimensional ℝ V]

/-- At a singular zero, the inverse-cube weight of any one charge is
bounded by the operator norm of the remaining spatial derivative. -/
theorem singular_weight_le [DecidableEq ι] (i : ι) (he : Equilibrium p q x)
    (hs : ¬ Nondegenerate p q x) :
    ‖weight p q x i‖ ≤ ‖∑ j ∈ Finset.univ.erase i, siteJacobian p q x j‖ := by
  have hni : ¬ Function.Injective (jacobian p q x) := by
    intro inj
    apply hs
    refine ⟨he, ?_⟩
    rw [fderiv_field he.1]
    exact ⟨inj, (LinearMap.injective_iff_surjective (f := (jacobian p q x).toLinearMap)).mp inj⟩
  unfold Function.Injective at hni
  push Not at hni
  obtain ⟨v, w, heq, hne⟩ := hni
  have hz : (siteJacobian p q x i +
      ∑ j ∈ Finset.univ.erase i, siteJacobian p q x j) (v - w) = 0 := by
    rw [Finset.add_sum_erase _ _ (Finset.mem_univ i)]
    change jacobian p q x (v - w) = 0
    rw [map_sub, heq, sub_self]
  rw [add_apply] at hz
  apply le_of_mul_le_mul_right _ (norm_pos_iff.mpr (sub_ne_zero.mpr hne))
  refine (term_lower i (he.1 i) (v - w)).trans ?_
  rw [eq_neg_of_add_eq_zero_left hz, norm_neg]
  exact ContinuousLinearMap.le_opNorm _ _

/-- A singular equilibrium cannot give any site more than two thirds
of its barycentric weight. This bound is independent of the strengths. -/
theorem barycentric_cap (i : ι) (hq : ∀ j, 0 ≤ q j) (he : Equilibrium p q x)
    (hs : ¬ Nondegenerate p q x) :
    3 * weight p q x i ≤ 2 * ∑ j, weight p q x j := by
  classical
  have hw (j) : 0 ≤ weight p q x j := div_nonneg (hq j) (pow_nonneg dist_nonneg _)
  have h : weight p q x i ≤ 2 * ∑ j ∈ Finset.univ.erase i, weight p q x j := by
    have hle := (singular_weight_le i he hs).trans (norm_sum_le _ _)
    rw [Real.norm_of_nonneg (hw i)] at hle
    rw [Finset.mul_sum]
    apply hle.trans
    exact Finset.sum_le_sum fun j _ => by
      simpa only [Real.norm_of_nonneg (hw j)] using term_upper (q := q) j (he.1 j)
  rw [← Finset.univ.add_sum_erase _ (Finset.mem_univ i)]
  linarith

/-- At a disappearing site the field in the second alternative is exactly
the field of the remaining charges. The site is still excluded from
`Equilibrium`. -/
def Obstruction (p : ι → V) (q : ι → ℝ) (x : V) : Prop :=
  (Equilibrium p q x ∧ ¬ Nondegenerate p q x) ∨
    ∃ i, x = p i ∧ q i = 0 ∧ field p q (p i) = 0

theorem singular_limit (distinct : Function.Injective p)
    {r : ℕ → ι → ℝ} {y : ℕ → V} (hr : Tendsto r atTop (𝓝 q)) (hy : Tendsto y atTop (𝓝 x))
    (he : ∀ n, Equilibrium p (r n) (y n)) (hs : ∀ n, ¬ Nondegenerate p (r n) (y n)) :
    Obstruction p q x := by
  classical
  have h := hr.prodMk_nhds hy
  by_cases away : ∀ i, x ≠ p i
  · left
    have hf := (contDiffAt_uncurry_field (q := q) away).continuousAt.tendsto.comp h
    have hz : field p q x = 0 :=
      tendsto_nhds_unique_of_eventuallyEq hf tendsto_const_nhds
        (Eventually.of_forall fun n => (he n).2)
    refine ⟨⟨away, hz⟩, fun hreg => ?_⟩
    haveI := FiniteDimensional.complete ℝ V
    have hu := ContinuousLinearMap.isUnit_iff_bijective.mpr hreg.2
    rw [fderiv_field away] at hu
    have hj : Tendsto (fun n => jacobian p (r n) (y n)) atTop (𝓝 (jacobian p q x)) :=
      tendsto_partial (p := p) hr hy Finset.univ fun i _ => away i
    obtain ⟨n, hn⟩ := (hj.eventually (Units.isOpen.eventually_mem hu)).exists
    apply hs n
    refine ⟨he n, ?_⟩
    rw [fderiv_field (he n).1]
    exact ContinuousLinearMap.isUnit_iff_bijective.mp hn
  push Not at away
  obtain ⟨i, rfl⟩ := away
  have hq : q i = 0 := by
    by_contra hn
    obtain ⟨n, hnot⟩ := (h.eventually (eventually_not_equilibrium_near_site distinct i hn)).exists
    exact hnot (he n)
  refine Or.inr ⟨i, rfl, hq, ?_⟩
  let s := Finset.univ.erase i
  have ha : ∀ j ∈ s, p i ≠ p j := fun j hj => distinct.ne (Finset.mem_erase.mp hj).1.symm
  let J := fun (a : ι → ℝ) (b : V) => ∑ j ∈ s, siteJacobian p a b j
  let G := fun (a : ι → ℝ) (b : V) => ∑ j ∈ s, weight p a b j • (b - p j)
  have hJ : Tendsto (fun n => J (r n) (y n)) atTop (𝓝 (J q (p i))) :=
    tendsto_partial hr hy s ha
  have hG : Tendsto (fun n => G (r n) (y n)) atTop (𝓝 (G q (p i))) := by
    apply tendsto_finsetSum (f := fun j n => weight p (r n) (y n) j • (y n - p j))
      (a := fun j => weight p q (p i) j • (p i - p j)) s
    intro j hj
    exact ((tendsto_pi_nhds.mp hr j).div ((hy.dist tendsto_const_nhds).pow 3)
      (pow_ne_zero 3 (dist_pos.mpr (ha j hj)).ne')).smul (hy.sub tendsto_const_nhds)
  have bound (n : ℕ) : ‖G (r n) (y n)‖ ≤ ‖J (r n) (y n)‖ * dist (y n) (p i) := by
    have hz : weight p (r n) (y n) i • (y n - p i) + G (r n) (y n) = 0 :=
      (Finset.univ.add_sum_erase _ (Finset.mem_univ i)).trans (he n).2
    rw [eq_neg_of_add_eq_zero_right hz, norm_neg, norm_smul, ← dist_eq_norm]
    exact mul_le_mul_of_nonneg_right (singular_weight_le i (he n) (hs n)) dist_nonneg
  have hle := le_of_tendsto_of_tendsto' hG.norm
    (hJ.norm.mul (hy.dist (tendsto_const_nhds (x := p i)))) bound
  have hz : G q (p i) = 0 := by simpa using hle
  unfold field
  rw [← Finset.univ.add_sum_erase _ (Finset.mem_univ i), sub_self, smul_zero, zero_add]
  exact hz

variable [DecidableEq ι] [Nonempty ι]

/-- A change in the global count forces a degenerate intermediate zero,
including an endpoint if it is already singular. -/
theorem singular_between (distinct : Function.Injective p) (positive_q : ∀ i, 0 < q i)
    (j : ι) {δ : ℝ} (small : δ ∈ Set.Ico 0 1)
    (jump : {x | Equilibrium p (decrement j δ q) x}.ncard ≠ {x | Equilibrium p q x}.ncard) :
    ∃ t ∈ Set.Icc 0 δ, ∃ x, Equilibrium p (decrement j t q) x ∧
      ¬ Nondegenerate p (decrement j t q) x := by
  by_contra! h
  let count := fun t => {x | Equilibrium p (decrement j t q) x}.ncard
  have hc : ContinuousOn count (Set.Icc 0 δ) := by
    intro t ht
    have hd : Continuous (fun u => decrement j u q) :=
      (continuous_decrement j).comp (continuous_id.prodMk continuous_const)
    have hs := (positive_exact_count distinct
      (positive j (ht.2.trans_lt small.2) positive_q) (h t ht)).2
    exact tendsto_const_nhds.congr' (((hd.continuousWithinAt.tendsto).eventually hs).mono
      fun _ h' => h'.2.1.symm)
  have eq := isPreconnected_Icc.constant hc (Set.right_mem_Icc.mpr small.1)
    (Set.left_mem_Icc.mpr small.1)
  exact jump (by simpa only [count, at_zero] using eq)

omit [Fintype ι] [Nonempty ι] in
private theorem tendsto_decrement {r : ℕ → ι → ℝ} {t : ℕ → ℝ}
    (j : ℕ → ι) (hr : Tendsto r atTop (𝓝 q)) (ht : Tendsto t atTop (𝓝 0)) :
    Tendsto (fun n => decrement (j n) (t n) (r n)) atTop (𝓝 q) := by
  apply tendsto_pi_nhds.mpr
  intro i
  have hc := tendsto_pi_nhds.mp hr i
  have hd : Tendsto (fun n => (1 - t n) * r n i) atTop (𝓝 (q i)) := by
    simpa using ((tendsto_const_nhds (x := (1 : ℝ))).sub ht).mul hc
  intro s hs
  change ∀ᶠ n in atTop, decrement (j n) (t n) (r n) i ∈ s
  filter_upwards [hc.eventually (eventually_mem_set.mpr hs),
    hd.eventually (eventually_mem_set.mpr hs)] with n hn hm
  unfold decrement
  split
  · exact hm
  exact hn

/-- Every sequence of count jumps of vanishing relative size has a
subsequence of starts converging to an obstruction in the closed simplex.
The changed label can vary with the sequence. -/
theorem jump_subsequence (distinct : Function.Injective p)
    (r : ℕ → ι → ℝ) (j : ℕ → ι) (δ : ℕ → ℝ)
    (normalized : ∀ n, Normalized (r n)) (small : ∀ n, δ n ∈ Set.Ico 0 1)
    (hd : Tendsto δ atTop (𝓝 0))
    (jump : ∀ n, {x | Equilibrium p (decrement (j n) (δ n) (r n)) x}.ncard ≠
      {x | Equilibrium p (r n) x}.ncard) :
    ∃ q ∈ stdSimplex ℝ ι, ∃ φ : ℕ → ℕ, StrictMono φ ∧ Tendsto (r ∘ φ) atTop (𝓝 q) ∧
      ∃ x ∈ convexHull ℝ (Set.range p), Obstruction p q x := by
  choose t ht y he hs using fun n =>
    singular_between distinct (normalized n).1 (j n) (small n) (jump n)
  have hpos (n : ℕ) := positive (j n) ((ht n).2.trans_lt (small n).2) (normalized n).1
  have hK := (isCompact_stdSimplex ℝ ι).prod ((Set.finite_range p).isCompact_convexHull ℝ)
  obtain ⟨⟨q, x⟩, ⟨hq, hx⟩, φ, hm, hlim⟩ :=
    hK.tendsto_subseq (x := fun n => (r n, y n)) fun n =>
      ⟨⟨fun i => ((normalized n).1 i).le, (normalized n).2⟩, (he n).mem_convexHull (hpos n)⟩
  have hq' : Tendsto (r ∘ φ) atTop (𝓝 q) := hlim.fst_nhds
  have ht' : Tendsto t atTop (𝓝 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hd
      (fun n => (ht n).1) (fun n => (ht n).2)
  have hr := tendsto_decrement (j ∘ φ) hq' (ht'.comp hm.tendsto_atTop)
  exact ⟨q, hq, φ, hm, hq', x, hx,
    singular_limit distinct hr hlim.snd_nhds (fun n => he (φ n)) (fun n => hs (φ n))⟩

omit [DecidableEq ι] [Nonempty ι] [FiniteDimensional ℝ V] in
/-- An exposed site cannot absorb a degenerate zero when its charge
vanishes. The exposing vector has positive pairing with every displacement
from a different site. -/
theorem field_ne_zero_of_exposed (distinct : Function.Injective p)
    (hq : q ∈ stdSimplex ℝ ι) (i : ι) (hi : q i = 0)
    (v : V) (exposed : ∀ j, j ≠ i → 0 < inner ℝ v (p i - p j)) :
    field p q (p i) ≠ 0 := by
  have pos : ∃ j, 0 < q j := by
    by_contra! hn
    have allzero : ∀ j, q j = 0 := fun j => (hn j).antisymm (hq.1 j)
    have := hq.2
    simp [allzero] at this
  obtain ⟨j, hj⟩ := pos
  have hne : j ≠ i := fun h => hj.ne' (h.symm ▸ hi)
  have hp : 0 < inner ℝ v (field p q (p i)) := by
    rw [field, inner_sum]
    apply Finset.sum_pos'
    · intro k _
      rw [real_inner_smul_right]
      by_cases hk : k = i
      · simp [hk]
      exact mul_nonneg (div_nonneg (hq.1 k) (pow_nonneg dist_nonneg _)) (exposed k hk).le
    refine ⟨j, Finset.mem_univ j, ?_⟩
    rw [real_inner_smul_right]
    exact mul_pos (div_pos hj (pow_pos (dist_pos.mpr (distinct.ne hne.symm)) _)) (exposed j hne)
  exact fun hz => by simp [hz] at hp

omit [DecidableEq ι] [Nonempty ι] [FiniteDimensional ℝ V] in
/-- On a sphere even boundary limits must have a pole-free degenerate
equilibrium. The vanishing labels cannot account for the jump alone. -/
theorem Obstruction.of_sphere (h : Obstruction p q x) (distinct : Function.Injective p)
    (hq : q ∈ stdSimplex ℝ ι) {c : V} {R : ℝ} (sphere : ∀ i, ‖p i - c‖ = R) :
    Equilibrium p q x ∧ ¬ Nondegenerate p q x := by
  rcases h with he | ⟨i, _, hi, hz⟩
  · exact he
  exfalso
  refine field_ne_zero_of_exposed distinct hq i hi (p i - c) (fun j hj => ?_) hz
  have hn : 0 < ‖(p i - c) - (p j - c)‖ ^ 2 := by
    rw [sub_sub_sub_cancel_right]
    exact sq_pos_of_ne_zero (norm_ne_zero_iff.mpr (sub_ne_zero.mpr (distinct.ne hj.symm)))
  rw [norm_sub_sq_real, sphere, sphere] at hn
  rw [← sub_sub_sub_cancel_right (p i) (p j) c, inner_sub_right, real_inner_self_eq_norm_sq, sphere]
  linarith

omit [DecidableEq ι] in
/-- The exposed-site margin persists uniformly up to the boundary
of the positive cone, independently of charge ratios. -/
theorem exposed_margin (i : ι) (v : V) {m : ℝ} (hm : 0 ≤ m)
    (exposed : ∀ j, j ≠ i → m ≤ inner ℝ v (p i - p j))
    (hq : ∀ j, 0 < q j) (he : Equilibrium p q x) (hs : ¬ Nondegenerate p q x) :
    m ≤ 3 * inner ℝ v (p i - x) := by
  classical
  let w := weight p q x
  have hw (j) : 0 < w j := div_pos (hq j) (pow_pos (dist_pos.mpr (he.1 j)) _)
  have hsum := Finset.sum_pos (fun j _ => hw j) Finset.univ_nonempty
  have hid : (∑ j, w j) * inner ℝ v (p i - x) =
      ∑ j, w j * inner ℝ v (p i - p j) := by
    have hz := congrArg (fun u => inner ℝ v u) he.2
    simp only [field, inner_sum, real_inner_smul_right, inner_zero_right, inner_sub_right,
      mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul] at hz
    simp only [w, inner_sub_right, mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul]
    linarith
  have hcap : 3 * w i ≤ 2 * ∑ j, w j := barycentric_cap i (fun j => (hq j).le) he hs
  have hbound : (∑ j ∈ Finset.univ.erase i, w j) * m ≤
      (∑ j, w j) * inner ℝ v (p i - x) := by
    rw [hid, ← Finset.univ.add_sum_erase _ (Finset.mem_univ i), sub_self,
      inner_zero_right, mul_zero, zero_add, Finset.sum_mul]
    exact Finset.sum_le_sum fun j hj =>
      mul_le_mul_of_nonneg_left (exposed j (Finset.mem_erase.mp hj).1) (hw j).le
  apply le_of_mul_le_mul_left _ hsum
  have hadd := Finset.univ.add_sum_erase w (Finset.mem_univ i)
  linarith [mul_le_mul_of_nonneg_right hcap hm, congrArg (· * m) hadd]

omit [DecidableEq ι] in
/-- A lower bound on the distance to each pole using only the common
sphere radius and the separation from the other sites. -/
theorem sphere_distance (i : ι) {c : V} {R d : ℝ} (sphere : ∀ j, ‖p j - c‖ = R)
    (sep : ∀ j, j ≠ i → d ^ 2 ≤ dist (p i) (p j) ^ 2)
    (hq : ∀ j, 0 < q j) (he : Equilibrium p q x) (hs : ¬ Nondegenerate p q x) :
    d ^ 2 ≤ 6 * R * dist x (p i) := by
  have h := exposed_margin i (p i - c) (m := d ^ 2 / 2) (by positivity)
    (fun j hj => by
      have hsep := sep j hj
      rw [dist_eq_norm, ← sub_sub_sub_cancel_right (p i) (p j) c,
        norm_sub_sq_real, sphere, sphere] at hsep
      rw [← sub_sub_sub_cancel_right (p i) (p j) c, inner_sub_right,
        real_inner_self_eq_norm_sq, sphere]
      linarith) hq he hs
  have hu := (le_abs_self _).trans (abs_real_inner_le_norm (p i - c) (p i - x))
  rw [sphere, ← dist_eq_norm, dist_comm] at hu
  linarith

end
end Max.Hypotheses.Electrostatics.ChargeBoundary

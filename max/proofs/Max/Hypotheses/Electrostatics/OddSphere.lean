import Max.Hypotheses.Electrostatics.OddSphereParity
import Max.Hypotheses.Electrostatics.SphereBalanceArea
import Mathlib.GroupTheory.CosetCover

/-! # The odd-degree bound for spherical quadrature

An odd linear factor times a square from the parity space has zero
average. Splitting the resulting diagonal form by sign gives two
injective sampling maps. The signs may include those of the weights.
-/

namespace Max.Hypotheses.Electrostatics.SpherePolynomial

set_option autoImplicit false

open MeasureTheory Module

variable {ι E : Type*} [Fintype ι] [AddCommGroup E] [Module ℝ E]

/-- Choose a direction missing all of a finite family of proper hyperplanes. -/
theorem exists_avoiding_kernels (L : ι → E →ₗ[ℝ] ℝ) (hn : ∀ i, L i ≠ 0) :
    ∃ v, ∀ i, L i v ≠ 0 := by
  by_contra! h
  have cover : ⋃ i, (LinearMap.ker (L i) : Set E) = Set.univ := by
    exact Set.eq_univ_of_forall fun v => Set.mem_iUnion.mpr (h v)
  obtain ⟨i, hi⟩ := Subspace.exists_eq_top_of_iUnion_eq_univ cover
  exact hn i (LinearMap.ker_eq_top.mp hi)

/-- Each sign block must detect the whole space. Zero diagonal entries
are allowed as long as the nonzero entries suffice to detect it. -/
theorem card_bound_of_isotropic (A : E →ₗ[ℝ] (ι → ℝ)) (d : ι → ℝ)
    (isotropic : ∀ f, ∑ i, d i * A f i ^ 2 = 0)
    (detect : ∀ f, (∀ i, d i * A f i ^ 2 = 0) → f = 0) :
    2 * finrank ℝ E ≤ Fintype.card ι := by
  classical
  have bound (P : ι → Prop) (sign : (∀ i, ¬P i → d i ≤ 0) ∨ (∀ i, ¬P i → 0 ≤ d i)) :
      finrank ℝ E ≤ Fintype.card {i // P i} := by
    let T := (LinearMap.funLeft ℝ ℝ (Subtype.val : {i // P i} → ι)).comp A
    have inj : Function.Injective T := by
      apply LinearMap.ker_eq_bot.mp
      refine LinearMap.ker_eq_bot'.mpr fun f hf => detect f ?_
      have hz (i) (hi : P i) : d i * A f i ^ 2 = 0 := by
        rw [show A f i = 0 from congrFun hf ⟨i, hi⟩, sq, zero_mul, mul_zero]
      rcases sign with hn | hp
      · have h (i) (_ : i ∈ Finset.univ) : d i * A f i ^ 2 ≤ 0 := by
          by_cases hi : P i
          · exact (hz i hi).le
          exact mul_nonpos_of_nonpos_of_nonneg (hn i hi) (sq_nonneg _)
        exact fun i => (Finset.sum_eq_zero_iff_of_nonpos h).mp (isotropic f) i (Finset.mem_univ i)
      · have h (i) (_ : i ∈ Finset.univ) : 0 ≤ d i * A f i ^ 2 := by
          by_cases hi : P i
          · exact (hz i hi).ge
          exact mul_nonneg (hp i hi) (sq_nonneg _)
        exact fun i => (Finset.sum_eq_zero_iff_of_nonneg h).mp (isotropic f) i (Finset.mem_univ i)
    simpa only [finrank_pi] using LinearMap.finrank_le_finrank_of_injective inj
  have hp := bound (fun i => 0 < d i) (.inl fun _ hi => le_of_not_gt hi)
  have hn := bound (fun i => ¬0 < d i) (.inr fun _ hi => (not_not.mp hi).le)
  rw [Fintype.card_subtype_compl] at hn
  omega

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V]
  {p : ι → V} {w : ι → ℝ} {m : ℕ}

theorem square_detects {g : V → ℝ} (hg : g ∈ space V m)
    (hz : (⨍ x, g x.val ^ 2 ∂(volume : Measure V).toSphere) = 0) :
    ∀ x : {x : V // ‖x‖ = 1}, g x.val = 0 := by
  intro x
  by_contra hx
  haveI : Nontrivial V := ⟨x.val, 0, by
    intro h
    have h1 := x.property
    rw [h, norm_zero] at h1
    exact zero_ne_one h1⟩
  haveI : NeZero (volume : Measure V).toSphere := ⟨Measure.toSphere_ne_zero _⟩
  let y : Metric.sphere (0 : V) 1 := ⟨x.val, by simpa [Metric.mem_sphere] using x.property⟩
  have hc : Continuous (fun z : Metric.sphere (0 : V) 1 => g z.val ^ 2) :=
    ((continuous_of_mem hg).comp continuous_subtype_val).pow 2
  have hi := integral_pos_of_integrable_nonneg_nonzero (μ := (volume : Measure V).toSphere)
    hc (hc.integrable_of_hasCompactSupport (.of_compactSpace _)) (fun _ => sq_nonneg _)
    (show g y.val ^ 2 ≠ 0 from pow_ne_zero _ hx)
  rw [average_eq, smul_eq_mul] at hz
  exact (mul_pos (inv_pos.mpr measureReal_univ_pos) hi).ne' hz

/-- The odd bound requires neither antipodal nodes nor positive weights. -/
theorem odd_card_bound (hV : finrank ℝ V = 3) (unit : ∀ i, ‖p i‖ = 1)
    (rule : ∀ f ∈ space V (2 * m + 1),
      ∑ i, w i * f (p i) = ⨍ x, f x.val ∂(volume : Measure V).toSphere) :
    (m + 1) * (m + 2) ≤ Fintype.card ι := by
  obtain ⟨v, hv⟩ := exists_avoiding_kernels (fun i => innerₗ V (p i)) (by
    intro i hi
    have h : inner ℝ (p i) (p i) = 0 := LinearMap.congr_fun hi (p i)
    rw [real_inner_self_eq_norm_sq, unit, one_pow] at h
    exact one_ne_zero h)
  let l := innerₗ V v
  have hn (i) : l (p i) ≠ 0 := by
    change inner ℝ v (p i) ≠ 0
    rw [real_inner_comm]
    exact hv i
  let A := (LinearMap.funLeft ℝ ℝ (fun i => ⟨p i, unit i⟩)).domRestrict (parity V m)
  rw [← parity_finrank hV m]
  apply card_bound_of_isotropic A (fun i => w i * l (p i))
  · rintro ⟨_, ⟨g, hg, rfl⟩, he⟩
    have hl : (l : V → ℝ) ∈ space V 1 := by
      rw [space_one]
      exact ⟨0, l, by simp⟩
    let f := fun x => l x * g x ^ 2
    have hf : f ∈ space V (2 * m + 1) := mono (by omega) (mul_mem hl (pow_mem hg 2))
    have odd (x : Metric.sphere (0 : V) 1) : f (-x.val) = -f x.val := by
      have h : g (-x.val) = (-1 : ℝ) ^ m * g x.val := he ⟨x.val, by simp⟩
      have hs : ((-1 : ℝ) ^ m) ^ 2 = 1 := by
        rw [← pow_mul, mul_comm m, pow_mul, neg_sq, one_pow, one_pow]
      simp only [f, map_neg, h, mul_pow, hs, one_mul, neg_mul]
    have h := area_invariant (LinearIsometryEquiv.neg ℝ) f (continuous_of_mem hf)
    have neg (z : V) : LinearIsometryEquiv.neg ℝ z = -z := rfl
    simp only [neg, odd, average_eq, integral_neg, smul_neg] at h
    change ∑ i, w i * l (p i) * g (p i) ^ 2 = 0
    simp_rw [mul_assoc]
    rw [rule f hf, average_eq]
    exact self_eq_neg.mp h
  · rintro ⟨_, ⟨g, hg, rfl⟩, _⟩ hz
    apply Subtype.ext
    apply funext
    apply square_detects hg
    rw [← rule (fun x => g x ^ 2) (mono (by omega) (pow_mem hg 2))]
    apply Finset.sum_eq_zero
    intro i _
    specialize hz i
    change w i * l (p i) * g (p i) ^ 2 = 0 at hz
    rw [mul_right_comm] at hz
    exact (mul_eq_zero.mp hz).resolve_right (hn i)

/-- Degree seven on one sphere costs at least twenty sites. -/
theorem seven_card_bound (hV : finrank ℝ V = 3) (unit : ∀ i, ‖p i‖ = 1)
    (rule : ∀ f ∈ space V 7,
      ∑ i, w i * f (p i) = ⨍ x, f x.val ∂(volume : Measure V).toSphere) :
    20 ≤ Fintype.card ι :=
  odd_card_bound (m := 3) hV unit rule

end Max.Hypotheses.Electrostatics.SpherePolynomial

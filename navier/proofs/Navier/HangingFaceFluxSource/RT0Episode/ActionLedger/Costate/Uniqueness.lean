import Navier.HangingFaceFluxSource.RT0Episode.ActionLedger.Costate.Canonical

/-! # Canonical formula and uniqueness (L13)

A Lipschitz costate system is integrated by its own force: `P = P 0 + Ψ` with
`Ψ = ∫₀ᵗ (f + Σ ρ j n j)` (`IsCostate.integral_form`). The cone condition gives
`P i 0 ≤ M i - Ψ i` everywhere, with equality at a time where `P i` touches `M i`, in particular
at any time with positive rate; hence `P i = Ψ i + inf (M i - Ψ i)` in a coordinate that touches
(`IsCostate.formula_fst`, `IsCostate.formula_snd`). In a coordinate frozen throughout, shifting
by `δ` keeps a costate exactly when `δ ≤ inf (M i - P i)` (`IsCostate.shift_frozen_iff`).

With zero axis densities the normal force is determined: it is `M' - f` at contacts and zero
elsewhere, almost everywhere (`force_determined`). Two such costates differ by a constant
vector, zero in every coordinate that moves somewhere (`IsCostate.unique`). The canonical system
of `canonical_costate` is such a system (`canonical_unique`).
-/

open Set MeasureTheory Filter Topology

namespace Navier.HangingFaceFluxSource.RT0Episode.ActionLedger.Costate

open PotentialLower (Coord dot AC)

noncomputable section

/-- The normal force `Σ ρ j n j`. -/
def force {p : ℕ} (n : Fin p → Coord) (ρ : Fin p → ℝ → ℝ) (t : ℝ) : Coord := ∑ j, ρ j t • n j

/-- A normal Lipschitz costate system on `[0, h]` with face densities `ρ` for the path `r`;
membership of `r` in the polygon and `v ≥ 0` are separate hypotheses wherever they are used. -/
structure IsCostate {p : ℕ} (n : Fin p → Coord) (c : Fin p → ℝ) (h : ℝ) (r v M f : ℝ → Coord)
    (P : ℝ → Coord) (ρ : Fin p → ℝ → ℝ) : Prop where
  lipschitz : ∃ L, ∀ s ∈ Icc 0 h, ∀ t ∈ Icc 0 h, len (P t - P s) ≤ L * |t - s|
  euler : ∀ᵐ t, t ∈ Ioo 0 h → HasDerivAt P (f t + force n ρ t) t
  nonneg : ∀ j, ∀ᵐ t, t ∈ Ioo 0 h → 0 ≤ ρ j t
  integrable : ∀ j, IntervalIntegrable (ρ j) volume 0 h
  support : ∀ j t, t ∈ Ioo 0 h → ρ j t ≠ 0 → dot (n j) (r t) = c j
  cone : ∀ t ∈ Icc 0 h, Cone (M t) (v t) (P t)

namespace IsCostate

variable {p : ℕ} {n : Fin p → Coord} {c : Fin p → ℝ} {h : ℝ} {r v M f P : ℝ → Coord}
  {ρ : Fin p → ℝ → ℝ}

theorem lipschitzOnWith (hP : IsCostate n c h r v M f P ρ) :
    ∃ K, LipschitzOnWith K P (Icc 0 h) := by
  obtain ⟨L, hL⟩ := hP.lipschitz
  refine ⟨(max L 0).toNNReal, lipschitzOnWith_of_len (le_max_right _ _) fun s hs t ht => ?_⟩
  exact (hL s hs t ht).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (abs_nonneg _))

theorem ac (hP : IsCostate n c h r v M f P ρ) (hh : 0 ≤ h) :
    AbsolutelyContinuousOnInterval P 0 h := by
  obtain ⟨K, hK⟩ := hP.lipschitzOnWith
  exact LipschitzOnWith.absolutelyContinuousOnInterval (by rwa [uIcc_of_le hh])

theorem ac_fst (hP : IsCostate n c h r v M f P ρ) (hh : 0 ≤ h) :
    AbsolutelyContinuousOnInterval (fun t => (P t).1) 0 h := by
  obtain ⟨L, hL⟩ := hP.lipschitz
  refine LipschitzOnWith.absolutelyContinuousOnInterval (K := (max L 0).toNNReal) ?_
  rw [uIcc_of_le hh]
  refine LipschitzOnWith.of_dist_le_mul fun x hx y hy => ?_
  rw [Real.coe_toNNReal _ (le_max_right _ _), Real.dist_eq, Real.dist_eq]
  exact (abs_fst_le_len (P x - P y)).trans ((hL y hy x hx).trans
    (mul_le_mul_of_nonneg_right (le_max_left _ _) (abs_nonneg _)))

theorem ac_snd (hP : IsCostate n c h r v M f P ρ) (hh : 0 ≤ h) :
    AbsolutelyContinuousOnInterval (fun t => (P t).2) 0 h := by
  obtain ⟨L, hL⟩ := hP.lipschitz
  refine LipschitzOnWith.absolutelyContinuousOnInterval (K := (max L 0).toNNReal) ?_
  rw [uIcc_of_le hh]
  refine LipschitzOnWith.of_dist_le_mul fun x hx y hy => ?_
  rw [Real.coe_toNNReal _ (le_max_right _ _), Real.dist_eq, Real.dist_eq]
  exact (abs_snd_le_len (P x - P y)).trans ((hL y hy x hx).trans
    (mul_le_mul_of_nonneg_right (le_max_left _ _) (abs_nonneg _)))

/-- A costate is the integral of its force. -/
theorem integral_form (hP : IsCostate n c h r v M f P ρ) (hh : 0 ≤ h) :
    ∀ t ∈ Icc 0 h, P t = P 0 + primitive (fun s => f s + force n ρ s) 0 t := by
  intro t ht
  have hsub : uIcc 0 t ⊆ uIcc 0 h := by
    rw [uIcc_of_le ht.1, uIcc_of_le hh]; exact Icc_subset_Icc le_rfl ht.2
  have hne : ∀ᵐ s : ℝ ∂volume, s ≠ h := by simp [ae_iff, measure_singleton]
  have hae : ∀ i : Fin 2, ∀ᵐ s, s ∈ Set.uIoc 0 t →
      deriv (fun u => if i = 0 then (P u).1 else (P u).2) s =
        if i = 0 then (f s + force n ρ s).1 else (f s + force n ρ s).2 := by
    intro i
    filter_upwards [hP.euler, hne] with s hs hsh hsI
    rw [uIoc_of_le ht.1] at hsI
    have hsI' : s ∈ Ioo 0 h := ⟨hsI.1, lt_of_le_of_ne (hsI.2.trans ht.2) hsh⟩
    have hd := hs hsI'
    fin_cases i
    · exact ((ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt s hd).deriv
    · exact ((ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt s hd).deriv
  refine Prod.ext ?_ ?_
  · have hint := ((hP.ac_fst hh).mono hsub).integral_deriv_eq_sub
    have hc := intervalIntegral.integral_congr_ae (hae 0)
    simp only [Fin.isValue, ↓reduceIte] at hc
    rw [Prod.fst_add]
    show _ = _ + ∫ u in (0 : ℝ)..t, (f u + force n ρ u).1
    rw [← hc, hint]; ring
  · have hint := ((hP.ac_snd hh).mono hsub).integral_deriv_eq_sub
    have hc := intervalIntegral.integral_congr_ae (hae 1)
    simp only [Fin.isValue, one_ne_zero, ↓reduceIte] at hc
    rw [Prod.snd_add]
    show _ = _ + ∫ u in (0 : ℝ)..t, (f u + force n ρ u).2
    rw [← hc, hint]; ring

/-- `Ψ = ∫₀ᵗ (f + Σ ρ j n j)`. -/
def Ψ (n : Fin p → Coord) (f : ℝ → Coord) (ρ : Fin p → ℝ → ℝ) : ℝ → Coord :=
  primitive (fun s => f s + force n ρ s) 0

/-- In the first coordinate `P 0` is at most every `M - Ψ`; if `P` touches `M` somewhere, the
canonical formula holds. -/
theorem formula_fst (hP : IsCostate n c h r v M f P ρ) (hh : 0 ≤ h) {s₀ : ℝ}
    (hs₀ : s₀ ∈ Icc 0 h) (htouch : (P s₀).1 = (M s₀).1) :
    ∀ t ∈ Icc 0 h,
      (P t).1 = (Ψ n f ρ t).1 + sInf ((fun s => (M s).1 - (Ψ n f ρ s).1) '' Icc 0 h) := by
  have hform := hP.integral_form hh
  have low : ∀ s ∈ Icc 0 h, (P 0).1 ≤ (M s).1 - (Ψ n f ρ s).1 := by
    intro s hs
    have := (hP.cone s hs).1
    rw [hform s hs] at this
    simp only [Prod.fst_add] at this
    simp only [Ψ]; linarith
  have hleast : IsLeast ((fun s => (M s).1 - (Ψ n f ρ s).1) '' Icc 0 h) (P 0).1 := by
    refine ⟨⟨s₀, hs₀, ?_⟩, by rintro _ ⟨s, hs, rfl⟩; exact low s hs⟩
    have := hform s₀ hs₀
    rw [this] at htouch
    simp only [Prod.fst_add] at htouch
    simp only [Ψ]; linarith
  intro t ht
  rw [hleast.csInf_eq, hform t ht]
  simp only [Prod.fst_add, Ψ]; ring

/-- The same in the second coordinate. -/
theorem formula_snd (hP : IsCostate n c h r v M f P ρ) (hh : 0 ≤ h) {s₀ : ℝ}
    (hs₀ : s₀ ∈ Icc 0 h) (htouch : (P s₀).2 = (M s₀).2) :
    ∀ t ∈ Icc 0 h,
      (P t).2 = (Ψ n f ρ t).2 + sInf ((fun s => (M s).2 - (Ψ n f ρ s).2) '' Icc 0 h) := by
  have hform := hP.integral_form hh
  have low : ∀ s ∈ Icc 0 h, (P 0).2 ≤ (M s).2 - (Ψ n f ρ s).2 := by
    intro s hs
    have := (hP.cone s hs).2.1
    rw [hform s hs] at this
    simp only [Prod.snd_add] at this
    simp only [Ψ]; linarith
  have hleast : IsLeast ((fun s => (M s).2 - (Ψ n f ρ s).2) '' Icc 0 h) (P 0).2 := by
    refine ⟨⟨s₀, hs₀, ?_⟩, by rintro _ ⟨s, hs, rfl⟩; exact low s hs⟩
    have := hform s₀ hs₀
    rw [this] at htouch
    simp only [Prod.snd_add] at htouch
    simp only [Ψ]; linarith
  intro t ht
  rw [hleast.csInf_eq, hform t ht]
  simp only [Prod.snd_add, Ψ]; ring

/-- A coordinate with positive rate touches. -/
theorem touch (hP : IsCostate n c h r v M f P ρ) {s : ℝ} (hs : s ∈ Icc 0 h) :
    (0 < (v s).1 → (P s).1 = (M s).1) ∧ (0 < (v s).2 → (P s).2 = (M s).2) := by
  obtain ⟨-, -, e1, e2⟩ := hP.cone s hs
  exact ⟨fun h1 => by linarith [(mul_eq_zero.1 e1).resolve_left h1.ne'],
    fun h2 => by linarith [(mul_eq_zero.1 e2).resolve_left h2.ne']⟩

/-- In a coordinate frozen throughout, a constant shift keeps a costate exactly when it stays
below every `M₁ - P₁`. -/
theorem shift_frozen_iff (hP : IsCostate n c h r v M f P ρ) (hfrozen : ∀ t ∈ Icc 0 h, (v t).1 = 0)
    (δ : ℝ) : IsCostate n c h r v M f (fun t => P t + (δ, 0)) ρ ↔
      ∀ t ∈ Icc 0 h, δ ≤ (M t).1 - (P t).1 := by
  constructor
  · intro hQ t ht
    have := (hQ.cone t ht).1
    simp only [Prod.fst_add] at this; linarith
  · intro H
    refine ⟨?_, ?_, hP.nonneg, hP.integrable, hP.support, fun t ht => ?_⟩
    · obtain ⟨L, hL⟩ := hP.lipschitz
      exact ⟨L, fun s hs t ht => by rw [add_sub_add_right_eq_sub]; exact hL s hs t ht⟩
    · filter_upwards [hP.euler] with t he ht using (he ht).add_const _
    · obtain ⟨-, c2, -, e2⟩ := hP.cone t ht
      refine ⟨?_, ?_, ?_, ?_⟩
      · simp only [Prod.fst_add]; linarith [H t ht]
      · simpa using c2
      · rw [hfrozen t ht, zero_mul]
      · simpa using e2

end IsCostate

/-- Near an interior contact with a non-axis face both rates stay positive. -/
theorem eventually_rates_pos_of_contact {p : ℕ} {n : Fin p → Coord} {c : Fin p → ℝ} {h : ℝ}
    {r v : ℝ → Coord} (hr_deriv : ∀ t ∈ Ioo 0 h, HasDerivAt r (v t) t)
    (hr_mem : ∀ t ∈ Icc 0 h, r t ∈ polygon n c) (hv_cont : ContinuousOn v (Icc 0 h))
    (hv_cone : ∀ t ∈ Icc 0 h, 0 ≤ (v t).1 ∧ 0 ≤ (v t).2) (hv_ne : ∀ t ∈ Ioo 0 h, v t ≠ 0)
    {t : ℝ} (ht : t ∈ contact n c h r) : ∀ᶠ s in 𝓝 t, 0 < (v s).1 ∧ 0 < (v s).2 := by
  obtain ⟨htI, j, hj, hc⟩ := ht
  have htan := tangent_of_isLocalMax (hr_deriv t htI)
    (isLocalMax_of_contact htI (fun s hs => hr_mem s hs j) hc)
  obtain ⟨-, h1, h2⟩ := rates_pos_of_contact hj (hv_cone t (Ioo_subset_Icc_self htI))
    (hv_ne t htI) htan
  have hcont : ContinuousAt v t := hv_cont.continuousAt (Icc_mem_nhds htI.1 htI.2)
  exact (continuousAt_const.eventually_lt hcont.fst h1).and
    (continuousAt_const.eventually_lt hcont.snd h2)

open Classical in
/-- Under the contact geometry of `canonical_costate` (derivative `v` of `r`, `r` in the
polygon, `v` continuous, nonnegative and nonzero inside), with zero axis densities the normal
force is `M' - f` at contacts and zero elsewhere, almost everywhere on `(0, h)`. -/
theorem force_determined {p : ℕ} {n : Fin p → Coord} {c : Fin p → ℝ} {h : ℝ}
    {r v M f P : ℝ → Coord} {ρ : Fin p → ℝ → ℝ}
    (hr_deriv : ∀ t ∈ Ioo 0 h, HasDerivAt r (v t) t)
    (hr_mem : ∀ t ∈ Icc 0 h, r t ∈ polygon n c) (hv_cont : ContinuousOn v (Icc 0 h))
    (hv_cone : ∀ t ∈ Icc 0 h, 0 ≤ (v t).1 ∧ 0 ≤ (v t).2) (hv_ne : ∀ t ∈ Ioo 0 h, v t ≠ 0)
    (hP : IsCostate n c h r v M f P ρ) (haxis : ∀ j, Axis (n j) → ∀ t, ρ j t = 0) :
    ∀ᵐ t, t ∈ Ioo 0 h →
      force n ρ t = if t ∈ contact n c h r then deriv M t - f t else 0 := by
  filter_upwards [hP.euler] with t he ht
  by_cases hc : t ∈ contact n c h r
  · rw [if_pos hc]
    have hPM : M =ᶠ[𝓝 t] P := by
      filter_upwards [eventually_rates_pos_of_contact hr_deriv hr_mem hv_cont hv_cone hv_ne hc,
        Icc_mem_nhds ht.1 ht.2] with s hs hsI
      exact (cone_eq_of_pos (hP.cone s hsI) hs.1 hs.2).symm
    rw [((he ht).congr_of_eventuallyEq hPM).deriv]; abel
  · rw [if_neg hc]
    refine Finset.sum_eq_zero fun j _ => ?_
    by_cases hj : Axis (n j)
    · rw [haxis j hj t, zero_smul]
    · have hlt : dot (n j) (r t) < c j :=
        lt_of_le_of_ne (hr_mem t (Ioo_subset_Icc_self ht) j) fun he' => hc ⟨ht, j, hj, he'⟩
      have : ρ j t = 0 := by
        by_contra hρ; exact absurd (hP.support j t ht hρ) (ne_of_lt hlt)
      rw [this, zero_smul]

/-- Under the same contact geometry and `0 ≤ h`, two costates with zero axis densities differ on
`[0, h]` by a constant vector, which vanishes in every coordinate that moves somewhere. -/
theorem IsCostate.unique {p : ℕ} {n : Fin p → Coord} {c : Fin p → ℝ} {h : ℝ}
    {r v M f P Q : ℝ → Coord} {ρ σ : Fin p → ℝ → ℝ} (hh : 0 ≤ h)
    (hr_deriv : ∀ t ∈ Ioo 0 h, HasDerivAt r (v t) t)
    (hr_mem : ∀ t ∈ Icc 0 h, r t ∈ polygon n c) (hv_cont : ContinuousOn v (Icc 0 h))
    (hv_cone : ∀ t ∈ Icc 0 h, 0 ≤ (v t).1 ∧ 0 ≤ (v t).2) (hv_ne : ∀ t ∈ Ioo 0 h, v t ≠ 0)
    (hP : IsCostate n c h r v M f P ρ) (hPax : ∀ j, Axis (n j) → ∀ t, ρ j t = 0)
    (hQ : IsCostate n c h r v M f Q σ) (hQax : ∀ j, Axis (n j) → ∀ t, σ j t = 0) :
    ∃ κ : Coord, (∀ t ∈ Icc 0 h, Q t = P t + κ) ∧
      (∀ s ∈ Icc 0 h, 0 < (v s).1 → κ.1 = 0) ∧ (∀ s ∈ Icc 0 h, 0 < (v s).2 → κ.2 = 0) := by
  have hD : AbsolutelyContinuousOnInterval (fun t => Q t - P t) 0 h := (hQ.ac hh).sub (hP.ac hh)
  have hP' := force_determined hr_deriv hr_mem hv_cont hv_cone hv_ne hP hPax
  have hQ' := force_determined hr_deriv hr_mem hv_cont hv_cone hv_ne hQ hQax
  have h0 : ∀ᵐ s : ℝ ∂volume, s ≠ 0 := by simp [ae_iff, measure_singleton]
  have hne : ∀ᵐ s : ℝ ∂volume, s ≠ h := by simp [ae_iff, measure_singleton]
  have hzero : ∀ᵐ t, t ∈ uIcc 0 h → HasDerivAt (fun t => Q t - P t) 0 t := by
    filter_upwards [hP.euler, hQ.euler, hP', hQ', h0, hne] with t e1 e2 f1 f2 n0 nh ht
    rw [uIcc_of_le hh] at ht
    have htI : t ∈ Ioo 0 h := ⟨lt_of_le_of_ne ht.1 n0.symm, lt_of_le_of_ne ht.2 nh⟩
    have := (e2 htI).sub (e1 htI)
    rwa [f1 htI, f2 htI, sub_self] at this
  obtain ⟨κ, hκ⟩ := hD.const_of_ae_hasDerivAt_zero hzero
  have hQP : ∀ t ∈ Icc 0 h, Q t = P t + κ := fun t ht => by
    have := hκ t (by rwa [uIcc_of_le hh])
    rw [← this]; abel
  refine ⟨κ, hQP, fun s hs h1 => ?_, fun s hs h2 => ?_⟩
  · have a := (hP.touch hs).1 h1
    have b := (hQ.touch hs).1 h1
    rw [hQP s hs] at b
    simp only [Prod.fst_add] at b; linarith
  · have a := (hP.touch hs).2 h2
    have b := (hQ.touch hs).2 h2
    rw [hQP s hs] at b
    simp only [Prod.snd_add] at b; linarith

/-- **Canonical formula and uniqueness.** Under the premises of `canonical_costate`, its system
is a costate with zero axis densities, `P i = Ψ i + inf (M i - Ψ i)` over `[0, h]` in both
coordinates, and every costate with zero axis densities is `P` plus a constant vector that
vanishes in each coordinate moving somewhere. -/
theorem canonical_unique {p : ℕ} (n : Fin p → Coord) (c : Fin p → ℝ) {h B F Mmax : ℝ}
    (r v M f : ℝ → Coord) (hh : 0 < h)
    (hslater : ∃ x₀, ∀ j, ¬ Axis (n j) → dot (n j) x₀ < c j)
    (hsimple : ∀ j k, j ≠ k → ¬ Axis (n j) → ¬ Axis (n k) →
      (n j).1 * (n k).2 = (n j).2 * (n k).1 → dot (n j) (n k) < 0)
    (hr_cont : ContinuousOn r (Icc 0 h)) (hr_deriv : ∀ t ∈ Ioo 0 h, HasDerivAt r (v t) t)
    (hr_mem : ∀ t ∈ Icc 0 h, r t ∈ polygon n c)
    (hv_cont : ContinuousOn v (Icc 0 h)) (hv_cone : ∀ t ∈ Icc 0 h, 0 ≤ (v t).1 ∧ 0 ≤ (v t).2)
    (hv_ne : ∀ t ∈ Ioo 0 h, v t ≠ 0)
    (hM_lip : ∀ s ∈ Icc 0 h, ∀ t ∈ Icc 0 h, len (M t - M s) ≤ B * |t - s|)
    (hM_bound : ∀ t ∈ Icc 0 h, |(M t).1| ≤ Mmax ∧ |(M t).2| ≤ Mmax)
    (hf_cont : ContinuousOn f (Icc 0 h)) (hf_bound : ∀ t ∈ Icc 0 h, len (f t) ≤ F)
    (hFB : F ≤ B)
    (htransfer : ∀ I ⊆ Ioo 0 h, IsOpen I → I.OrdConnected →
      (∀ t ∈ I, ∀ j, ¬ Axis (n j) → dot (n j) (r t) < c j) → ∀ t₀ ∈ I,
        Transfer I (fun t => (M t).1 - (primitive f t₀ t).1) (fun t => (v t).1) ∧
        Transfer I (fun t => (M t).2 - (primitive f t₀ t).2) (fun t => (v t).2))
    (hresidual : ∀ U ⊆ Ioo 0 h, IsOpen U → ∀ γ > 0, (∀ t ∈ U, γ ≤ (v t).1 ∧ γ ≤ (v t).2) →
      ∀ᵐ t, t ∈ U → deriv M t - f t ∈ normalCone (polygon n c) (r t))
    (hI3 : FaceFreeCostate) :
    ∃ P : ℝ → Coord, IsCostate n c h r v M f P (density n c h r M f) ∧
      (∀ j, Axis (n j) → ∀ t, density n c h r M f j t = 0) ∧
      (∀ t ∈ Icc 0 h, (P t).1 = (IsCostate.Ψ n f (density n c h r M f) t).1 +
        sInf ((fun s => (M s).1 - (IsCostate.Ψ n f (density n c h r M f) s).1) '' Icc 0 h)) ∧
      (∀ t ∈ Icc 0 h, (P t).2 = (IsCostate.Ψ n f (density n c h r M f) t).2 +
        sInf ((fun s => (M s).2 - (IsCostate.Ψ n f (density n c h r M f) s).2) '' Icc 0 h)) ∧
      ∀ Q σ, IsCostate n c h r v M f Q σ → (∀ j, Axis (n j) → ∀ t, σ j t = 0) →
        ∃ κ : Coord, (∀ t ∈ Icc 0 h, Q t = P t + κ) ∧
          (∀ s ∈ Icc 0 h, 0 < (v s).1 → κ.1 = 0) ∧ (∀ s ∈ Icc 0 h, 0 < (v s).2 → κ.2 = 0) := by
  obtain ⟨P, hlip, heul, hcone, -, hsupp, hax, hnn, hint, ⟨s₁, hs₁, ht₁⟩, ⟨s₂, hs₂, ht₂⟩⟩ :=
    canonical_costate n c r v M f hh hslater
    hsimple hr_cont hr_deriv hr_mem hv_cont hv_cone hv_ne hM_lip hM_bound hf_cont hf_bound hFB
    htransfer hresidual hI3
  have hP : IsCostate n c h r v M f P (density n c h r M f) := by
    exact ⟨⟨B, hlip⟩, heul, fun j => (hnn j).mono fun t ht _ => ht.1, hint,
      fun j t _ hρ => (hsupp j t hρ).2, hcone⟩
  exact ⟨P, hP, hax, hP.formula_fst hh.le hs₁ ht₁, hP.formula_snd hh.le hs₂ ht₂, fun Q σ hQ hQax =>
    IsCostate.unique hh.le hr_deriv hr_mem hv_cont hv_cone hv_ne hP hax hQ hQax⟩

end

end Navier.HangingFaceFluxSource.RT0Episode.ActionLedger.Costate

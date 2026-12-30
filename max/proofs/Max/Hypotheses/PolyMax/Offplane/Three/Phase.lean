import Mathlib.Analysis.SpecialFunctions.Complex.Log
import Mathlib.Analysis.Calculus.LocalExtr.Rolle
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.Calculus.Deriv.Shift

/-! # Phases: a logarithm, crossings of the multiples of π, Rolle on a circle

Four generic lemmas.

`Phase.log`: let K be a compact set of a real normed space, star-shaped about a point c of K,
and g a complex function, continuous on K and nonzero at every point of K. Then g has a
continuous logarithm on K: a function L, continuous on K, with exp (L x) = g x on K.

`Phase.count`: let E be a continuous real function on ℝ with E (ψ + 2π) = E ψ + kπ for all ψ,
k a natural number, that crosses the multiples of π only upwards: whenever E ψ = nπ for an
integer n, E is above nπ at all points close to ψ on its right and below nπ at all points
close to ψ on its left. Then every half-open period [a, a + 2π) holds at most k points ψ
where E ψ is an integer multiple of π.

`Phase.up`: the crossing hypothesis of `Phase.count` at a point ψ with E ψ = nπ. It holds when
E is continuous at ψ, f has derivative f' at ψ, f = -(R sin E) near ψ with R positive near ψ,
and f' cos (E ψ) < 0.

`Phase.rolle`: let φ be differentiable on ℝ, with derivative φ', and 2π-periodic. In every
half-open period [a, a + 2π), the number of zeros of φ plus the number of common zeros of φ
and φ' is at most the number of zeros of φ'. Counts are in ℕ∞, so infinite sets are allowed.

Proofs. `log`: let m be the least value of |g| on K and δ such that points of K closer than δ
have values closer than m. With N large, the points x_j = c + (j / N) (x - c) of K are
closer than δ, so the quotients g (x_{j+1}) / g (x_j) lie in the slit plane, and
L x = log (g c) + Σ log (g (x_{j+1}) / g (x_j)) telescopes. `count`: a level nπ is met at
most once. Otherwise take a point t₁ after a hit x with E t₁ > nπ, and the least hit z after
t₁; just before z, E is below nπ, so the intermediate value theorem gives a hit between t₁
and z. Hence E is below nπ before a hit at level nπ and above it after, so the levels met in
[a, a + 2π) lie in [E a, E a + kπ), which holds k multiples of π. `rolle`: for a finite set
S of zeros of φ in the period, Rolle's theorem gives, after each point s of S, a zero of φ'
before the next point of S or of S + 2π. Reduced into the period, these zeros are distinct
and outside S. A bound for every finite S shows that the zeros of φ are finite when those of
φ' are.
-/

namespace Max.Hypotheses.PolyMax.Offplane.Phase

open Set Filter Topology
open scoped Real

set_option autoImplicit false

/-- A continuous nowhere zero function on a compact star-shaped set has a continuous
logarithm there. -/
theorem log {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {K : Set E} {c : E}
    {g : E → ℂ} (compact : IsCompact K) (star : StarConvex ℝ c K) (cK : c ∈ K)
    (cont : ContinuousOn g K) (ne : ∀ x ∈ K, g x ≠ 0) :
    ∃ L : E → ℂ, ContinuousOn L K ∧ ∀ x ∈ K, Complex.exp (L x) = g x := by
  obtain ⟨x₀, hx₀, hmin⟩ := compact.exists_isMinOn ⟨c, cK⟩ cont.norm
  have mpos : 0 < ‖g x₀‖ := norm_pos_iff.2 (ne x₀ hx₀)
  obtain ⟨δ, δpos, hδ⟩ := Metric.uniformContinuousOn_iff.1
    (compact.uniformContinuousOn_of_continuous cont) _ mpos
  obtain ⟨R, hR⟩ := compact.isBounded.subset_closedBall c
  obtain ⟨N, hN⟩ := exists_nat_gt (max (R / δ) 0)
  have Npos : (0 : ℝ) < N := lt_of_le_of_lt (le_max_right _ _) hN
  set p : ℕ → E → E := fun k x => c + ((k : ℝ) / N) • (x - c)
  have pK : ∀ x ∈ K, ∀ k ≤ N, p k x ∈ K := fun x hx k hk =>
    star.add_smul_sub_mem hx (by positivity)
      (div_le_one_of_le₀ (by exact_mod_cast hk) Npos.le)
  have pc : ∀ k, Continuous (p k) := fun k => by fun_prop
  have pd : ∀ x ∈ K, ∀ k, dist (p (k + 1) x) (p k x) < δ := by
    intro x hx k
    have h : p (k + 1) x - p k x = (1 / (N : ℝ)) • (x - c) := by
      simp only [p]
      rw [add_sub_add_left_eq_sub, ← sub_smul]
      congr 1
      push_cast
      ring
    rw [dist_eq_norm, h, norm_smul, ← dist_eq_norm]
    have hxc : dist x c ≤ R := hR hx
    have hR' : R / δ < N := lt_of_le_of_lt (le_max_left _ _) hN
    rw [Real.norm_eq_abs, abs_of_pos (by positivity)]
    rw [div_lt_iff₀ δpos] at hR'
    rw [one_div, inv_mul_lt_iff₀ Npos]
    nlinarith
  set q : ℕ → E → ℂ := fun k x => g (p (k + 1) x) / g (p k x)
  have qs : ∀ x ∈ K, ∀ k < N, q k x ∈ Complex.slitPlane := by
    intro x hx k hk
    have h0 := ne _ (pK x hx k hk.le)
    have h : q k x = 1 + (g (p (k + 1) x) - g (p k x)) / g (p k x) := by
      simp only [q]
      field_simp
      ring
    rw [h]
    apply Complex.mem_slitPlane_of_norm_lt_one
    rw [norm_div, div_lt_one (norm_pos_iff.2 h0), ← dist_eq_norm]
    exact (hδ _ (pK x hx _ hk) _ (pK x hx _ hk.le) (pd x hx k)).trans_le
      (hmin (pK x hx k hk.le))
  refine ⟨fun x => Complex.log (g c) + ∑ k ∈ Finset.range N, Complex.log (q k x), ?_, ?_⟩
  · refine continuousOn_const.add (continuousOn_finsetSum _ fun k hk => ?_)
    have hk' := Finset.mem_range.1 hk
    refine ContinuousOn.clog ?_ fun x hx => qs x hx k hk'
    refine ContinuousOn.div ?_ ?_ fun x hx => ne _ (pK x hx k hk'.le)
    · exact cont.comp (pc (k + 1)).continuousOn fun x hx => pK x hx (k + 1) hk'
    · exact cont.comp (pc k).continuousOn fun x hx => pK x hx k hk'.le
  · intro x hx
    rw [Complex.exp_add, Complex.exp_sum, Complex.exp_log (ne c cK)]
    rw [Finset.prod_congr rfl fun k hk =>
      Complex.exp_log (Complex.slitPlane_ne_zero (qs x hx k (Finset.mem_range.1 hk)))]
    have tele : ∀ n ≤ N, g c * ∏ k ∈ Finset.range n, q k x = g (p n x) := by
      intro n
      induction n with
      | zero => intro _; simp [p]
      | succ n ih =>
        intro hn
        rw [Finset.prod_range_succ, ← mul_assoc, ih (by omega)]
        simp only [q]
        field_simp [ne _ (pK x hx n (by omega))]
    rw [tele N le_rfl]
    simp [p, Npos.ne']

/-- Under the hypotheses of `count`, a level nπ is met at most once. -/
private lemma once {E : ℝ → ℝ} (cont : Continuous E)
    (up : ∀ ψ (n : ℤ), E ψ = n * π →
      (∀ᶠ t in 𝓝[>] ψ, n * π < E t) ∧ ∀ᶠ t in 𝓝[<] ψ, E t < n * π)
    {n : ℤ} {x y : ℝ} (hx : E x = n * π) (hy : E y = n * π) (hxy : x < y) : False := by
  obtain ⟨t₁, h₁, ht₁⟩ := ((up x n hx).1.and (Ioo_mem_nhdsGT hxy)).exists
  obtain ⟨z, ⟨⟨hz₁, hz₂⟩, hz : E z = n * π⟩, hmin⟩ :=
    (isCompact_Icc.inter_right (isClosed_singleton.preimage cont)).exists_isLeast
      (⟨y, ⟨ht₁.2.le, le_rfl⟩, hy⟩ : (Icc t₁ y ∩ E ⁻¹' {(n : ℝ) * π}).Nonempty)
  have hz₁' : t₁ < z := lt_of_le_of_ne hz₁ fun h => by rw [h] at h₁; linarith
  obtain ⟨t₂, h₂, ht₂⟩ := ((up z n hz).2.and (Ioo_mem_nhdsLT hz₁')).exists
  obtain ⟨w, hw, hw'⟩ := intermediate_value_Icc' ht₂.1.le cont.continuousOn
    ⟨h₂.le, h₁.le⟩
  have := hmin ⟨⟨hw.1, by linarith [hw.2, ht₂.2]⟩, hw'⟩
  linarith [hw.2, ht₂.2]

/-- Under the hypotheses of `count`, E is below a level nπ before the point where it meets
it. -/
private lemma below {E : ℝ → ℝ} (cont : Continuous E)
    (up : ∀ ψ (n : ℤ), E ψ = n * π →
      (∀ᶠ t in 𝓝[>] ψ, n * π < E t) ∧ ∀ᶠ t in 𝓝[<] ψ, E t < n * π)
    {n : ℤ} {x ψ : ℝ} (hψ : E ψ = n * π) (hx : x < ψ) : E x < n * π := by
  rcases lt_trichotomy (E x) (n * π) with h | h | h
  · exact h
  · exact (once cont up h hψ hx).elim
  · obtain ⟨t, h₁, ht⟩ := ((up ψ n hψ).2.and (Ioo_mem_nhdsLT hx)).exists
    obtain ⟨w, hw, hw'⟩ := intermediate_value_Icc' ht.1.le cont.continuousOn ⟨h₁.le, h.le⟩
    exact (once cont up hw' hψ (by linarith [hw.2, ht.2])).elim

/-- Under the hypotheses of `count`, E is above a level nπ after the point where it meets
it. -/
private lemma above {E : ℝ → ℝ} (cont : Continuous E)
    (up : ∀ ψ (n : ℤ), E ψ = n * π →
      (∀ᶠ t in 𝓝[>] ψ, n * π < E t) ∧ ∀ᶠ t in 𝓝[<] ψ, E t < n * π)
    {n : ℤ} {x ψ : ℝ} (hψ : E ψ = n * π) (hx : ψ < x) : n * π < E x := by
  rcases lt_trichotomy (E x) (n * π) with h | h | h
  · obtain ⟨t, h₁, ht⟩ := ((up ψ n hψ).1.and (Ioo_mem_nhdsGT hx)).exists
    obtain ⟨w, hw, hw'⟩ := intermediate_value_Icc' ht.2.le cont.continuousOn ⟨h.le, h₁.le⟩
    exact (once cont up hψ hw' (by linarith [hw.1, ht.1])).elim
  · exact (once cont up hψ h hx).elim
  · exact h

/-- A continuous E with E (ψ + 2π) = E ψ + kπ that crosses each multiple of π upwards
meets the multiples of π at most k times in a half-open period. -/
theorem count {E : ℝ → ℝ} {k : ℕ} (cont : Continuous E)
    (step : ∀ ψ, E (ψ + 2 * π) = E ψ + k * π)
    (up : ∀ ψ (n : ℤ), E ψ = n * π →
      (∀ᶠ t in 𝓝[>] ψ, n * π < E t) ∧ ∀ᶠ t in 𝓝[<] ψ, E t < n * π) (a : ℝ) :
    {ψ | ψ ∈ Ico a (a + 2 * π) ∧ ∃ n : ℤ, E ψ = n * π}.encard ≤ k := by
  set m := ⌈E a / π⌉
  have maps : MapsTo E {ψ | ψ ∈ Ico a (a + 2 * π) ∧ ∃ n : ℤ, E ψ = n * π}
      ((fun n : ℤ => (n : ℝ) * π) '' (Finset.Ico m (m + k) : Set ℤ)) := by
    rintro ψ ⟨⟨h₁, h₂⟩, n, hn⟩
    refine ⟨n, ?_, hn.symm⟩
    have lo : E a ≤ n * π := by
      rcases h₁.lt_or_eq with h | h
      · exact (below cont up hn h).le
      · rw [h, hn]
    have hi : n * π < E a + k * π := by
      rw [← step]; exact above cont up hn h₂
    rw [Finset.coe_Ico, mem_Ico]
    constructor
    · exact Int.ceil_le.2 ((div_le_iff₀ Real.pi_pos).2 lo)
    · have h : (n : ℝ) - k < E a / π := (lt_div_iff₀ Real.pi_pos).2 (by linarith)
      have h' : (n : ℝ) < m + k := by linarith [Int.le_ceil (E a / π)]
      exact_mod_cast h'
  have inj : InjOn E {ψ | ψ ∈ Ico a (a + 2 * π) ∧ ∃ n : ℤ, E ψ = n * π} := by
    rintro x ⟨-, n, hn⟩ y ⟨-, -, -⟩ h
    rcases lt_trichotomy x y with hxy | hxy | hxy
    · exact (once cont up hn (h ▸ hn) hxy).elim
    · exact hxy
    · exact (once cont up (h ▸ hn) hn hxy).elim
  calc _ ≤ _ := encard_le_encard_of_injOn maps inj
    _ ≤ _ := encard_image_le _ _
    _ = k := by rw [encard_coe_eq_coe_finsetCard, Int.card_Ico]; simp

/-- If E ψ = nπ, E is continuous at ψ, f = -(R sin E) near ψ with R > 0 near ψ, and f has a
derivative f' at ψ with f' cos (E ψ) < 0, then E crosses nπ upwards at ψ. -/
theorem up {f R E : ℝ → ℝ} {ψ f' : ℝ} {n : ℤ} (cont : ContinuousAt E ψ) (hE : E ψ = n * π)
    (hf : HasDerivAt f f' ψ) (pos : ∀ᶠ t in 𝓝 ψ, 0 < R t)
    (eq : ∀ᶠ t in 𝓝 ψ, f t = -(R t * Real.sin (E t))) (neg : f' * Real.cos (E ψ) < 0) :
    (∀ᶠ t in 𝓝[>] ψ, n * π < E t) ∧ ∀ᶠ t in 𝓝[<] ψ, E t < n * π := by
  have f0 : f ψ = 0 := by rw [eq.self_of_nhds, hE, Real.sin_int_mul_pi]; simp
  have key : ∀ t, Real.sin (E t - n * π) = Real.cos (E ψ) * Real.sin (E t) := by
    intro t
    rw [Real.sin_sub_int_mul_pi, hE, Real.cos_int_mul_pi]
  have near : ∀ᶠ t in 𝓝 ψ, |E t - n * π| < π := by
    have h : Tendsto (fun t => E t - n * π) (𝓝 ψ) (𝓝 0) := by
      simpa [hE] using cont.sub_const (n * π)
    filter_upwards [h (Metric.ball_mem_nhds 0 Real.pi_pos)] with t ht
    simpa [Real.dist_eq] using ht
  have ev : ∀ᶠ t in 𝓝[≠] ψ, slope f ψ t * Real.cos (E ψ) < 0 :=
    ((hasDerivAt_iff_tendsto_slope.1 hf).mul_const _).eventually (gt_mem_nhds neg)
  have side : ∀ s : Set ℝ, s ⊆ {ψ}ᶜ → ∀ᶠ t in 𝓝[s] ψ,
      slope f ψ t * Real.cos (E ψ) < 0 ∧ 0 < R t ∧ f t = -(R t * Real.sin (E t)) ∧
        |E t - n * π| < π := fun s hs =>
    (ev.filter_mono (nhdsWithin_mono _ hs)).and
      ((pos.filter_mono nhdsWithin_le_nhds).and ((eq.filter_mono nhdsWithin_le_nhds).and
        (near.filter_mono nhdsWithin_le_nhds)))
  constructor
  · filter_upwards [side _ fun t ht => ne_of_gt ht, self_mem_nhdsWithin]
      with t ⟨h1, h2, h3, h4⟩ (h5 : ψ < t)
    rw [slope_def_field, f0, h3, sub_zero, div_mul_eq_mul_div, div_neg_iff] at h1
    have h6 : 0 < Real.sin (E t - n * π) := by
      rw [key]
      rcases h1 with h1 | h1 <;> nlinarith
    by_contra h7
    have := Real.sin_nonpos_of_nonpos_of_neg_pi_le (x := E t - n * π) (by linarith)
      (by linarith [(abs_lt.1 h4).1])
    linarith
  · filter_upwards [side _ fun t ht => ne_of_lt ht, self_mem_nhdsWithin]
      with t ⟨h1, h2, h3, h4⟩ (h5 : t < ψ)
    rw [slope_def_field, f0, h3, sub_zero, div_mul_eq_mul_div, div_neg_iff] at h1
    have h6 : Real.sin (E t - n * π) < 0 := by
      rw [key]
      rcases h1 with h1 | h1 <;> nlinarith
    by_contra h7
    have := Real.sin_nonneg_of_nonneg_of_le_pi (x := E t - n * π) (by linarith)
      (by linarith [(abs_lt.1 h4).2])
    linarith

/-- For a differentiable 2π-periodic φ, in a half-open period, the zeros of φ plus the common
zeros of φ and φ' number at most the zeros of φ'. -/
theorem rolle {φ φ' : ℝ → ℝ} (hd : ∀ ψ, HasDerivAt φ (φ' ψ) ψ)
    (per : ∀ ψ, φ (ψ + 2 * π) = φ ψ) (a : ℝ) :
    {ψ | ψ ∈ Ico a (a + 2 * π) ∧ φ ψ = 0}.encard +
        {ψ | ψ ∈ Ico a (a + 2 * π) ∧ φ ψ = 0 ∧ φ' ψ = 0}.encard ≤
      {ψ | ψ ∈ Ico a (a + 2 * π) ∧ φ' ψ = 0}.encard := by
  set Z := {ψ | ψ ∈ Ico a (a + 2 * π) ∧ φ ψ = 0}
  set W := {ψ | ψ ∈ Ico a (a + 2 * π) ∧ φ' ψ = 0}
  have per' : ∀ ψ, φ' (ψ + 2 * π) = φ' ψ := by
    intro ψ
    have h := (hd (ψ + 2 * π)).comp_add_const ψ (2 * π)
    rw [show (fun x => φ (x + 2 * π)) = φ from funext per] at h
    exact h.unique (hd ψ)
  have cont : Continuous φ := continuous_iff_continuousAt.2 fun x => (hd x).continuousAt
  have key : ∀ S : Finset ℝ, (S : Set ℝ) ⊆ Z →
      (S : Set ℝ).encard + ((S : Set ℝ) ∩ W).encard ≤ W.encard := by
    intro S hS
    have hr : ∀ s ∈ S, ∃ r, s < r ∧ φ' r = 0 ∧
        ∀ p, (p ∈ S ∨ p - 2 * π ∈ S) → s < p → r < p := by
      intro s hs
      set P := (S ∪ S.image (· + 2 * π)).filter (s < ·)
      have mem : ∀ p, p ∈ P ↔ (p ∈ S ∨ p - 2 * π ∈ S) ∧ s < p := by
        intro p
        simp only [P, Finset.mem_filter, Finset.mem_union, Finset.mem_image]
        constructor
        · rintro ⟨h | ⟨t, ht, rfl⟩, h'⟩
          · exact ⟨Or.inl h, h'⟩
          · exact ⟨Or.inr (by simpa using ht), h'⟩
        · rintro ⟨h | h, h'⟩
          · exact ⟨Or.inl h, h'⟩
          · exact ⟨Or.inr ⟨_, h, by ring⟩, h'⟩
      have hP : P.Nonempty :=
        ⟨s + 2 * π, (mem _).2 ⟨Or.inr (by simpa using hs), by linarith [Real.pi_pos]⟩⟩
      obtain ⟨hq, hsq⟩ := (mem _).1 (P.min'_mem hP)
      have hφq : φ (P.min' hP) = 0 := by
        rcases hq with h | h
        · exact (hS h).2
        · have e := per (P.min' hP - 2 * π)
          rw [sub_add_cancel] at e
          rw [e]; exact (hS h).2
      obtain ⟨r, hr, hr'⟩ := exists_hasDerivAt_eq_zero hsq cont.continuousOn
        (by rw [(hS hs).2, hφq]) fun x _ => hd x
      exact ⟨r, hr.1, hr', fun p hp hsp => hr.2.trans_le (P.min'_le p ((mem p).2 ⟨hp, hsp⟩))⟩
    choose! ρ hρ using hr
    set σ : ℝ → ℝ := fun s => if ρ s < a + 2 * π then ρ s else ρ s - 2 * π
    have maps : MapsTo σ S (W \ S) := by
      intro s hs
      obtain ⟨h₁, h₂, h₃⟩ := hρ s hs
      obtain ⟨⟨hs₁, hs₂⟩, -⟩ := hS hs
      have h₄ := h₃ (s + 2 * π) (Or.inr (by simpa using hs)) (by linarith [Real.pi_pos])
      simp only [σ]
      split_ifs with h
      · refine ⟨⟨⟨by linarith, h⟩, h₂⟩, fun h' => ?_⟩
        exact lt_irrefl _ (h₃ _ (Or.inl h') h₁)
      · refine ⟨⟨⟨by linarith, by linarith⟩, by rw [← per', sub_add_cancel, h₂]⟩, fun h' => ?_⟩
        exact lt_irrefl _ (h₃ _ (Or.inr h') h₁)
    have lt : ∀ s₁ ∈ S, ∀ s₂ ∈ S, s₁ < s₂ → σ s₁ ≠ σ s₂ := by
      intro s₁ hs₁ s₂ hs₂ h
      have e₁ := (hρ s₂ hs₂).1
      have e₂ := (hρ s₁ hs₁).2.2 s₂ (Or.inl hs₂) h
      have e₃ := (hρ s₂ hs₂).2.2 (s₁ + 2 * π) (Or.inr (by simpa using hs₁))
        (by linarith [(hS hs₂).1.2, (hS hs₁).1.1])
      have e₄ := (hρ s₁ hs₁).1
      simp only [σ]
      split_ifs <;> intro h' <;> linarith
    have inj : InjOn σ S := by
      intro s₁ hs₁ s₂ hs₂ h
      rcases lt_trichotomy s₁ s₂ with h' | h' | h'
      · exact (lt s₁ hs₁ s₂ hs₂ h' h).elim
      · exact h'
      · exact (lt s₂ hs₂ s₁ hs₁ h' h.symm).elim
    calc (S : Set ℝ).encard + ((S : Set ℝ) ∩ W).encard
        = (σ '' S).encard + (W ∩ S).encard := by rw [inj.encard_image, inter_comm]
      _ ≤ (W \ S).encard + (W ∩ S).encard :=
        add_le_add (encard_le_encard maps.image_subset) le_rfl
      _ = W.encard := encard_sdiff_add_encard_inter _ _
  by_cases hW : W.encard = ⊤
  · rw [hW]; exact le_top
  have hZ : Z.Finite := by
    by_contra hinf
    obtain ⟨S, hSZ, hcard⟩ := Set.Infinite.exists_subset_card_eq hinf (W.ncard + 1)
    have h := (le_self_add).trans (key S hSZ)
    rw [encard_coe_eq_coe_finsetCard, hcard, ← (encard_ne_top_iff.1 hW).cast_ncard_eq] at h
    norm_cast at h
    omega
  have h := key hZ.toFinset (by simp)
  rw [Finite.coe_toFinset] at h
  have e : {ψ | ψ ∈ Ico a (a + 2 * π) ∧ φ ψ = 0 ∧ φ' ψ = 0} = Z ∩ W := by
    ext ψ
    simp only [Z, W, mem_setOf_eq, mem_inter_iff]
    tauto
  rwa [e]

end Max.Hypotheses.PolyMax.Offplane.Phase

import Navier.HangingFaceFluxSource.RT0Episode.ActionLedger.Threshold.Cone
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Topology.MetricSpace.Lipschitz

/-! # Face-free costate (I3)

On a bounded open interval take a momentum `M` (continuous, bounded below), a force `f` bounded
by `B`, a primitive `Φ` of `f`, and rates `v ≥ 0` (continuous). If each coordinate satisfies the
cone transfer inequality for `Hᵢ = Mᵢ - Φᵢ` and `vᵢ`, then `P = Φ + k` is a costate:
`P' = f`, `Pᵢ ≤ Mᵢ`, `vᵢ (Pᵢ - Mᵢ) = 0`, `P` is `B`-Lipschitz in the norm of `f`, and `P` has
limits at both ends. No multiplier theorem is used. Norms on `ℝ × ℝ` are the product (max)
norm; `costate_euclidean_lipschitz` gives the Euclidean bound.
-/

open MeasureTheory Set Filter Topology

namespace Navier.HangingFaceFluxSource.RT0Episode.ActionLedger.Threshold

/-- A primitive of a force bounded by `B` on `Ioo a b` is `B`-Lipschitz there. -/
theorem primitive_lipschitz {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {a b B : ℝ}
    {Φ f : ℝ → E} (hf : ∀ t ∈ Ioo a b, ‖f t‖ ≤ B) (hΦ : ∀ t ∈ Ioo a b, HasDerivAt Φ (f t) t)
    {s t : ℝ} (hs : s ∈ Ioo a b) (ht : t ∈ Ioo a b) : ‖Φ s - Φ t‖ ≤ B * |s - t| := by
  have h := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
    (fun x hx => (hΦ x hx).hasDerivWithinAt) hf (convex_Ioo a b) ht hs
  simpa [Real.norm_eq_abs] using h

theorem hasDerivAt_fst_comp {Φ : ℝ → ℝ × ℝ} {p : ℝ × ℝ} {τ : ℝ} (h : HasDerivAt Φ p τ) :
    HasDerivAt (fun s => (Φ s).1) p.1 τ := by
  exact hasFDerivAt_fst.comp_hasDerivAt τ h

theorem hasDerivAt_snd_comp {Φ : ℝ → ℝ × ℝ} {p : ℝ × ℝ} {τ : ℝ} (h : HasDerivAt Φ p τ) :
    HasDerivAt (fun s => (Φ s).2) p.2 τ := by
  exact hasFDerivAt_snd.comp_hasDerivAt τ h

private theorem bddBelow_sub {a b C D : ℝ} {M φ : ℝ → ℝ} (hM : ∀ t ∈ Ioo a b, C ≤ M t)
    (hφ : ∀ t ∈ Ioo a b, φ t ≤ D) : BddBelow ((fun t => M t - φ t) '' Ioo a b) := by
  refine ⟨C - D, ?_⟩
  rintro _ ⟨t, ht, rfl⟩
  linarith [hM t ht, hφ t ht]

/-- I3: the face-free costate, by cone transfers in each coordinate. -/
theorem faceFree_costate {a b B C : ℝ} {M f v Φ : ℝ → ℝ × ℝ} (hab : a < b)
    (hM : ContinuousOn M (Ioo a b)) (hMlow : ∀ t ∈ Ioo a b, C ≤ (M t).1 ∧ C ≤ (M t).2)
    (hf : ∀ t ∈ Ioo a b, ‖f t‖ ≤ B) (hΦ : ∀ t ∈ Ioo a b, HasDerivAt Φ (f t) t)
    (hv : ContinuousOn v (Ioo a b)) (hv0 : ∀ t ∈ Ioo a b, 0 ≤ (v t).1 ∧ 0 ≤ (v t).2)
    (transfer₁ : ∀ α β, α < β → Icc α β ⊆ Ioo a b → ∀ z : ℝ → ℝ, ContinuousOn z (Icc α β) →
      (∀ t ∈ Icc α β, 0 ≤ z t) → ∫ t in α..β, z t = ∫ t in α..β, (v t).1 →
      0 ≤ ∫ t in α..β, ((M t).1 - (Φ t).1) * (z t - (v t).1))
    (transfer₂ : ∀ α β, α < β → Icc α β ⊆ Ioo a b → ∀ z : ℝ → ℝ, ContinuousOn z (Icc α β) →
      (∀ t ∈ Icc α β, 0 ≤ z t) → ∫ t in α..β, z t = ∫ t in α..β, (v t).2 →
      0 ≤ ∫ t in α..β, ((M t).2 - (Φ t).2) * (z t - (v t).2)) :
    ∃ P : ℝ → ℝ × ℝ, (∃ k : ℝ × ℝ, ∀ t, P t = Φ t + k) ∧
      (∀ t ∈ Ioo a b, HasDerivAt P (f t) t) ∧
      (∀ t ∈ Ioo a b, (P t).1 ≤ (M t).1 ∧ (P t).2 ≤ (M t).2) ∧
      (∀ t ∈ Ioo a b, (v t).1 * ((P t).1 - (M t).1) = 0 ∧ (v t).2 * ((P t).2 - (M t).2) = 0) ∧
      (∀ s ∈ Ioo a b, ∀ t ∈ Ioo a b, ‖P s - P t‖ ≤ B * |s - t|) ∧
      ∃ pa pb : ℝ × ℝ, Tendsto P (𝓝[>] a) (𝓝 pa) ∧ Tendsto P (𝓝[<] b) (𝓝 pb) := by
  have hI := isOpen_Ioo (a := a) (b := b)
  have hI' : (Ioo a b).OrdConnected := ordConnected_Ioo
  have hΦc : ContinuousOn Φ (Ioo a b) := fun t ht => (hΦ t ht).continuousAt.continuousWithinAt
  have mid : (a + b) / 2 ∈ Ioo a b := ⟨by linarith, by linarith⟩
  have lip := fun {s t : ℝ} (hs : s ∈ Ioo a b) (ht : t ∈ Ioo a b) =>
    primitive_lipschitz hf hΦ hs ht
  have hB : 0 ≤ B := (norm_nonneg _).trans (hf _ mid)
  have near : ∀ t ∈ Ioo a b, ‖Φ t - Φ ((a + b) / 2)‖ ≤ B * (b - a) := by
    intro t ht
    refine (lip ht mid).trans (mul_le_mul_of_nonneg_left ?_ hB)
    rw [abs_le]; constructor <;> linarith [ht.1, ht.2]
  have up₁ : ∀ t ∈ Ioo a b, (Φ t).1 ≤ (Φ ((a + b) / 2)).1 + B * (b - a) := by
    intro t ht
    have h : (Φ t).1 - (Φ ((a + b) / 2)).1 ≤ ‖Φ t - Φ ((a + b) / 2)‖ :=
      (le_abs_self _).trans (by rw [← Real.norm_eq_abs, ← Prod.fst_sub]; exact norm_fst_le _)
    linarith [near t ht]
  have up₂ : ∀ t ∈ Ioo a b, (Φ t).2 ≤ (Φ ((a + b) / 2)).2 + B * (b - a) := by
    intro t ht
    have h : (Φ t).2 - (Φ ((a + b) / 2)).2 ≤ ‖Φ t - Φ ((a + b) / 2)‖ :=
      (le_abs_self _).trans (by rw [← Real.norm_eq_abs, ← Prod.snd_sub]; exact norm_snd_le _)
    linarith [near t ht]
  obtain ⟨k₁, hk₁, he₁⟩ := cone_threshold (H := fun t => (M t).1 - (Φ t).1)
    (v := fun t => (v t).1) hI hI'
    ((continuous_fst.comp_continuousOn hM).sub (continuous_fst.comp_continuousOn hΦc))
    (continuous_fst.comp_continuousOn hv) (fun t ht => (hv0 t ht).1)
    (fun _ => bddBelow_sub (fun t ht => (hMlow t ht).1) up₁) transfer₁
  obtain ⟨k₂, hk₂, he₂⟩ := cone_threshold (H := fun t => (M t).2 - (Φ t).2)
    (v := fun t => (v t).2) hI hI'
    ((continuous_snd.comp_continuousOn hM).sub (continuous_snd.comp_continuousOn hΦc))
    (continuous_snd.comp_continuousOn hv) (fun t ht => (hv0 t ht).2)
    (fun _ => bddBelow_sub (fun t ht => (hMlow t ht).2) up₂) transfer₂
  set k : ℝ × ℝ := (k₁, k₂)
  set P : ℝ → ℝ × ℝ := fun t => Φ t + k
  have hP : ∀ t ∈ Ioo a b, HasDerivAt P (f t) t := fun t ht => (hΦ t ht).add_const k
  have hPlip : ∀ s ∈ Ioo a b, ∀ t ∈ Ioo a b, ‖P s - P t‖ ≤ B * |s - t| := by
    intro s hs t ht
    simp only [P, add_sub_add_right_eq_sub]
    exact lip hs ht
  have coord_lip : ∀ g : ℝ × ℝ → ℝ, (∀ x y : ℝ × ℝ, |g x - g y| ≤ ‖x - y‖) →
      ∃ G : ℝ → ℝ, Continuous G ∧ EqOn (fun t => g (P t)) G (Ioo a b) := by
    intro g hg
    have L : LipschitzOnWith (Real.toNNReal B) (fun t => g (P t)) (Ioo a b) := by
      refine LipschitzOnWith.of_dist_le_mul fun s hs t ht => ?_
      rw [Real.dist_eq, Real.dist_eq, Real.coe_toNNReal B hB]
      exact (hg _ _).trans (hPlip s hs t ht)
    obtain ⟨G, hG, hEq⟩ := L.extend_real
    exact ⟨G, hG.continuous, hEq⟩
  obtain ⟨G₁, cG₁, eG₁⟩ := coord_lip Prod.fst fun x y => by
    rw [← Prod.fst_sub, ← Real.norm_eq_abs]; exact norm_fst_le _
  obtain ⟨G₂, cG₂, eG₂⟩ := coord_lip Prod.snd fun x y => by
    rw [← Prod.snd_sub, ← Real.norm_eq_abs]; exact norm_snd_le _
  have lim : ∀ (l : Filter ℝ) (x : ℝ), Ioo a b ∈ l → l ≤ 𝓝 x →
      Tendsto P l (𝓝 (G₁ x, G₂ x)) := by
    intro l x hl hx
    have e : (fun t => (G₁ t, G₂ t)) =ᶠ[l] P := by
      filter_upwards [hl] with t ht
      exact Prod.ext (eG₁ ht).symm (eG₂ ht).symm
    exact (((cG₁.prodMk cG₂).tendsto x).mono_left hx).congr' e
  refine ⟨P, ⟨k, fun _ => rfl⟩, hP, fun t ht => ⟨?_, ?_⟩, fun t ht => ⟨?_, ?_⟩, hPlip,
    (G₁ a, G₂ a), (G₁ b, G₂ b), lim _ a (Ioo_mem_nhdsGT hab) nhdsWithin_le_nhds,
    lim _ b (Ioo_mem_nhdsLT hab) nhdsWithin_le_nhds⟩
  · have := hk₁ t ht; simp only [P, k, Prod.fst_add] at this ⊢; linarith
  · have := hk₂ t ht; simp only [P, k, Prod.snd_add] at this ⊢; linarith
  · rcases (hv0 t ht).1.lt_or_eq with hp | hp
    · have := he₁ t ht hp; simp only [P, k, Prod.fst_add] at this ⊢; rw [← this]; ring
    · rw [← hp, zero_mul]
  · rcases (hv0 t ht).2.lt_or_eq with hp | hp
    · have := he₂ t ht hp; simp only [P, k, Prod.snd_add] at this ⊢; rw [← this]; ring
    · rw [← hp, zero_mul]

/-- Euclidean Lipschitz bound for a primitive: if `√(f₁² + f₂²) ≤ B` on `Ioo a b`, the
Euclidean length of `Φ s - Φ t` is at most `B |s - t|`. -/
theorem costate_euclidean_lipschitz {a b B : ℝ} {Φ f : ℝ → ℝ × ℝ}
    (hf : ∀ t ∈ Ioo a b, Real.sqrt ((f t).1 ^ 2 + (f t).2 ^ 2) ≤ B)
    (hΦ : ∀ t ∈ Ioo a b, HasDerivAt Φ (f t) t) {s t : ℝ} (hs : s ∈ Ioo a b)
    (ht : t ∈ Ioo a b) :
    Real.sqrt (((Φ s).1 - (Φ t).1) ^ 2 + ((Φ s).2 - (Φ t).2) ^ 2) ≤ B * |s - t| := by
  set d₁ := (Φ s).1 - (Φ t).1
  set d₂ := (Φ s).2 - (Φ t).2
  set N := Real.sqrt (d₁ ^ 2 + d₂ ^ 2)
  have hN : N ^ 2 = d₁ ^ 2 + d₂ ^ 2 := Real.sq_sqrt (by positivity)
  have hN0 : 0 ≤ N := Real.sqrt_nonneg _
  -- the projection on the direction `(d₁, d₂)` is a scalar function with derivative `d · f`
  set g : ℝ → ℝ := fun τ => d₁ * (Φ τ).1 + d₂ * (Φ τ).2
  have hg : ∀ τ ∈ Ioo a b, HasDerivAt g (d₁ * (f τ).1 + d₂ * (f τ).2) τ := fun τ hτ =>
    ((hasDerivAt_fst_comp (hΦ τ hτ)).const_mul d₁).add
      ((hasDerivAt_snd_comp (hΦ τ hτ)).const_mul d₂)
  have bound : ∀ τ ∈ Ioo a b, ‖d₁ * (f τ).1 + d₂ * (f τ).2‖ ≤ N * B := by
    intro τ hτ
    rw [Real.norm_eq_abs]
    have cs : |d₁ * (f τ).1 + d₂ * (f τ).2| ≤
        N * Real.sqrt ((f τ).1 ^ 2 + (f τ).2 ^ 2) := by
      rw [← Real.sqrt_sq_eq_abs, ← Real.sqrt_mul (by positivity)]
      refine Real.sqrt_le_sqrt ?_
      nlinarith [sq_nonneg (d₁ * (f τ).2 - d₂ * (f τ).1)]
    exact cs.trans (mul_le_mul_of_nonneg_left (hf τ hτ) hN0)
  have mvt := primitive_lipschitz bound hg hs ht
  rw [Real.norm_eq_abs] at mvt
  have gdiff : g s - g t = N ^ 2 := by rw [hN]; simp only [g, d₁, d₂]; ring
  rw [gdiff, abs_of_nonneg (sq_nonneg N)] at mvt
  rcases hN0.lt_or_eq with hpos | hzero
  · have : N * N ≤ N * (B * |s - t|) := by nlinarith
    exact le_of_mul_le_mul_left this hpos
  · rw [← hzero]
    have : 0 ≤ B * |s - t| := by
      have hB : 0 ≤ B := (Real.sqrt_nonneg _).trans (hf s hs)
      positivity
    exact this

end Navier.HangingFaceFluxSource.RT0Episode.ActionLedger.Threshold

import Navier.HangingFaceFluxSource.RT0Episode.ActionLedger.SlabRegularity.Velocity
import Navier.HangingFaceFluxSource.RT0Episode.ActionLedger.StopCalibration.LandedStop

/-! # What bounds slab regularity

* Under the hypotheses of `Minimizer.velocity_lipschitz`, a slab minimizer with `r a ≠ r b` never
  sits at a vertex `x₀` at an interior time, for convex `K` inside two half-planes with
  independent normals through `x₀`: at such a time `r` has derivative `v`, the continuous
  velocity, and `v` is orthogonal to both normals, hence zero. But the energy equals `ℓ²/h²`
  almost everywhere, `ℓ` the metric length and `h = b - a`, positive since `r a ≠ r b`; so
  `Λ |v|² ≥ ℓ²/h²` almost everywhere on `[a, b]` and, by continuity of `v`, at that time too,
  against `v = 0`.
* A path admissible on `[a, b]` in a set `K₀`, with least action among admissible paths in `K₀`
  through its values at `a, s, t, b`, `a ≤ s ≤ t ≤ b`, is a slab minimizer on `[s, t]` in every
  `K ⊆ K₀` that it stays in there. The landed velocity jump of `StopCalibration` is of this form on
  both sides of the contact, so regularity stops at the contact time.
* There is a slab minimizer `r` on `[0, 1/2]` in the unit square for a metric with
  `λ = 1/2000`, `Λ = 1900` and `L = 60000` there; `r` is differentiable on `[0, 1/2]`, one-sided
  at the ends, with a Lipschitz derivative, while `r'` is not differentiable at an interior time:
  `C^(1,1)` does not improve to `C²`. The proof uses the landed stop of `LandedStop`.
-/

open MeasureTheory Set Filter Topology

namespace Navier.HangingFaceFluxSource.RT0Episode.ActionLedger.SlabRegularity

open PotentialLower (Coord rate AC Cell)
open Navier.Semantics.MeanOscillation (sqNorm subset_closure_of_ae)

noncomputable section

section General

theorem hasDerivAt_fst' {f : ℝ → Coord} {f' : Coord} {x : ℝ} (h : HasDerivAt f f' x) :
    HasDerivAt (fun t => (f t).1) f'.1 x :=
  (hasFDerivAt_fst (𝕜 := ℝ) (p := f x)).comp_hasDerivAt x h

theorem hasDerivAt_snd' {f : ℝ → Coord} {f' : Coord} {x : ℝ} (h : HasDerivAt f f' x) :
    HasDerivAt (fun t => (f t).2) f'.2 x :=
  (hasFDerivAt_snd (𝕜 := ℝ) (p := f x)).comp_hasDerivAt x h

variable {G : SlabMetric} {K K₀ : Set Coord} {lam Lam LG : ℝ} {r : ℝ → Coord} {a b s t : ℝ}

theorem Admissible.mono_set (hr : Admissible G K a b r) (hK : K ⊆ K₀) : Admissible G K₀ a b r :=
  ⟨hr.ac, fun u hu => hK (hr.mem u hu), hr.forward, hr.finite, hr.ordered⟩

/-- Restriction to a slab. A path admissible on `[a, b]` in a set `K₀`, with least action among
admissible paths in `K₀` through its values at `a, s, t, b`, `a ≤ s ≤ t ≤ b`, is a slab minimizer on
`[s, t]` in every `K ⊆ K₀` that it stays in there. -/
theorem minimizer_of_global (hr : Admissible G K₀ a b r) (hK : K ⊆ K₀)
    (hmem : ∀ u ∈ Icc s t, r u ∈ K) (has : a ≤ s) (hst : s ≤ t) (htb : t ≤ b)
    (global : ∀ σ, Admissible G K₀ a b σ → σ a = r a → σ s = r s → σ t = r t → σ b = r b →
      G.action r a b ≤ G.action σ a b) :
    Minimizer G K s t r := by
  refine ⟨⟨(hr.sub has hst htb).ac, hmem, (hr.sub has hst htb).forward,
    (hr.sub has hst htb).finite, hst⟩, fun ρ hρ hρs hρt => ?_⟩
  obtain ⟨adm, split⟩ := hr.splice (hρ.mono_set hK) has hst htb hρs hρt
  have cmp := global _ adm (replace_left has) (by rw [replace_mid le_rfl hst hρs, hρs])
    (by rw [replace_mid hst le_rfl hρs, hρt]) (replace_right hst htb hρt)
  have ri : ∀ c d, a ≤ c → c ≤ d → d ≤ b →
      IntervalIntegrable (fun u => G.energy (r u) (rate r u)) volume c d := by
    intro c d hc hcd hd
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hcd]
    exact hr.finite.mono_set (Ioc_subset_Ioc hc hd)
  have whole : G.action r a b = G.action r a s + G.action r s t + G.action r t b := by
    simp only [SlabMetric.action]
    rw [← intervalIntegral.integral_add_adjacent_intervals (ri a s le_rfl has (hst.trans htb))
        ((ri s t has hst htb).trans (ri t b (has.trans hst) htb le_rfl)),
      ← intervalIntegral.integral_add_adjacent_intervals (ri s t has hst htb)
        (ri t b (has.trans hst) htb le_rfl)]
    ring
  linarith

/-- **R5, no vertex visits.** Let `K` lie in two half-planes `nᵢ · (x - x₀) ≤ 0` with independent
normals; when `x₀ ∈ K` it is a vertex of any polygon `K` with these supporting lines, including an
endpoint of a segment. Under the hypotheses of `velocity_lipschitz`, a slab minimizer with
`r a ≠ r b` is never at `x₀` at an interior time. -/
theorem Minimizer.no_vertex (hab : a < b) (hG : Elliptic G K lam Lam) (hK : Convex ℝ K)
    (hLip : LipschitzMetric G K LG) (hLG : 0 ≤ LG) (hr : Minimizer G K a b r) {V : ℝ}
    (hV : 0 ≤ V) (hspeed : ∀ᵐ t ∂volume.restrict (Ioc a b), sqNorm (rate r t) ≤ V ^ 2)
    (hne : r a ≠ r b) {x₀ n₁ n₂ : Coord} (hdet : n₁.1 * n₂.2 - n₁.2 * n₂.1 ≠ 0)
    (h₁ : ∀ x ∈ K, n₁.1 * (x.1 - x₀.1) + n₁.2 * (x.2 - x₀.2) ≤ 0)
    (h₂ : ∀ x ∈ K, n₂.1 * (x.1 - x₀.1) + n₂.2 * (x.2 - x₀.2) ≤ 0) :
    ∀ t ∈ Ioo a b, r t ≠ x₀ := by
  intro t₀ ht₀ hrt
  have adm := hr.admissible
  obtain ⟨v, vc, -, vd, ve⟩ := hr.velocity_lipschitz hab hG hK hLip hLG hV hspeed
  have hd : HasDerivAt r (v t₀) t₀ :=
    (vd t₀ (Ioo_subset_Icc_self ht₀)).hasDerivAt (Icc_mem_nhds ht₀.1 ht₀.2)
  have zero (n : Coord) (hn : ∀ x ∈ K, n.1 * (x.1 - x₀.1) + n.2 * (x.2 - x₀.2) ≤ 0) :
      n.1 * (v t₀).1 + n.2 * (v t₀).2 = 0 := by
    have hφ : HasDerivAt (fun t => n.1 * ((r t).1 - x₀.1) + n.2 * ((r t).2 - x₀.2))
        (n.1 * (v t₀).1 + n.2 * (v t₀).2) t₀ := by
      have d₁ := ((hasDerivAt_fst' hd).sub_const x₀.1).const_mul n.1
      have d₂ := ((hasDerivAt_snd' hd).sub_const x₀.2).const_mul n.2
      exact d₁.add d₂
    refine IsLocalMax.hasDerivAt_eq_zero ?_ hφ
    filter_upwards [Icc_mem_nhds ht₀.1 ht₀.2] with t ht
    simp only [hrt, sub_self, mul_zero, add_zero]
    exact hn _ (adm.mem t ht)
  have z₁ := zero n₁ h₁
  have z₂ := zero n₂ h₂
  have v0 : sqNorm (v t₀) = 0 := by
    have e₁ : (n₁.1 * n₂.2 - n₁.2 * n₂.1) * (v t₀).1 = 0 := by
      linear_combination n₂.2 * z₁ - n₁.2 * z₂
    have e₂ : (n₁.1 * n₂.2 - n₁.2 * n₂.1) * (v t₀).2 = 0 := by
      linear_combination n₁.1 * z₂ - n₂.1 * z₁
    rcases mul_eq_zero.1 e₁ with h | h
    · exact absurd h hdet
    rcases mul_eq_zero.1 e₂ with h' | h'
    · exact absurd h' hdet
    simp only [sqNorm, h, h']
    ring
  -- The energy density is a positive constant.
  obtain ⟨-, ae⟩ := hr.constant_energy hab hG
  set L := length G r a b
  have Lpos : 0 < L := by
    have L0 : 0 ≤ L := intervalIntegral.integral_nonneg hab.le fun t _ => speed_nonneg t
    rcases L0.eq_or_lt with h | h
    · exfalso
      obtain ⟨b₁, b₂⟩ := abs_sub_le_length hG adm le_rfl hab.le le_rfl
      rw [show length G r a b = 0 from h.symm, zero_div, abs_nonpos_iff, sub_eq_zero] at b₁ b₂
      exact hne (Prod.ext b₁.symm b₂.symm)
    · exact h
  set e := L ^ 2 / (b - a) ^ 2
  have epos : 0 < e := by have := sub_pos.2 hab; positivity
  have lowerAe : ∀ᵐ t ∂volume.restrict (Icc a b), t ∈ {t | e ≤ Lam * sqNorm (v t)} := by
    have aeIcc : ∀ᵐ t ∂volume.restrict (Icc a b),
        G.energy (r t) (rate r t) = e ∧ rate r t = v t ∧ t ∈ Icc a b := by
      rw [ae_restrict_iff' measurableSet_Ioc] at ae
      rw [ae_restrict_iff' measurableSet_Icc] at ve ⊢
      filter_upwards [ae, ve, (volume : Measure ℝ).ae_ne a] with t h1 h2 h3 hI
      exact ⟨h1 ⟨lt_of_le_of_ne hI.1 (Ne.symm h3), hI.2⟩, h2 hI, hI⟩
    filter_upwards [aeIcc] with t ⟨h1, h2, hI⟩
    have := hG.upper _ (adm.mem t hI) (rate r t)
    rw [h1, h2] at this
    exact this
  have closed : IsClosed {t | e ≤ Lam * sqNorm (v t)} := by
    refine isClosed_le continuous_const (continuous_const.mul ?_)
    simp only [sqNorm]
    exact ((continuous_fst.comp vc).pow 2).add ((continuous_snd.comp vc).pow 2)
  have := closed.closure_subset (subset_closure_of_ae hab lowerAe (Ioo_subset_Icc_self ht₀))
  simp only [mem_setOf_eq, v0, mul_zero] at this
  linarith

end General

/-! ## The velocity may jump at the contact -/

/-- The constant metric `I / 8`. -/
def jumpMetric : SlabMetric := ⟨fun _ => 1 / 8, fun _ => 0, fun _ => 1 / 8⟩

theorem jumpMetric_energy (x v : Coord) : jumpMetric.energy x v = (v.1 ^ 2 + v.2 ^ 2) / 8 := by
  simp only [jumpMetric, SlabMetric.energy, SlabMetric.form]
  ring

/-- The unit square cut by the guard `x₁ ≤ 1/2`, the first-slab state set of the jump example. -/
def guardSquare : Set Coord := {x | x ∈ unitSquare ∧ x.1 ≤ 1 / 2}

/-- **R8, regularity stops at the contact.** For the metric `I / 8` the landed two-chord route is a
slab minimizer on `[0, 1/4]` in `guardSquare` and on `[1/4, 1]` in the unit square, and it is not
differentiable at the contact time `1/4`. Its velocity is constant on each side of the contact,
on `t < 1/4` and on `t > 1/4` (`StopCalibration.jumpRoute_rate_left`,
`StopCalibration.jumpRoute_rate_right`). -/
theorem jump_slab_minimizers :
    Minimizer jumpMetric guardSquare 0 (1 / 4) StopCalibration.jumpRoute ∧
      Minimizer jumpMetric unitSquare (1 / 4) 1 StopCalibration.jumpRoute ∧
      ¬ DifferentiableAt ℝ StopCalibration.jumpRoute (1 / 4) := by
  obtain ⟨ac, j0, j1, mem, fw, hit, -, fin, val⟩ := StopCalibration.jumpRoute_admitted
  have adm : Admissible jumpMetric unitSquare 0 1 StopCalibration.jumpRoute := by
    refine ⟨ac, mem, fw, ?_, zero_le_one⟩
    simp only [jumpMetric_energy]
    exact fin
  have total : jumpMetric.action StopCalibration.jumpRoute 0 1 = 7 / 24 := by
    simp only [SlabMetric.action, jumpMetric_energy]
    exact val
  have global : ∀ σ, Admissible jumpMetric unitSquare 0 1 σ →
      σ (1 / 4) = StopCalibration.jumpRoute (1 / 4) →
      σ 0 = StopCalibration.jumpRoute 0 → σ 1 = StopCalibration.jumpRoute 1 →
      jumpMetric.action StopCalibration.jumpRoute 0 1 ≤ jumpMetric.action σ 0 1 := by
    intro σ hσ h4 h0 h1
    rw [total]
    have := StopCalibration.jump_lower hσ.ac (h0.trans j0) (h1.trans j1)
      (by rw [h4]; exact hit) (by simpa only [jumpMetric_energy] using hσ.finite)
    simpa only [SlabMetric.action, jumpMetric_energy] using this
  refine ⟨minimizer_of_global adm (fun x hx => hx.1) (fun u hu => ⟨mem u
      ⟨hu.1, hu.2.trans (by norm_num)⟩, ?_⟩) le_rfl (by norm_num) (by norm_num)
      fun σ hσ h0 _ h4 h1 => global σ hσ h4 h0 h1,
    minimizer_of_global adm subset_rfl (fun u hu => mem u ⟨(by norm_num : (0 : ℝ) ≤ 1 / 4).trans
      hu.1, hu.2⟩) (by norm_num) (by norm_num) le_rfl fun σ hσ h0 h4 _ h1 =>
      global σ hσ h4 h0 h1,
    StopCalibration.not_differentiableAt_of_eqOn fun _ _ => rfl⟩
  rw [StopCalibration.jumpRoute_left hu.2]
  change 2 * u ≤ 1 / 2
  linarith [hu.2]

/-! ## Lipschitz but not differentiable velocity inside a slab -/

open StopCalibration.LandedStop (landedCells la landed_action_eq landed_stop_kink)
open StopCalibration.Interior (weight weight_bounds weight_continuousOn ib ic)

/-- The landed three-cell metric `[[a, b], [b, c]](x₁)` of `LandedStop`. -/
def landedMetric : SlabMetric := ⟨fun x => la x.1, fun x => ib x.1, fun x => ic x.1⟩

theorem landedMetric_energy {x : Coord} (hx : x ∈ unitSquare) (v : Coord) :
    landedMetric.energy x v = PotentialLower.action landedCells x v := by
  rw [landed_action_eq hx.1]
  simp only [landedMetric, SlabMetric.energy, SlabMetric.form, StopCalibration.form]
  ring

private theorem weight_lipschitz {x y : ℝ} (hx : x ∈ Icc (0 : ℝ) 1) (hy : y ∈ Icc (0 : ℝ) 1) :
    |weight x - weight y| ≤ 32 * |x - y| := by
  have p₁ : 1 ≤ 1 + 16 * x := by linarith [hx.1]
  have p₂ : 1 ≤ 1 + 16 * y := by linarith [hy.1]
  have q₁ : 1 ≤ 17 - 16 * x := by linarith [hx.2]
  have q₂ : 1 ≤ 17 - 16 * y := by linarith [hy.2]
  have e : weight x - weight y = 16 * (y - x) / ((1 + 16 * x) * (1 + 16 * y)) +
      16 * (x - y) / ((17 - 16 * x) * (17 - 16 * y)) := by
    simp only [weight]
    field_simp
    ring
  rw [e]
  have d₁ : 1 ≤ (1 + 16 * x) * (1 + 16 * y) := by nlinarith
  have d₂ : 1 ≤ (17 - 16 * x) * (17 - 16 * y) := by nlinarith
  have t₁ : |16 * (y - x) / ((1 + 16 * x) * (1 + 16 * y))| ≤ 16 * |x - y| := by
    rw [abs_div, abs_of_pos (by linarith : (0 : ℝ) < (1 + 16 * x) * (1 + 16 * y)), abs_mul,
      abs_of_pos (by norm_num : (0 : ℝ) < 16), abs_sub_comm y x]
    exact div_le_self (by positivity) d₁
  have t₂ : |16 * (x - y) / ((17 - 16 * x) * (17 - 16 * y))| ≤ 16 * |x - y| := by
    rw [abs_div, abs_of_pos (by linarith : (0 : ℝ) < (17 - 16 * x) * (17 - 16 * y)), abs_mul,
      abs_of_pos (by norm_num : (0 : ℝ) < 16)]
    exact div_le_self (by positivity) d₂
  calc _ ≤ _ := abs_add_le _ _
    _ ≤ 16 * |x - y| + 16 * |x - y| := add_le_add t₁ t₂
    _ = 32 * |x - y| := by ring

/-- The landed metric is elliptic on the unit square with `λ = 1/2000`, `Λ = 1900` and has
Lipschitz constant `L = 60000` there, the metric hypotheses of `velocity_lipschitz`. -/
theorem landedMetric_hypotheses :
    Elliptic landedMetric unitSquare (1 / 2000) 1900 ∧
      LipschitzMetric landedMetric unitSquare 60000 := by
  have wc : ContinuousOn (fun x : Coord => weight x.1) unitSquare :=
    weight_continuousOn.comp continuous_fst.continuousOn fun x hx => hx.1
  refine ⟨⟨by norm_num, fun x hx v => ?_, fun x hx v => ?_, ?_, ?_, ?_⟩, fun x hx y hy u v => ?_⟩
  · obtain ⟨k₀, k₁⟩ := weight_bounds hx.1
    simp only [landedMetric, SlabMetric.energy, SlabMetric.form, la, ib, ic, sqNorm]
    set k := weight x.1
    nlinarith [sq_nonneg ((101 + 4832 / 3 * k - 1 / 2000) * v.1 + (10 - 40 * k) * v.2),
      sq_nonneg v.2, sq_nonneg v.1, mul_nonneg (sub_nonneg.2 k₀) (sq_nonneg v.2)]
  · obtain ⟨k₀, k₁⟩ := weight_bounds hx.1
    simp only [landedMetric, SlabMetric.energy, SlabMetric.form, la, ib, ic, sqNorm]
    set k := weight x.1
    nlinarith [sq_nonneg (v.1 + v.2), sq_nonneg (v.1 - v.2), sq_nonneg v.1, sq_nonneg v.2,
      mul_nonneg (sub_nonneg.2 k₀) (sq_nonneg v.1), mul_nonneg (sub_nonneg.2 k₁) (sq_nonneg v.1),
      mul_nonneg (sub_nonneg.2 k₀) (sq_nonneg v.2), mul_nonneg (sub_nonneg.2 k₁) (sq_nonneg v.2),
      mul_nonneg (sub_nonneg.2 k₀) (sq_nonneg (v.1 + v.2)),
      mul_nonneg (sub_nonneg.2 k₁) (sq_nonneg (v.1 - v.2))]
  · exact continuousOn_const.add (continuousOn_const.mul wc)
  · exact continuousOn_const.sub (continuousOn_const.mul wc)
  · exact continuousOn_const.add wc
  · have e : landedMetric.form x u v - landedMetric.form y u v =
        (weight x.1 - weight y.1) * (4832 / 3 * (u.1 * v.1) - 40 * (u.1 * v.2 + u.2 * v.1) +
          u.2 * v.2) := by
      simp only [landedMetric, SlabMetric.form, la, ib, ic]
      ring
    rw [e, abs_mul]
    have w := weight_lipschitz hx.1 hy.1
    have dx : |x.1 - y.1| ≤ norm2 (x - y) := by
      refine abs_le_of_sq_le_sq ?_ (norm2_nonneg _)
      rw [norm2_sq]
      simp only [sqNorm, Prod.fst_sub, Prod.snd_sub]
      nlinarith [sq_nonneg (x.2 - y.2)]
    have nu := norm2_nonneg u
    have nv := norm2_nonneg v
    have b (p q : ℝ) (hp : p ^ 2 ≤ sqNorm u) (hq : q ^ 2 ≤ sqNorm v) :
        |p * q| ≤ norm2 u * norm2 v := by
      rw [abs_mul]
      refine mul_le_mul (abs_le_of_sq_le_sq ?_ nu) (abs_le_of_sq_le_sq ?_ nv) (abs_nonneg _) nu
      · rw [norm2_sq]; exact hp
      · rw [norm2_sq]; exact hq
    have s1 : ∀ w : Coord, w.1 ^ 2 ≤ sqNorm w := fun w => by
      simp only [sqNorm]; nlinarith [sq_nonneg w.2]
    have s2 : ∀ w : Coord, w.2 ^ 2 ≤ sqNorm w := fun w => by
      simp only [sqNorm]; nlinarith [sq_nonneg w.1]
    have bracket : |4832 / 3 * (u.1 * v.1) - 40 * (u.1 * v.2 + u.2 * v.1) + u.2 * v.2| ≤
        (4832 / 3 + 81) * (norm2 u * norm2 v) := by
      have h11 := b u.1 v.1 (s1 u) (s1 v)
      have h12 := b u.1 v.2 (s1 u) (s2 v)
      have h21 := b u.2 v.1 (s2 u) (s1 v)
      have h22 := b u.2 v.2 (s2 u) (s2 v)
      rw [abs_le] at h11 h12 h21 h22 ⊢
      constructor <;> nlinarith
    have nxy := norm2_nonneg (x - y)
    calc |weight x.1 - weight y.1| * |4832 / 3 * (u.1 * v.1) - 40 * (u.1 * v.2 + u.2 * v.1) +
          u.2 * v.2| ≤ (32 * norm2 (x - y)) * ((4832 / 3 + 81) * (norm2 u * norm2 v)) :=
          mul_le_mul (w.trans (by linarith)) bracket (abs_nonneg _) (by positivity)
      _ ≤ 60000 * norm2 (x - y) * norm2 u * norm2 v := by
          have : 0 ≤ norm2 (x - y) * (norm2 u * norm2 v) := by positivity
          nlinarith

/-- **R7, `C^{1,1}` is sharp.** There is a slab minimizer `r` on `[0, 1/2]` in the unit square for
`landedMetric`, which meets the metric hypotheses of `velocity_lipschitz`
(`landedMetric_hypotheses`); it is differentiable on `[0, 1/2]`, one-sided at the ends, with a
Lipschitz derivative `v`, and `r'` is not differentiable at an interior time, so `r` is not `C²`
there. The proof takes `r` to be the unique minimizer of `landed_stop_kink`. -/
theorem landed_not_C2 :
    ∃ r : ℝ → Coord, ∃ t₁ ∈ Ioo (0 : ℝ) (1 / 2), Minimizer landedMetric unitSquare 0 (1 / 2) r ∧
      (∃ v : ℝ → Coord, Continuous v ∧
        (∀ s t, sqNorm (v s - v t) ≤ ((2 + Real.sqrt 6) * 60000 *
          (Real.sqrt (2 * 1900 / (1 / 2000)) / (1 / 2 - 0)) ^ 2 / (1 / 2000)) ^ 2 * (s - t) ^ 2) ∧
        (∀ t ∈ Icc (0 : ℝ) (1 / 2), HasDerivWithinAt r (v t) (Icc 0 (1 / 2)) t)) ∧
      ¬ DifferentiableAt ℝ (rate r) t₁ := by
  obtain ⟨s, -, x₀, -, t₁, ht₁, t₂, ht₂, r, ⟨-, ac, r0, r1, mem, fw, hit, -, fin⟩, minimal,
    -, -, -, -, kink⟩ := landed_stop_kink
  obtain ⟨hE, hL⟩ := landedMetric_hypotheses
  have conv : ∀ q : ℝ → Coord, (∀ t ∈ Icc (0 : ℝ) 1, q t ∈ unitSquare) →
      landedMetric.action q 0 1 = ∫ t in (0 : ℝ)..1, PotentialLower.action landedCells (q t)
        (rate q t) := by
    intro q hq
    refine intervalIntegral.integral_congr fun t ht => ?_
    rw [uIcc_of_le zero_le_one] at ht
    exact landedMetric_energy (hq t ht) _
  have adm : Admissible landedMetric unitSquare 0 1 r := by
    refine ⟨ac, mem, fw, fin.congr_fun (fun t ht => ?_) measurableSet_Ioc, zero_le_one⟩
    exact (landedMetric_energy (mem t (Ioc_subset_Icc_self ht)) _).symm
  have hmin : Minimizer landedMetric unitSquare 0 (1 / 2) r := by
    refine minimizer_of_global adm subset_rfl (fun u hu => mem u ⟨hu.1, hu.2.trans
      (by norm_num)⟩) le_rfl (by norm_num) (by norm_num) fun σ hσ h0 _ h2 _ => ?_
    have fin' : IntegrableOn (fun t => PotentialLower.action landedCells (σ t) (rate σ t))
        (Ioc 0 1) := hσ.finite.congr_fun (fun t ht =>
          landedMetric_energy (hσ.mem t (Ioc_subset_Icc_self ht)) _) measurableSet_Ioc
    have := (minimal σ hσ.ac (h0.trans r0) hσ.mem hσ.forward (by rw [h2]; exact hit) fin').1
    rw [conv r mem, conv σ hσ.mem]
    exact this
  obtain ⟨v, vc, vl, vd, -⟩ := hmin.velocity_lipschitz_unit (by norm_num) hE
    (convex_Icc (0 : ℝ) 1 |>.prod (convex_Icc 0 1)) subset_rfl hL (by norm_num)
  exact ⟨r, t₁, ⟨ht₁.1, ht₁.2⟩, hmin, ⟨v, vc, vl, vd⟩, kink⟩

end

end Navier.HangingFaceFluxSource.RT0Episode.ActionLedger.SlabRegularity

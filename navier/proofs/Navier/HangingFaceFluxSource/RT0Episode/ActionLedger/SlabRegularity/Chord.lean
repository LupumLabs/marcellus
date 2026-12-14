import Navier.HangingFaceFluxSource.RT0Episode.ActionLedger.SlabRegularity.Energy

/-! # Chord comparison on a slab

Absolutely continuous pieces that agree at a seam glue to an absolutely continuous path, so a
subarc of an admissible path can be replaced by any admissible path with the same endpoints, and
a slab minimizer minimizes on every subslab.

In a convex `K`, with `G` elliptic and `L`-Lipschitz there, `L ≥ 0`, and `|r'| ≤ V` almost
everywhere on `[a, b]`, `V ≥ 0`, let `r` be a slab minimizer on `[a, b]` and `[s, s + h] ⊆ [a, b]`,
`h > 0`. Compare `r` on `[s, s + h]` with its chord `q` there. The chord is admissible because `K`
is convex and the increments of `r` are nonnegative, so `r` costs no more than `q` on the subslab
(`Minimizer.sub_minimal`). Let `c` be the velocity of `q` (`|c| ≤ V` by Cauchy and Schwarz),
`w = r - q`, `u = r' - c`, `m = s + h/2` and `z = q(m)`. Split `f(r, c + u) - f(q, c)` into
`uᵀG(r)u`, at least `λ |u|²` by ellipticity; `2 cᵀG(z)u`, which integrates to zero; and three
differences of `G` at `r`, `q` and `z`, bounded through `L` with `|q - z| = |t - m| |c|`. Since the
integrated difference is at most zero,
`λ ∫|u|² ≤ L V² ∫|w| + 2 L V ∫|w||u| + 2 L V² ∫|t - m||u|`. Neither convexity of `f` in the state
nor a derivative of `G` enters. With `∫|w|² ≤ (h²/2) ∫|u|²`, from `w(s) = 0`, and Cauchy and
Schwarz, the deviation is at most `C h^(3/2)` in `L²`, `C = (1/√2 + 1/√3) L V² / (λ - √2 L V h)`,
whenever `√2 L V h < λ`.
-/

open MeasureTheory Set Filter Topology
open scoped Interval

namespace Navier.HangingFaceFluxSource.RT0Episode.ActionLedger.SlabRegularity

open PotentialLower (Coord rate AC Cell)
open Navier.Semantics.MeanOscillation (sqNorm)

noncomputable section

/-! ## Gluing absolutely continuous paths -/

/-- Absolute continuity on `[a, b]` only sees values on `[a, b]`. -/
theorem acOn_congr {f g : ℝ → ℝ} {a b : ℝ} (hf : AbsolutelyContinuousOnInterval f a b)
    (h : EqOn f g (uIcc a b)) : AbsolutelyContinuousOnInterval g a b := by
  rw [absolutelyContinuousOnInterval_iff] at hf ⊢
  intro ε hε
  obtain ⟨δ, hδ, H⟩ := hf ε hε
  refine ⟨δ, hδ, fun E hE hsum => ?_⟩
  have e : ∑ i ∈ Finset.range E.1, dist (f (E.2 i).1) (f (E.2 i).2) =
      ∑ i ∈ Finset.range E.1, dist (g (E.2 i).1) (g (E.2 i).2) :=
    Finset.sum_congr rfl fun i hi => by rw [h (hE.1 i hi).1, h (hE.1 i hi).2]
  rw [← e]
  exact H E hE hsum

/-- Two pieces absolutely continuous on `[a, τ]` and `[τ, b]`, `a ≤ τ ≤ b`, that agree at the seam
glue to one absolutely continuous on `[a, b]`. -/
theorem acOn_glue {F F' : ℝ → ℝ} {a τ b : ℝ} (haτ : a ≤ τ) (hτb : τ ≤ b)
    (hF : AbsolutelyContinuousOnInterval F a τ) (hF' : AbsolutelyContinuousOnInterval F' τ b)
    (seam : F τ = F' τ) :
    AbsolutelyContinuousOnInterval (fun t => if t ≤ τ then F t else F' t) a b := by
  set D : ℝ → ℝ := fun u => if u ≤ τ then deriv F u else deriv F' u
  have onLeft : ∀ u, u ≤ τ → D u = deriv F u := fun u hu => if_pos hu
  have onRight : ∀ u, τ < u → D u = deriv F' u := fun u hu => if_neg (not_le.2 hu)
  have dL : IntervalIntegrable D volume a τ := by
    refine hF.intervalIntegrable_deriv.congr fun u hu => ?_
    rw [uIoc_of_le haτ] at hu
    exact (onLeft u hu.2).symm
  have dR : IntervalIntegrable D volume τ b := by
    refine hF'.intervalIntegrable_deriv.congr fun u hu => ?_
    rw [uIoc_of_le hτb] at hu
    exact (onRight u hu.1).symm
  have dD : IntervalIntegrable D volume a b := dL.trans dR
  have hab : a ≤ b := haτ.trans hτb
  have rep : EqOn (fun t => F a + ∫ u in a..t, D u) (fun t => if t ≤ τ then F t else F' t)
      (uIcc a b) := by
    intro t ht
    rw [uIcc_of_le hab] at ht
    by_cases htτ : t ≤ τ
    · simp only [if_pos htτ]
      have sub : uIcc a t ⊆ uIcc a τ := by
        rw [uIcc_of_le ht.1, uIcc_of_le haτ]
        exact Icc_subset_Icc le_rfl htτ
      have e : ∫ u in a..t, D u = ∫ u in a..t, deriv F u :=
        intervalIntegral.integral_congr fun u hu => by
          rw [uIcc_of_le ht.1] at hu
          exact onLeft u (hu.2.trans htτ)
      rw [e, (hF.mono sub).integral_deriv_eq_sub]
      ring
    · simp only [if_neg htτ]
      push Not at htτ
      have sub : uIcc τ t ⊆ uIcc τ b := by
        rw [uIcc_of_le htτ.le, uIcc_of_le hτb]
        exact Icc_subset_Icc le_rfl ht.2
      rw [← intervalIntegral.integral_add_adjacent_intervals dL (dR.mono_set sub)]
      have e₁ : ∫ u in a..τ, D u = F τ - F a := by
        have : ∫ u in a..τ, D u = ∫ u in a..τ, deriv F u :=
          intervalIntegral.integral_congr fun u hu => by
            rw [uIcc_of_le haτ] at hu
            exact onLeft u hu.2
        rw [this, hF.integral_deriv_eq_sub]
      have e₂ : ∫ u in τ..t, D u = F' t - F' τ := by
        rw [intervalIntegral.integral_congr_Ioo_of_le htτ.le fun u hu => onRight u hu.1,
          (hF'.mono sub).integral_deriv_eq_sub]
      rw [e₁, e₂, seam]
      ring
  have ac : AbsolutelyContinuousOnInterval (fun t => F a + ∫ u in a..t, D u) a b :=
    ((LipschitzWith.const (F a)).lipschitzOnWith.absolutelyContinuousOnInterval).fun_add
      (dD.absolutelyContinuousOnInterval_intervalIntegral (by simp))
  exact acOn_congr ac rep

theorem ac_glue {f g : ℝ → Coord} {a τ b : ℝ} (haτ : a ≤ τ) (hτb : τ ≤ b) (hf : AC f a τ)
    (hg : AC g τ b) (seam : f τ = g τ) : AC (ActiveControls.glue τ f g) a b := by
  have e₁ : (fun t => (ActiveControls.glue τ f g t).1) =
      fun t => if t ≤ τ then (f t).1 else (g t).1 := by
    funext t
    simp only [ActiveControls.glue]
    split_ifs <;> rfl
  have e₂ : (fun t => (ActiveControls.glue τ f g t).2) =
      fun t => if t ≤ τ then (f t).2 else (g t).2 := by
    funext t
    simp only [ActiveControls.glue]
    split_ifs <;> rfl
  exact ⟨e₁ ▸ acOn_glue haτ hτb hf.first hg.first (congrArg Prod.fst seam),
    e₂ ▸ acOn_glue haτ hτb hf.second hg.second (congrArg Prod.snd seam)⟩

/-! ## Replacing a subarc -/

/-- `r` outside `[s, t]` and `ρ` on it. -/
def replace (r ρ : ℝ → Coord) (s t : ℝ) : ℝ → Coord :=
  ActiveControls.glue s r (ActiveControls.glue t ρ r)

section Replace

variable {G : SlabMetric} {K : Set Coord} {lam Lam : ℝ} {r ρ : ℝ → Coord} {a b s t : ℝ}

theorem replace_left {u : ℝ} (hu : u ≤ s) : replace r ρ s t u = r u :=
  ActiveControls.glue_left hu

theorem replace_mid {u : ℝ} (hs : s ≤ u) (ht : u ≤ t) (hρ : ρ s = r s) :
    replace r ρ s t u = ρ u := by
  rcases hs.lt_or_eq with hs | hs
  · rw [replace, ActiveControls.glue_right hs, ActiveControls.glue_left ht]
  · subst hs
    rw [replace_left le_rfl, hρ]

theorem replace_right {u : ℝ} (hst : s ≤ t) (ht : t ≤ u) (hρ : ρ t = r t) :
    replace r ρ s t u = r u := by
  rcases ht.lt_or_eq with ht | ht
  · rw [replace, ActiveControls.glue_right (hst.trans_lt ht), ActiveControls.glue_right ht]
  · subst ht
    rcases hst.lt_or_eq with h | h
    · rw [replace, ActiveControls.glue_right h, ActiveControls.glue_left le_rfl, hρ]
    · subst h
      exact replace_left le_rfl

theorem rate_replace_left {u : ℝ} (hu : u < s) : rate (replace r ρ s t) u = rate r u :=
  ActiveControls.rate_glue_left hu

theorem rate_replace_mid {u : ℝ} (hs : s < u) (ht : u < t) :
    rate (replace r ρ s t) u = rate ρ u := by
  rw [replace, ActiveControls.rate_glue_right hs, ActiveControls.rate_glue_left ht]

theorem rate_replace_right {u : ℝ} (hst : s ≤ t) (ht : t < u) :
    rate (replace r ρ s t) u = rate r u := by
  rw [replace, ActiveControls.rate_glue_right (hst.trans_lt ht), ActiveControls.rate_glue_right ht]

/-- The action density of the replaced path agrees with that of each piece off the seams. -/
private theorem energy_replace (hst : s ≤ t) (hρs : ρ s = r s) (hρt : ρ t = r t) :
    (∀ u ∈ Ioo a s, G.energy (replace r ρ s t u) (rate (replace r ρ s t) u) =
      G.energy (r u) (rate r u)) ∧
    (∀ u ∈ Ioo s t, G.energy (replace r ρ s t u) (rate (replace r ρ s t) u) =
      G.energy (ρ u) (rate ρ u)) ∧
    (∀ u ∈ Ioo t b, G.energy (replace r ρ s t u) (rate (replace r ρ s t) u) =
      G.energy (r u) (rate r u)) :=
  ⟨fun u hu => by rw [replace_left hu.2.le, rate_replace_left hu.2],
    fun u hu => by rw [replace_mid hu.1.le hu.2.le hρs, rate_replace_mid hu.1 hu.2],
    fun u hu => by rw [replace_right hst hu.1.le hρt, rate_replace_right hst hu.1]⟩

private theorem integrableOn_congr_Ioo {f g : ℝ → ℝ} {c d : ℝ} (hf : IntegrableOn f (Ioc c d))
    (h : ∀ u ∈ Ioo c d, g u = f u) : IntegrableOn g (Ioc c d) := by
  refine hf.congr_fun_ae ?_
  rw [EventuallyEq, ae_restrict_iff' measurableSet_Ioc]
  filter_upwards [(volume : Measure ℝ).ae_ne d] with u hu hmem
  exact (h u ⟨hmem.1, lt_of_le_of_ne hmem.2 hu⟩).symm

/-- Replacing the subarc of an admissible path on `[s, t] ⊆ [a, b]` by an admissible path with
the same endpoints there gives an admissible path, with the action split accordingly. -/
theorem Admissible.splice (hr : Admissible G K a b r) (hρ : Admissible G K s t ρ)
    (has : a ≤ s) (hst : s ≤ t) (htb : t ≤ b) (hρs : ρ s = r s) (hρt : ρ t = r t) :
    Admissible G K a b (replace r ρ s t) ∧
      G.action (replace r ρ s t) a b =
        G.action r a s + G.action ρ s t + G.action r t b := by
  obtain ⟨eL, eM, eR⟩ := energy_replace (G := G) (a := a) (b := b) hst hρs hρt
  have acL : AC r a s := PotentialLower.AC.mono hr.ac (by
    rw [uIcc_of_le has, uIcc_of_le (has.trans (hst.trans htb))]
    exact Icc_subset_Icc le_rfl (hst.trans htb))
  have acR : AC r t b := PotentialLower.AC.mono hr.ac (by
    rw [uIcc_of_le htb, uIcc_of_le (has.trans (hst.trans htb))]
    exact Icc_subset_Icc (has.trans hst) le_rfl)
  have ac : AC (replace r ρ s t) a b :=
    ac_glue has (hst.trans htb) acL (ac_glue hst htb hρ.ac acR hρt) (by
      rw [ActiveControls.glue_left hst, hρs])
  have mem : ∀ u ∈ Icc a b, replace r ρ s t u ∈ K := by
    intro u hu
    by_cases h1 : u ≤ s
    · rw [replace_left h1]
      exact hr.mem u hu
    · by_cases h2 : u ≤ t
      · rw [replace_mid (not_le.1 h1).le h2 hρs]
        exact hρ.mem u ⟨(not_le.1 h1).le, h2⟩
      · rw [replace_right hst (not_le.1 h2).le hρt]
        exact hr.mem u hu
  have fL := (ae_restrict_iff' measurableSet_Ioc).1 hr.forward
  have fM := (ae_restrict_iff' measurableSet_Ioc).1 hρ.forward
  have forward : ∀ᵐ u ∂volume.restrict (Ioc a b),
      0 ≤ (rate (replace r ρ s t) u).1 ∧ 0 ≤ (rate (replace r ρ s t) u).2 := by
    rw [ae_restrict_iff' measurableSet_Ioc]
    filter_upwards [fL, fM, (volume : Measure ℝ).ae_ne s, (volume : Measure ℝ).ae_ne t]
      with u h1 h2 hs ht hu
    rcases lt_or_gt_of_ne hs with hus | hus
    · rw [rate_replace_left hus]
      exact h1 hu
    · rcases lt_or_gt_of_ne ht with hut | hut
      · rw [rate_replace_mid hus hut]
        exact h2 ⟨hus, hut.le⟩
      · rw [rate_replace_right hst hut]
        exact h1 hu
  have iL : IntegrableOn (fun u => G.energy (r u) (rate r u)) (Ioc a s) :=
    hr.finite.mono_set (Ioc_subset_Ioc le_rfl (hst.trans htb))
  have iR : IntegrableOn (fun u => G.energy (r u) (rate r u)) (Ioc t b) :=
    hr.finite.mono_set (Ioc_subset_Ioc (has.trans hst) le_rfl)
  have jL := integrableOn_congr_Ioo iL eL
  have jM := integrableOn_congr_Ioo hρ.finite eM
  have jR := integrableOn_congr_Ioo iR eR
  have finite : IntegrableOn (fun u => G.energy (replace r ρ s t u)
      (rate (replace r ρ s t) u)) (Ioc a b) := by
    rw [← Ioc_union_Ioc_eq_Ioc has (hst.trans htb), ← Ioc_union_Ioc_eq_Ioc hst htb]
    exact jL.union (jM.union jR)
  refine ⟨⟨ac, mem, forward, finite, has.trans (hst.trans htb)⟩, ?_⟩
  have ii (c d : ℝ) (hcd : c ≤ d) (hi : IntegrableOn (fun u => G.energy (replace r ρ s t u)
      (rate (replace r ρ s t) u)) (Ioc c d)) :
      IntervalIntegrable (fun u => G.energy (replace r ρ s t u) (rate (replace r ρ s t) u))
        volume c d := (intervalIntegrable_iff_integrableOn_Ioc_of_le hcd).2 hi
  simp only [SlabMetric.action]
  rw [← intervalIntegral.integral_add_adjacent_intervals (ii a s has jL)
      ((ii s t hst jM).trans (ii t b htb jR)),
    ← intervalIntegral.integral_add_adjacent_intervals (ii s t hst jM) (ii t b htb jR),
    intervalIntegral.integral_congr_Ioo_of_le has eL,
    intervalIntegral.integral_congr_Ioo_of_le hst eM,
    intervalIntegral.integral_congr_Ioo_of_le htb eR]
  ring

/-- A slab minimizer minimizes on every subslab. -/
theorem Minimizer.sub_minimal (hr : Minimizer G K a b r) (hρ : Admissible G K s t ρ)
    (has : a ≤ s) (hst : s ≤ t) (htb : t ≤ b) (hρs : ρ s = r s) (hρt : ρ t = r t) :
    G.action r s t ≤ G.action ρ s t := by
  obtain ⟨adm, split⟩ := hr.admissible.splice hρ has hst htb hρs hρt
  have cmp := hr.minimal _ adm (replace_left has) (replace_right hst htb hρt)
  have ri : ∀ c d, a ≤ c → c ≤ d → d ≤ b →
      IntervalIntegrable (fun u => G.energy (r u) (rate r u)) volume c d := by
    intro c d hc hcd hd
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hcd]
    exact hr.admissible.finite.mono_set (Ioc_subset_Ioc hc hd)
  have whole : G.action r a b = G.action r a s + G.action r s t + G.action r t b := by
    simp only [SlabMetric.action]
    rw [← intervalIntegral.integral_add_adjacent_intervals (ri a s le_rfl has (hst.trans htb))
        ((ri s t has hst htb).trans (ri t b (has.trans hst) htb le_rfl)),
      ← intervalIntegral.integral_add_adjacent_intervals (ri s t has hst htb)
        (ri t b (has.trans hst) htb le_rfl)]
    ring
  linarith

end Replace

end

end Navier.HangingFaceFluxSource.RT0Episode.ActionLedger.SlabRegularity

namespace Navier.HangingFaceFluxSource.RT0Episode.ActionLedger.SlabRegularity

open PotentialLower (Coord rate AC Cell)
open Navier.Semantics.MeanOscillation (sqNorm sq_integral_mul_le)

noncomputable section

/-! ## Lipschitz metrics -/

/-- Euclidean norm on the plane. -/
def norm2 (v : Coord) : ℝ := Real.sqrt (sqNorm v)

/-- `|uᵀ (G(x) - G(y)) v| ≤ L |x - y| |u| |v|` on `K`, Euclidean norms: `L` is a Lipschitz
constant of `G` on `K` in operator norm. -/
def LipschitzMetric (G : SlabMetric) (K : Set Coord) (L : ℝ) : Prop :=
  ∀ x ∈ K, ∀ y ∈ K, ∀ u v : Coord,
    |G.form x u v - G.form y u v| ≤ L * norm2 (x - y) * norm2 u * norm2 v

theorem norm2_nonneg (v : Coord) : 0 ≤ norm2 v := Real.sqrt_nonneg _

theorem norm2_sq (v : Coord) : norm2 v ^ 2 = sqNorm v := Real.sq_sqrt (sqNorm_nonneg v)

theorem norm2_smul (k : ℝ) (v : Coord) : norm2 (k • v) = |k| * norm2 v := by
  rw [norm2, norm2, ← Real.sqrt_sq_eq_abs, ← Real.sqrt_mul (sq_nonneg _)]
  congr 1
  simp only [sqNorm, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
  ring

theorem SlabMetric.energy_add (G : SlabMetric) (x c u : Coord) :
    G.energy x (c + u) = G.energy x c + 2 * G.form x c u + G.energy x u := by
  simp only [SlabMetric.energy, SlabMetric.form, Prod.fst_add, Prod.snd_add]
  ring

/-- Pointwise expansion of the chord comparison: convexity of `f` in the state is not used, only
ellipticity and the Lipschitz bound of `G`. -/
theorem expansion_lower {G : SlabMetric} {K : Set Coord} {lam Lam LG : ℝ}
    (hG : Elliptic G K lam Lam) (hLip : LipschitzMetric G K LG) {x y z : Coord} (hx : x ∈ K)
    (hy : y ∈ K) (hz : z ∈ K) (c u : Coord) :
    lam * sqNorm u - LG * norm2 (x - y) * norm2 c * norm2 c -
        2 * (LG * norm2 (x - y) * norm2 c * norm2 u) -
        2 * (LG * norm2 (y - z) * norm2 c * norm2 u) ≤
      G.energy x (c + u) - G.energy y c - 2 * G.form z c u := by
  have h1 := abs_le.1 (hLip x hx y hy c c)
  have h2 := abs_le.1 (hLip x hx y hy c u)
  have h3 := abs_le.1 (hLip y hy z hz c u)
  have h4 := hG.lower x hx u
  have e : G.energy x (c + u) - G.energy y c - 2 * G.form z c u =
      (G.form x c c - G.form y c c) + 2 * (G.form x c u - G.form y c u) +
        2 * (G.form y c u - G.form z c u) + G.energy x u := by
    rw [SlabMetric.energy_add]
    simp only [SlabMetric.energy]
    ring
  rw [e]
  linarith [h1.1, h2.1, h3.1]

private theorem integral_sq_sub_mid (s h m : ℝ) (hm : m = s + h / 2) :
    ∫ t in s..s + h, (t - m) ^ 2 = h ^ 3 / 12 := by
  rw [intervalIntegral.integral_comp_sub_right (fun t => t ^ 2) m, hm]
  simp only [integral_pow]
  ring

private theorem integral_sub_left (s h : ℝ) : ∫ t in s..s + h, (t - s) = h ^ 2 / 2 := by
  rw [intervalIntegral.integral_comp_sub_right (fun t => t) s]
  simp only [integral_id]
  ring

private theorem arith_bound {lam LG V Δ U nw nu nc am : ℝ} (hLG : 0 ≤ LG) (hV : 0 ≤ V)
    (nw0 : 0 ≤ nw) (nu0 : 0 ≤ nu) (nc0 : 0 ≤ nc) (am0 : 0 ≤ am) (hc : nc ≤ V)
    (e : lam * U - LG * nw * nc * nc - 2 * (LG * nw * nc * nu) - 2 * (LG * (am * nc) * nc * nu) ≤
      Δ) :
    lam * U - LG * V ^ 2 * nw - 2 * LG * V * (nw * nu) - 2 * LG * V ^ 2 * (am * nu) ≤ Δ := by
  have cc : nc * nc ≤ V ^ 2 := by
    rw [pow_two]
    exact mul_le_mul hc hc nc0 hV
  have b1 : LG * nw * nc * nc ≤ LG * V ^ 2 * nw := by
    have := mul_le_mul_of_nonneg_left cc (mul_nonneg hLG nw0)
    linarith [show LG * nw * nc * nc = LG * nw * (nc * nc) by ring,
      show LG * V ^ 2 * nw = LG * nw * V ^ 2 by ring]
  have b2 : LG * nw * nc * nu ≤ LG * V * (nw * nu) := by
    have := mul_le_mul_of_nonneg_left hc (mul_nonneg (mul_nonneg hLG nw0) nu0)
    linarith [show LG * nw * nc * nu = LG * nw * nu * nc by ring,
      show LG * V * (nw * nu) = LG * nw * nu * V by ring]
  have b3 : LG * (am * nc) * nc * nu ≤ LG * V ^ 2 * (am * nu) := by
    have := mul_le_mul_of_nonneg_left cc (mul_nonneg (mul_nonneg hLG am0) nu0)
    linarith [show LG * (am * nc) * nc * nu = LG * am * nu * (nc * nc) by ring,
      show LG * V ^ 2 * (am * nu) = LG * am * nu * V ^ 2 by ring]
  linarith

/-- The last step of the comparison: solve `λ W² ≤ L V² A + 2 L V B + 2 L V² C` after the
Cauchy and Schwarz bounds on `A`, `B`, `C` and the endpoint Poincare bound `P ≤ h² W² / 2`. -/
private theorem solve_bound {lam LG V h W2 A B Cm P : ℝ} (hh : 0 < h) (hLG : 0 ≤ LG)
    (hV : 0 ≤ V) (W2nn : 0 ≤ W2)
    (lowerInt : lam * W2 - LG * V ^ 2 * A - 2 * LG * V * B - 2 * LG * V ^ 2 * Cm ≤ 0)
    (Pb : P ≤ h ^ 2 / 2 * W2) (csA : A ^ 2 ≤ P * h) (csB : B ^ 2 ≤ P * W2)
    (csC : Cm ^ 2 ≤ h ^ 3 / 12 * W2) (small : Real.sqrt 2 * LG * V * h < lam) :
    W2 ≤ ((1 / Real.sqrt 2 + 1 / Real.sqrt 3) * LG * V ^ 2 /
      (lam - Real.sqrt 2 * LG * V * h)) ^ 2 * h ^ 3 := by
  set S2 := Real.sqrt 2
  set S3 := Real.sqrt 3
  set Sh := Real.sqrt h
  set W := Real.sqrt W2
  have s2 : S2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have s3 : S3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have sh : Sh ^ 2 = h := Real.sq_sqrt hh.le
  have sw : W ^ 2 = W2 := Real.sq_sqrt W2nn
  have s2p : 0 < S2 := Real.sqrt_pos.2 (by norm_num)
  have s3p : 0 < S3 := Real.sqrt_pos.2 (by norm_num)
  have shp : 0 < Sh := Real.sqrt_pos.2 hh
  have Wn : 0 ≤ W := Real.sqrt_nonneg _
  have Ab : A ≤ h * Sh * W / S2 := by
    refine (le_abs_self A).trans (abs_le_of_sq_le_sq ?_ (by positivity))
    calc A ^ 2 ≤ P * h := csA
      _ ≤ (h ^ 2 / 2 * W2) * h := mul_le_mul_of_nonneg_right Pb hh.le
      _ = (h * Sh * W / S2) ^ 2 := by
        rw [div_pow, mul_pow, mul_pow, sh, sw, s2]
        ring
  have Bb : B ≤ h * W2 / S2 := by
    refine (le_abs_self B).trans (abs_le_of_sq_le_sq ?_ (by positivity))
    calc B ^ 2 ≤ P * W2 := csB
      _ ≤ (h ^ 2 / 2 * W2) * W2 := mul_le_mul_of_nonneg_right Pb W2nn
      _ = (h * W2 / S2) ^ 2 := by
        rw [div_pow, mul_pow, s2]
        ring
  have Cb : Cm ≤ h * Sh * W / (2 * S3) := by
    refine (le_abs_self Cm).trans (abs_le_of_sq_le_sq ?_ (by positivity))
    calc Cm ^ 2 ≤ h ^ 3 / 12 * W2 := csC
      _ = (h * Sh * W / (2 * S3)) ^ 2 := by
        rw [div_pow, mul_pow, mul_pow, mul_pow, sh, sw, s3]
        ring
  set K₀ := (1 / S2 + 1 / S3) * LG * V ^ 2
  have den : 0 < lam - S2 * LG * V * h := by linarith
  have h1 : LG * V ^ 2 * A ≤ LG * V ^ 2 * (h * Sh * W / S2) :=
    mul_le_mul_of_nonneg_left Ab (by positivity)
  have h2 : 2 * LG * V * B ≤ 2 * LG * V * (h * W2 / S2) :=
    mul_le_mul_of_nonneg_left Bb (by positivity)
  have h3 : 2 * LG * V ^ 2 * Cm ≤ 2 * LG * V ^ 2 * (h * Sh * W / (2 * S3)) :=
    mul_le_mul_of_nonneg_left Cb (by positivity)
  have e2 : 2 * LG * V * (h * W2 / S2) = S2 * LG * V * h * W2 := by
    field_simp
    rw [s2]
    ring
  have e3 : LG * V ^ 2 * (h * Sh * W / S2) + 2 * LG * V ^ 2 * (h * Sh * W / (2 * S3)) =
      K₀ * h * Sh * W := by
    simp only [K₀]
    field_simp
  have main : (lam - S2 * LG * V * h) * (W * W) ≤ K₀ * h * Sh * W := by
    rw [← pow_two, sw]
    linarith
  rw [← sw]
  rcases Wn.eq_or_lt with hW | hW
  · calc W ^ 2 = 0 := by rw [← hW]; ring
      _ ≤ _ := by positivity
  · have hW' : (lam - S2 * LG * V * h) * W ≤ K₀ * h * Sh := by
      have := main
      rw [← mul_assoc] at this
      exact le_of_mul_le_mul_right this hW
    have Wle : W ≤ K₀ / (lam - S2 * LG * V * h) * (h * Sh) := by
      rw [div_mul_eq_mul_div, le_div_iff₀ den]
      linarith
    have hS : (h * Sh) ^ 2 = h ^ 3 := by
      rw [mul_pow, sh]
      ring
    calc W ^ 2 ≤ (K₀ / (lam - S2 * LG * V * h) * (h * Sh)) ^ 2 := by gcongr
      _ = (K₀ / (lam - S2 * LG * V * h)) ^ 2 * h ^ 3 := by rw [mul_pow, hS]

/-! ## The comparison -/

section Comparison

variable {G : SlabMetric} {K : Set Coord} {lam Lam LG : ℝ} {r : ℝ → Coord} {a b : ℝ}

/-- An admissible path is admissible on every subslab. -/
theorem Admissible.sub (hr : Admissible G K a b r) {s t : ℝ} (hs : a ≤ s) (hst : s ≤ t)
    (ht : t ≤ b) : Admissible G K s t r := by
  have hab : a ≤ b := hs.trans (hst.trans ht)
  refine ⟨PotentialLower.AC.mono hr.ac ?_, fun u hu => hr.mem u ⟨hs.trans hu.1, hu.2.trans ht⟩,
    ae_restrict_of_ae_restrict_of_subset (Ioc_subset_Ioc hs ht) hr.forward,
    hr.finite.mono_set (Ioc_subset_Ioc hs ht), hst⟩
  rw [uIcc_of_le hst, uIcc_of_le hab]
  exact Icc_subset_Icc hs ht

/-- **R2, chord comparison.** Let `r` be a slab minimizer on `[a, b]` in a convex `K`, with
`G` elliptic and `L`-Lipschitz on `K`, `L ≥ 0`, and `|r'| ≤ V` almost everywhere on `[a, b]`,
`V ≥ 0`. On every `[s, s + h] ⊆ [a, b]` with `h > 0` and `√2 L V h < λ`, the velocity deviates
from its mean
`(r(s + h) - r(s)) / h` by at most `C h^{3/2}` in `L²`,
`C = (1/√2 + 1/√3) L V² / (λ - √2 L V h)`. No convexity of `f` in the state is assumed. -/
theorem Minimizer.chord_comparison (hG : Elliptic G K lam Lam) (hK : Convex ℝ K)
    (hLip : LipschitzMetric G K LG) (hLG : 0 ≤ LG) (hr : Minimizer G K a b r) {V : ℝ}
    (hV : 0 ≤ V) (hspeed : ∀ᵐ t ∂volume.restrict (Ioc a b), sqNorm (rate r t) ≤ V ^ 2)
    {s h : ℝ} (hh : 0 < h) (hs : a ≤ s) (hsb : s + h ≤ b)
    (small : Real.sqrt 2 * LG * V * h < lam) :
    ∫ t in s..s + h, sqNorm (rate r t - (1 / h) • (r (s + h) - r s)) ≤
      ((1 / Real.sqrt 2 + 1 / Real.sqrt 3) * LG * V ^ 2 /
        (lam - Real.sqrt 2 * LG * V * h)) ^ 2 * h ^ 3 := by
  have adm := hr.admissible
  have hsh : s < s + h := by linarith
  have hab : a ≤ b := hs.trans (hsh.le.trans hsb)
  have admS := adm.sub hs hsh.le hsb
  set c : Coord := (1 / h) • (r (s + h) - r s) with hc
  set q := chord (r s) (r (s + h)) s (s + h) with hq
  set m := s + h / 2 with hm
  set z := q m with hz
  have pS := adm.mem s ⟨hs, hsh.le.trans hsb⟩
  have pE := adm.mem (s + h) ⟨hs.trans hsh.le, hsb⟩
  have inc := admS.increment_nonneg hsh.le
  obtain ⟨qadm, -⟩ := chord_admissible hG hK pS pE
    ⟨by linarith [inc.1], by linarith [inc.2]⟩ hsh
  have qrate : ∀ t, rate q t = c := by
    intro t
    rw [hq, rate_chord]
    ext <;> simp only [hc, Prod.smul_fst, Prod.smul_snd, Prod.fst_sub, Prod.snd_sub,
      smul_eq_mul, add_sub_cancel_left] <;> ring
  have qmem : ∀ t ∈ Icc s (s + h), q t ∈ K := fun t ht => chord_mem hK pS pE hsh ht
  have zmem : z ∈ K := qmem m ⟨by linarith, by linarith⟩
  have qz : ∀ t, q t - z = (t - m) • c := by
    intro t
    ext <;> simp only [hz, hq, chord, hc, hm, Prod.smul_fst, Prod.smul_snd, Prod.fst_sub,
      Prod.snd_sub, smul_eq_mul, add_sub_cancel_left] <;> field_simp <;> ring
  have cmp : G.action r s (s + h) ≤ G.action q s (s + h) :=
    hr.sub_minimal qadm hs hsh.le hsb (chord_left _ _) (chord_right _ _ hsh)
  -- Integrability on the subslab.
  obtain ⟨sq₁, sq₂⟩ := admS.rate_sq hG hsh.le
  have d₁ := admS.ac.first.intervalIntegrable_deriv
  have d₂ := admS.ac.second.intervalIntegrable_deriv
  have spS : ∀ᵐ t ∂volume.restrict (Ioc s (s + h)), sqNorm (rate r t) ≤ V ^ 2 :=
    ae_restrict_of_ae_restrict_of_subset (Ioc_subset_Ioc hs hsb) hspeed
  have speedInt : ∫ t in s..s + h, sqNorm (rate r t) ≤ V ^ 2 * h := by
    have hi : IntegrableOn (fun t => sqNorm (rate r t)) (Ioc s (s + h)) :=
      (intervalIntegrable_iff_integrableOn_Ioc_of_le hsh.le).1 (sq₁.add sq₂)
    rw [intervalIntegral.integral_of_le hsh.le]
    calc ∫ t in Ioc s (s + h), sqNorm (rate r t) ≤ ∫ _ in Ioc s (s + h), V ^ 2 :=
          setIntegral_mono_ae_restrict hi (integrableOn_const (by simp [Real.volume_Ioc])) spS
      _ = V ^ 2 * h := by
          rw [setIntegral_const, measureReal_def, Real.volume_Ioc,
            ENNReal.toReal_ofReal (by linarith), smul_eq_mul, add_sub_cancel_left, mul_comm]
  -- `|c| ≤ V`.
  have incr₁ : ∫ t in s..s + h, (rate r t).1 = h * c.1 := by
    simp only [rate, hc, Prod.smul_fst, Prod.fst_sub, smul_eq_mul]
    rw [admS.ac.first.integral_deriv_eq_sub]
    field_simp
  have incr₂ : ∫ t in s..s + h, (rate r t).2 = h * c.2 := by
    simp only [rate, hc, Prod.smul_snd, Prod.snd_sub, smul_eq_mul]
    rw [admS.ac.second.integral_deriv_eq_sub]
    field_simp
  have cV : sqNorm c ≤ V ^ 2 := by
    have cs₁ := sq_integral_mul_le hsh.le d₁ (intervalIntegrable_const (c := (1 : ℝ))) sq₁
      intervalIntegrable_const
    have cs₂ := sq_integral_mul_le hsh.le d₂ (intervalIntegrable_const (c := (1 : ℝ))) sq₂
      intervalIntegrable_const
    simp only [mul_one, one_pow, intervalIntegral.integral_const, smul_eq_mul,
      add_sub_cancel_left] at cs₁ cs₂
    have e₁ : ∫ t in s..s + h, deriv (fun u => (r u).1) t = h * c.1 := incr₁
    have e₂ : ∫ t in s..s + h, deriv (fun u => (r u).2) t = h * c.2 := incr₂
    rw [e₁] at cs₁
    rw [e₂] at cs₂
    have tot : (∫ t in s..s + h, (rate r t).1 ^ 2) + ∫ t in s..s + h, (rate r t).2 ^ 2 ≤
        V ^ 2 * h := by
      rw [← intervalIntegral.integral_add sq₁ sq₂]
      exact speedInt
    simp only [rate] at tot
    simp only [sqNorm]
    have : h ^ 2 * (c.1 ^ 2 + c.2 ^ 2) ≤ h ^ 2 * V ^ 2 := by nlinarith
    exact le_of_mul_le_mul_left this (by positivity)
  have cn : norm2 c ≤ V := by
    rw [norm2, ← Real.sqrt_sq hV]
    exact Real.sqrt_le_sqrt cV
  -- The deviation `u`, the gap `w`, and their integrability.
  set u : ℝ → Coord := fun t => rate r t - c with hu
  set w : ℝ → Coord := fun t => r t - q t with hw
  have uInt₁ : IntervalIntegrable (fun t => (u t).1) volume s (s + h) :=
    d₁.sub intervalIntegrable_const
  have uInt₂ : IntervalIntegrable (fun t => (u t).2) volume s (s + h) :=
    d₂.sub intervalIntegrable_const
  have usq (i : Bool) : IntervalIntegrable (fun t => if i then (u t).1 ^ 2 else (u t).2 ^ 2)
      volume s (s + h) := by
    cases i
    · have e : (fun t => if false = true then (u t).1 ^ 2 else (u t).2 ^ 2) =
          fun t => (rate r t).2 ^ 2 - 2 * c.2 * (rate r t).2 + c.2 ^ 2 := by
        funext t
        simp only [Bool.false_eq_true, if_false, hu, Prod.snd_sub]
        ring
      rw [e]
      exact (sq₂.sub (d₂.const_mul _)).add intervalIntegrable_const
    · have e : (fun t => if true = true then (u t).1 ^ 2 else (u t).2 ^ 2) =
          fun t => (rate r t).1 ^ 2 - 2 * c.1 * (rate r t).1 + c.1 ^ 2 := by
        funext t
        simp only [if_true, hu, Prod.fst_sub]
        ring
      rw [e]
      exact (sq₁.sub (d₁.const_mul _)).add intervalIntegrable_const
  have u1sq : IntervalIntegrable (fun t => (u t).1 ^ 2) volume s (s + h) := by
    simpa using usq true
  have u2sq : IntervalIntegrable (fun t => (u t).2 ^ 2) volume s (s + h) := by
    simpa using usq false
  have U2int : IntervalIntegrable (fun t => sqNorm (u t)) volume s (s + h) := u1sq.add u2sq
  have umeas : AEStronglyMeasurable (fun t => sqNorm (u t)) (volume.restrict (Ι s (s + h))) := by
    rw [intervalIntegrable_iff] at U2int
    exact U2int.aestronglyMeasurable
  have Unint : IntervalIntegrable (fun t => norm2 (u t)) volume s (s + h) := by
    refine ((U2int.add (intervalIntegrable_const (c := (1 : ℝ)))).div_const 2).mono_fun' ?_
      (ae_of_all _ fun t => ?_)
    · exact (umeas.aemeasurable.sqrt).aestronglyMeasurable
    · show ‖norm2 (u t)‖ ≤ (sqNorm (u t) + 1) / 2
      rw [Real.norm_eq_abs, abs_of_nonneg (norm2_nonneg _), ← norm2_sq]
      nlinarith [sq_nonneg (norm2 (u t) - 1)]
  have rcont : ContinuousOn r (uIcc s (s + h)) := ac_continuousOn admS.ac
  have qcont : Continuous q :=
    (continuous_iff_continuousAt.2 fun t => (chord_hasDerivAt₁ _ _ _ _ t).continuousAt).prodMk
      (continuous_iff_continuousAt.2 fun t => (chord_hasDerivAt₂ _ _ _ _ t).continuousAt)
  have wcont : ContinuousOn (fun t => norm2 (w t)) (uIcc s (s + h)) := by
    have : ContinuousOn w (uIcc s (s + h)) := rcont.sub qcont.continuousOn
    simp only [norm2, sqNorm]
    exact (((continuous_fst.comp_continuousOn this).pow 2).add
      ((continuous_snd.comp_continuousOn this).pow 2)).sqrt
  have Wnint : IntervalIntegrable (fun t => norm2 (w t)) volume s (s + h) :=
    wcont.intervalIntegrable
  have W2int : IntervalIntegrable (fun t => sqNorm (w t)) volume s (s + h) := by
    refine (wcont.pow 2).intervalIntegrable.congr fun t _ => ?_
    exact norm2_sq _
  have WUint : IntervalIntegrable (fun t => norm2 (w t) * norm2 (u t)) volume s (s + h) :=
    Unint.continuousOn_mul wcont
  have mcont : ContinuousOn (fun t : ℝ => |t - m|) (uIcc s (s + h)) := by fun_prop
  have MUint : IntervalIntegrable (fun t => |t - m| * norm2 (u t)) volume s (s + h) :=
    Unint.continuousOn_mul mcont
  have Erint := energy_intervalIntegrable hsh.le admS
  have Eqint := energy_intervalIntegrable hsh.le qadm
  set α := G.g₁₁ z * c.1 + G.g₁₂ z * c.2
  set β := G.g₁₂ z * c.1 + G.g₂₂ z * c.2
  have formLin : ∀ t, 2 * G.form z c (u t) = 2 * (α * (u t).1 + β * (u t).2) := by
    intro t
    simp only [SlabMetric.form, α, β]
    ring
  have Fint : IntervalIntegrable (fun t => 2 * G.form z c (u t)) volume s (s + h) := by
    simp only [formLin]
    exact ((uInt₁.const_mul α).add (uInt₂.const_mul β)).const_mul 2
  have Fzero : ∫ t in s..s + h, 2 * G.form z c (u t) = 0 := by
    simp only [formLin]
    rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_add (uInt₁.const_mul α)
      (uInt₂.const_mul β), intervalIntegral.integral_const_mul,
      intervalIntegral.integral_const_mul]
    simp only [hu, Prod.fst_sub, Prod.snd_sub]
    rw [intervalIntegral.integral_sub (f := fun x => (rate r x).1) d₁ intervalIntegrable_const,
      intervalIntegral.integral_sub (f := fun x => (rate r x).2) d₂ intervalIntegrable_const]
    simp only [intervalIntegral.integral_const, smul_eq_mul, add_sub_cancel_left]
    rw [incr₁, incr₂]
    ring
  -- Integrated expansion.
  set W2 := ∫ t in s..s + h, sqNorm (u t) with hW2
  set A := ∫ t in s..s + h, norm2 (w t) with hA
  set B := ∫ t in s..s + h, norm2 (w t) * norm2 (u t) with hB
  set Cm := ∫ t in s..s + h, |t - m| * norm2 (u t) with hCm
  have lowerInt : lam * W2 - LG * V ^ 2 * A - 2 * LG * V * B - 2 * LG * V ^ 2 * Cm ≤ 0 := by
    have mono := intervalIntegral.integral_mono_on hsh.le
      ((((U2int.const_mul lam).sub (Wnint.const_mul (LG * V ^ 2))).sub
        (WUint.const_mul (2 * LG * V))).sub (MUint.const_mul (2 * LG * V ^ 2)))
      ((Erint.sub Eqint).sub Fint) fun t ht => by
        have e := expansion_lower hG hLip (admS.mem t ht) (qmem t ht) zmem c (u t)
        have ru : c + u t = rate r t := by simp only [hu]; abel
        rw [ru, qz t, norm2_smul (t - m) c] at e
        rw [qrate t]
        exact arith_bound hLG hV (norm2_nonneg _) (norm2_nonneg _) (norm2_nonneg c)
          (abs_nonneg _) cn e
    rw [intervalIntegral.integral_sub ((Erint.sub Eqint)) Fint,
      intervalIntegral.integral_sub Erint Eqint, Fzero,
      intervalIntegral.integral_sub (((U2int.const_mul lam).sub
        (Wnint.const_mul (LG * V ^ 2))).sub (WUint.const_mul (2 * LG * V)))
        (MUint.const_mul (2 * LG * V ^ 2)),
      intervalIntegral.integral_sub ((U2int.const_mul lam).sub (Wnint.const_mul (LG * V ^ 2)))
        (WUint.const_mul (2 * LG * V)),
      intervalIntegral.integral_sub (U2int.const_mul lam) (Wnint.const_mul (LG * V ^ 2)),
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul] at mono
    have : G.action r s (s + h) - G.action q s (s + h) ≤ 0 := by linarith
    simp only [SlabMetric.action] at this
    linarith
  -- Poincare: `∫ |w|² ≤ (h²/2) ∫ |u|²`.
  have wpt : ∀ t ∈ Icc s (s + h), sqNorm (w t) ≤ (t - s) * W2 := by
    intro t ht
    have sub : uIcc s t ⊆ uIcc s (s + h) := by
      rw [uIcc_of_le ht.1, uIcc_of_le hsh.le]
      exact Icc_subset_Icc le_rfl ht.2
    have i₁ : ∫ v in s..t, (rate r v).1 = (r t).1 - (r s).1 :=
      (admS.ac.first.mono sub).integral_deriv_eq_sub
    have i₂ : ∫ v in s..t, (rate r v).2 = (r t).2 - (r s).2 :=
      (admS.ac.second.mono sub).integral_deriv_eq_sub
    have w₁ : (w t).1 = ∫ v in s..t, (u v).1 := by
      simp only [hw, hu, hq, chord, Prod.fst_sub, hc, Prod.smul_fst, smul_eq_mul]
      rw [intervalIntegral.integral_sub (f := fun v => (rate r v).1) (d₁.mono_set sub)
        intervalIntegrable_const, i₁, intervalIntegral.integral_const, smul_eq_mul,
        add_sub_cancel_left]
      field_simp
      ring
    have w₂ : (w t).2 = ∫ v in s..t, (u v).2 := by
      simp only [hw, hu, hq, chord, Prod.snd_sub, hc, Prod.smul_snd, smul_eq_mul]
      rw [intervalIntegral.integral_sub (f := fun v => (rate r v).2) (d₂.mono_set sub)
        intervalIntegrable_const, i₂, intervalIntegral.integral_const, smul_eq_mul,
        add_sub_cancel_left]
      field_simp
      ring
    have cs₁ := sq_integral_mul_le ht.1 (uInt₁.mono_set sub)
      (intervalIntegrable_const (c := (1 : ℝ))) (u1sq.mono_set sub) intervalIntegrable_const
    have cs₂ := sq_integral_mul_le ht.1 (uInt₂.mono_set sub)
      (intervalIntegrable_const (c := (1 : ℝ))) (u2sq.mono_set sub) intervalIntegrable_const
    simp only [mul_one, one_pow, intervalIntegral.integral_const, smul_eq_mul] at cs₁ cs₂
    have mono₁ : ∫ v in s..t, (u v).1 ^ 2 ≤ ∫ v in s..s + h, (u v).1 ^ 2 :=
      intervalIntegral.integral_mono_interval le_rfl ht.1 ht.2
        (ae_of_all _ fun _ => sq_nonneg _) u1sq
    have mono₂ : ∫ v in s..t, (u v).2 ^ 2 ≤ ∫ v in s..s + h, (u v).2 ^ 2 :=
      intervalIntegral.integral_mono_interval le_rfl ht.1 ht.2
        (ae_of_all _ fun _ => sq_nonneg _) u2sq
    have split : W2 = (∫ v in s..s + h, (u v).1 ^ 2) + ∫ v in s..s + h, (u v).2 ^ 2 := by
      rw [hW2, ← intervalIntegral.integral_add u1sq u2sq]
      rfl
    simp only [sqNorm]
    rw [w₁, w₂, split]
    have ts : 0 ≤ t - s := by linarith [ht.1]
    nlinarith [mul_le_mul_of_nonneg_left mono₁ ts, mul_le_mul_of_nonneg_left mono₂ ts]
  have Pbound : ∫ t in s..s + h, sqNorm (w t) ≤ h ^ 2 / 2 * W2 := by
    have := intervalIntegral.integral_mono_on hsh.le W2int
      (((continuous_sub_right s).intervalIntegrable s (s + h)).mul_const W2) wpt
    rwa [intervalIntegral.integral_mul_const, integral_sub_left] at this
  -- Cauchy and Schwarz three times, then solve the quadratic inequality.
  have W2nn : 0 ≤ W2 := intervalIntegral.integral_nonneg hsh.le fun t _ => sqNorm_nonneg _
  have csA := sq_integral_mul_le hsh.le Wnint (intervalIntegrable_const (c := (1 : ℝ)))
    ((wcont.pow 2).intervalIntegrable) intervalIntegrable_const
  have csB := sq_integral_mul_le hsh.le Wnint Unint ((wcont.pow 2).intervalIntegrable)
    (U2int.congr fun t _ => (norm2_sq (u t)).symm)
  have csC := sq_integral_mul_le hsh.le mcont.intervalIntegrable Unint
    ((mcont.pow 2).intervalIntegrable) (U2int.congr fun t _ => (norm2_sq (u t)).symm)
  simp only [mul_one, one_pow, intervalIntegral.integral_const, smul_eq_mul, add_sub_cancel_left,
    norm2_sq, sq_abs] at csA csB csC
  rw [integral_sq_sub_mid s h m hm] at csC
  exact solve_bound hh hLG hV W2nn lowerInt Pbound csA csB csC small

end Comparison

end

end Navier.HangingFaceFluxSource.RT0Episode.ActionLedger.SlabRegularity

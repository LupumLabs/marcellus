import Navier.HangingFaceFlux.RepairContract.FiniteComparison.TailCoupling.DirectionalSpectralMass

/-! A signed gradient pairing of an exterior trial mode gives a lower
bound on the tail of the continuum gradient projection of the registered probe. -/

namespace Navier.HangingFaceFlux.RepairContract.FiniteComparison.TailCoupling.GradientTailBound

noncomputable section

open Submodule

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- The true squared continuum gradient energy outside the broken trial space. -/
def tail (V W : Submodule ℝ H) [V.HasOrthogonalProjection] [W.HasOrthogonalProjection] (b : H) : ℝ :=
  ‖Vᗮ.starProjection (W.starProjection b)‖^2

private theorem projection_pair (W : Submodule ℝ H) [W.HasOrthogonalProjection] (e : H) :
    inner ℝ (W.starProjection e) e = ‖W.starProjection e‖^2 := by
  rw [← real_inner_self_eq_norm_sq, W.inner_starProjection_left_eq_right,
    W.inner_starProjection_left_eq_right, W.starProjection_eq_self_iff.mpr (W.starProjection_apply_mem e)]

/-- A first Cauchy inequality uses the gradient g. A second uses the same e
as an exterior trial test. The remainder can reduce the signed pairing. -/
theorem pairing_tail (V W : Submodule ℝ H) [V.HasOrthogonalProjection] [W.HasOrthogonalProjection]
    (b e g h : H) (he : e ∈ Vᗮ) (hg : g ∈ W)
    (action : W.starProjection b = -W.starProjection e - W.starProjection h)
    {t a r d : ℝ} (ht : 0 < t) (ha : 0 < a) (hr : 0 ≤ r)
    (gnorm : ‖g‖ ≤ t) (pair : t^2*r ≤ inner ℝ e g)
    (leak : ‖e‖^2 ≤ a*t^2) (bulk : ‖h‖ ≤ t*d) :
    t^2/a*r^2*(max 0 (r-d))^2 ≤ tail V W b := by
  let v := Vᗮ.starProjection (W.starProjection b)
  let u := W.starProjection e
  have gpair : inner ℝ e g = inner ℝ u g := by
    rw [W.inner_starProjection_left_eq_right, W.starProjection_eq_self_iff.mpr hg]
  have tr : t*r ≤ ‖u‖ := by
    apply le_of_mul_le_mul_right (a := t)
    · calc
        (t*r)*t = t^2*r := by ring
        _ ≤ inner ℝ e g := pair
        _ = inner ℝ u g := gpair
        _ ≤ ‖u‖*‖g‖ := real_inner_le_norm ..
        _ ≤ ‖u‖*t := mul_le_mul_of_nonneg_left gnorm (norm_nonneg _)
    · exact ht
  have vpair : inner ℝ v e = -‖u‖^2 - inner ℝ h u := by
    rw [Vᗮ.inner_starProjection_left_eq_right, Vᗮ.starProjection_eq_self_iff.mpr he,
      action, inner_sub_left, inner_neg_left, projection_pair, W.inner_starProjection_left_eq_right]
  have hu : ‖u‖*(‖u‖-‖h‖) ≤ ‖v‖*‖e‖ := by
    have hm := (neg_le_abs (inner ℝ v e)).trans (abs_real_inner_le_norm v e)
    have hn := (neg_le_abs (inner ℝ h u)).trans (abs_real_inner_le_norm h u)
    nlinarith only [hm,hn,vpair]
  have pos : (t*r)*(t*max 0 (r-d)) ≤ ‖v‖*‖e‖ := by
    rcases le_total r d with hd|hd
    · rw [max_eq_left (sub_nonpos.mpr hd), mul_zero, mul_zero]
      positivity
    · rw [max_eq_right (sub_nonneg.mpr hd)]
      apply le_trans _ hu
      exact mul_le_mul tr (by nlinarith only [tr, bulk]) (mul_nonneg ht.le (sub_nonneg.mpr hd)) (norm_nonneg _)
  have en : ‖e‖ ≤ Real.sqrt a * t := by
    apply le_of_sq_le_sq _ (by positivity)
    rwa [mul_pow, Real.sq_sqrt ha.le]
  have bound : t*r*max 0 (r-d) ≤ Real.sqrt a * ‖v‖ := by
    apply le_of_mul_le_mul_left (a := t)
    · calc
        t*(t*r*max 0 (r-d)) = (t*r)*(t*max 0 (r-d)) := by ring
        _ ≤ ‖v‖*‖e‖ := pos
        _ ≤ ‖v‖*(Real.sqrt a*t) := mul_le_mul_of_nonneg_left en (norm_nonneg _)
        _ = t*(Real.sqrt a*‖v‖) := by ring
    · exact ht
  have sq := pow_le_pow_left₀ (mul_nonneg (mul_nonneg ht.le hr) (le_max_left ..)) bound 2
  rw [mul_pow, mul_pow, mul_pow, Real.sq_sqrt ha.le] at sq
  change t^2/a*r^2*(max 0 (r-d))^2 ≤ ‖v‖^2
  rw [show t^2/a*r^2*(max 0 (r-d))^2 = (t^2*r^2*(max 0 (r-d))^2)/a by ring]
  exact (div_le_iff₀ ha).mpr (by linarith only [sq])

/-- The total probe energy follows from its pairing with the same gradient. -/
theorem pairing_energy (b g : H) {t r : ℝ} (ht : 0 < t) (hr : 0 ≤ r)
    (hg : ‖g‖ ≤ t) (h : t^2*r ≤ -inner ℝ b g) : t^2*r^2 ≤ ‖b‖^2 := by
  have hp : t*r ≤ ‖b‖ := by
    apply le_of_mul_le_mul_right (a := t)
    · calc
        (t*r)*t = t^2*r := by ring
        _ ≤ -inner ℝ b g := h
        _ ≤ ‖b‖*‖g‖ := (neg_le_abs _).trans (abs_real_inner_le_norm ..)
        _ ≤ ‖b‖*t := mul_le_mul_of_nonneg_left hg (norm_nonneg _)
    · exact ht
  simpa only [mul_pow] using pow_le_pow_left₀ (mul_nonneg ht.le hr) hp 2

/-- The half bulk perturbation changes the squared tail by at most a mixed
term and its own square. Both projections are contractions in the same metric. -/
theorem leakage_error (V W : Submodule ℝ H) [V.HasOrthogonalProjection] [W.HasOrthogonalProjection]
    (b e h : H) (action : W.starProjection b = -W.starProjection e - W.starProjection h) :
    |tail V W b - tail V W e| ≤ (2*‖e‖+‖h‖)*‖h‖ := by
  let P := Vᗮ.starProjection.comp W.starProjection
  have normP (x : H) : ‖P x‖ ≤ ‖x‖ :=
    (Vᗮ.norm_starProjection_apply_le _).trans (W.norm_starProjection_apply_le _)
  have heq : P b = -(P e+P h) := by
    change Vᗮ.starProjection (W.starProjection b) = _
    rw [action,map_sub,map_neg]
    change -P e-P h = _
    abel
  have hd : |‖P e+P h‖ - ‖P e‖| ≤ ‖h‖ := by
    simpa only [add_sub_cancel_left] using (abs_norm_sub_norm_le (P e+P h) (P e)).trans
      (show ‖P e+P h-P e‖ ≤ ‖h‖ by simpa only [add_sub_cancel_left] using normP h)
  have hs : ‖P e+P h‖ + ‖P e‖ ≤ 2*‖e‖ + ‖h‖ := by
    linarith only [norm_add_le (P e) (P h),normP e,normP h]
  change |‖P b‖^2 - ‖P e‖^2| ≤ _
  rw [heq,norm_neg,sq_sub_sq,abs_mul,abs_of_nonneg (add_nonneg (norm_nonneg _) (norm_nonneg _))]
  exact mul_le_mul hs hd (abs_nonneg _) (by positivity)

/-- The coefficients are written in inverse degree so that their large-degree
limits and all denominator conditions are explicit. -/
private def axisWeight (x : ℝ) := 1 / (16*(4-x^2))
private def testEnergy (x : ℝ) := 4/((2+x)*(2-3*x)) + 8*(2-x)/(2+x)
private def relativeEnergy (x : ℝ) := 4*(2-x)/testEnergy x
private def halfBulkFraction (x : ℝ) := x/(2*(1-x))
private def relativePair (x y : ℝ) := axisWeight x*(1-y)*relativeEnergy x

def alpha (p : ℕ) := axisWeight (1/(p:ℝ))
def beta (p : ℕ) : ℝ := 1-(1/4:ℝ)^p
def nativeLower (p : ℕ) : ℝ := p*relativeEnergy (1/(p:ℝ))
def pairRatio (p : ℕ) := relativePair (1/(p:ℝ)) ((1/4:ℝ)^p)
def bulkRatio (p : ℕ) := halfBulkFraction (1/(p:ℝ))

def tailLower (p : ℕ) := nativeLower p / alpha p * pairRatio p ^ 2 *
  (max 0 (pairRatio p-bulkRatio p))^2

def probeLower (p : ℕ) := nativeLower p * pairRatio p ^ 2

private theorem inverseRange {p : ℕ} (hp : 2 ≤ p) : 0 < 1/(p:ℝ) ∧ 1/(p:ℝ) ≤ 1/2 := by
  have h : (2:ℝ) ≤ p := by exact_mod_cast hp
  exact ⟨by positivity, (div_le_div_iff₀ (by positivity) (by norm_num)).mpr (by linarith)⟩

theorem constants_pos {p : ℕ} (hp : 2 ≤ p) :
    0 < alpha p ∧ 0 < nativeLower p ∧ 0 ≤ beta p ∧ 0 ≤ pairRatio p := by
  obtain ⟨hx,hx'⟩ := inverseRange hp
  let x := 1/(p:ℝ)
  change 0 < x at hx
  change x ≤ 1/2 at hx'
  have h1 : 0 < 2-3*x := by linarith
  have h2 : 0 < 2-x := by linarith
  have ha : 0 < axisWeight x := by
    unfold axisWeight
    have hs := mul_self_le_mul_self hx.le hx'
    apply div_pos (by norm_num) (mul_pos (by norm_num) (by nlinarith only [hs]))
  have ht : 0 < testEnergy x := by unfold testEnergy; positivity
  have hE : 0 < relativeEnergy x := by unfold relativeEnergy; positivity
  have hb : 0 ≤ beta p := sub_nonneg.mpr (pow_le_one₀ (by norm_num) (by norm_num))
  refine ⟨ha, mul_pos (by exact_mod_cast (show 0 < p by omega)) hE, hb, ?_⟩
  exact mul_nonneg (mul_nonneg ha.le hb) hE.le

/-- Recover the report's unnormalized real formulas at every admissible order. -/
theorem finite_formulas {p : ℕ} (hp : 2 ≤ p) :
    alpha p = (p:ℝ)^2/(16*(4*(p:ℝ)^2-1)) ∧
    nativeLower p = 4*(2*(p:ℝ)-1) /
      (4*(p:ℝ)^2/((2*(p:ℝ)+1)*(2*(p:ℝ)-3))+8*(2*(p:ℝ)-1)/(2*(p:ℝ)+1)) ∧
    bulkRatio p = 1/(2*((p:ℝ)-1)) := by
  have h2 : (2:ℝ) ≤ p := by exact_mod_cast hp
  have h0 : (0:ℝ) < p := by linarith
  have hn : (p:ℝ) ≠ 0 := h0.ne'
  have h1 : 2*(p:ℝ)-3 ≠ 0 := by linarith
  have h'1 : 2-3*(1/(p:ℝ)) ≠ 0 := by
    have h := (inverseRange hp).2
    linarith
  have h'2 : 1-1/(p:ℝ) ≠ 0 := by linarith [(inverseRange hp).2]
  have ha : 4*(p:ℝ)^2-1 ≠ 0 := by nlinarith [sq_nonneg ((p:ℝ)-2)]
  have ha' : 4-(1/(p:ℝ))^2 ≠ 0 := by
    have hz := mul_self_le_mul_self (inverseRange hp).1.le (inverseRange hp).2
    nlinarith
  constructor
  · unfold alpha axisWeight
    field_simp
  constructor
  · have hτ : testEnergy (1/(p:ℝ)) =
        4*(p:ℝ)^2/((2*(p:ℝ)+1)*(2*(p:ℝ)-3))+8*(2*(p:ℝ)-1)/(2*(p:ℝ)+1) := by
      unfold testEnergy
      congr 1 <;> field_simp
    unfold nativeLower relativeEnergy
    rw [hτ, ← mul_div_assoc]
    congr 1
    field_simp
  · unfold bulkRatio halfBulkFraction
    field_simp

theorem order320_strict : (1/2000 : ℝ) < tailLower 321 := by
  have eps := pow_le_pow_of_le_one (by norm_num : 0 ≤ (1/4:ℝ)) (by norm_num) (show 4 ≤ 321 by decide)
  norm_num at eps
  have hr : (137/10000 : ℝ) ≤ pairRatio 321 := by
    calc
      _ ≤ (103041/6594608 : ℝ)*(1-1/256)*(29263573/32893191) := by norm_num
      _ ≤ (103041/6594608 : ℝ)*(1-(1/4)^321)*(29263573/32893191) :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (sub_le_sub_left eps 1) (by norm_num)) (by norm_num)
      _ = pairRatio 321 := by norm_num [pairRatio, relativePair, relativeEnergy, axisWeight, testEnergy]
  obtain ⟨ha, hE, _, _⟩ := constants_pos (show 2 ≤ 321 by decide)
  calc
    _ < nativeLower 321 / alpha 321 * (137/10000 : ℝ)^2 *
        (max 0 (137/10000 - bulkRatio 321))^2 := by
      norm_num [nativeLower, alpha, relativeEnergy, testEnergy, bulkRatio, halfBulkFraction, axisWeight, max_def]
    _ ≤ _ := by
      unfold tailLower
      gcongr

/-- The positive-part branch contributes no lower tail at the first admissible order. -/
theorem first_order_control : tailLower 2 = 0 ∧ 0 < probeLower 2 := by
  norm_num [tailLower, probeLower, nativeLower, alpha, relativeEnergy, testEnergy,
    pairRatio, relativePair, bulkRatio, halfBulkFraction, axisWeight, max_def]

open Filter Topology

private def lowerTailProfile (z : ℝ × ℝ) : ℝ :=
  relativeEnergy z.1 / axisWeight z.1 * relativePair z.1 z.2 ^ 2 *
    (max 0 (relativePair z.1 z.2 - halfBulkFraction z.1))^2

private def lowerProbeProfile (z : ℝ × ℝ) : ℝ := relativeEnergy z.1 * relativePair z.1 z.2 ^ 2

private def parameters (p : ℕ) : ℝ × ℝ := (1/(p:ℝ),(1/4:ℝ)^p)

private theorem parameters_tendsto : Tendsto parameters atTop (𝓝 (0,0)) := by
  exact tendsto_one_div_atTop_nhds_zero_nat.prodMk_nhds
    (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : 0 ≤ (1/4:ℝ)) (by norm_num))

private theorem tail_profile_limit : Tendsto (fun p => lowerTailProfile (parameters p)) atTop
    (𝓝 (1/472392 : ℝ)) := by
  have hc : ContinuousAt lowerTailProfile (0,0) := by
    unfold lowerTailProfile relativePair axisWeight relativeEnergy testEnergy halfBulkFraction
    fun_prop (disch := norm_num)
  have value : lowerTailProfile (0,0) = 1/472392 := by
    norm_num [lowerTailProfile, relativePair, axisWeight, relativeEnergy, testEnergy, halfBulkFraction, max_def]
  rw [← value]
  exact hc.tendsto.comp parameters_tendsto

private theorem probe_profile_limit : Tendsto (fun p => lowerProbeProfile (parameters p)) atTop
    (𝓝 (1/5832 : ℝ)) := by
  have hc : ContinuousAt lowerProbeProfile (0,0) := by
    unfold lowerProbeProfile relativePair axisWeight relativeEnergy testEnergy
    fun_prop (disch := norm_num)
  have value : lowerProbeProfile (0,0) = 1/5832 := by
    norm_num [lowerProbeProfile, relativePair, axisWeight, relativeEnergy, testEnergy]
  rw [← value]
  exact hc.tendsto.comp parameters_tendsto

private theorem orderRatio_limit : Tendsto (fun k : ℕ => ((k+1:ℕ):ℝ)/k) atTop (𝓝 1) := by
  have h := tendsto_const_nhds (x := (1:ℝ)) (f := (atTop : Filter ℕ)) |>.add
    (tendsto_one_div_atTop_nhds_zero_nat (𝕜 := ℝ))
  rw [add_zero] at h
  apply h.congr'
  filter_upwards [eventually_ge_atTop 1] with k hk
  have hk' : (0:ℝ) < k := by exact_mod_cast hk
  simp only [Nat.cast_add, Nat.cast_one]
  field_simp

/-- Limits of the explicit finite lower enclosures with the physical normalization k. -/
theorem certificate_limits :
    Tendsto (fun k : ℕ => tailLower (k+1)/(k:ℝ)) atTop (𝓝 (1/472392 : ℝ)) ∧
    Tendsto (fun k : ℕ => probeLower (k+1)/(k:ℝ)) atTop (𝓝 (1/5832 : ℝ)) := by
  have ht := orderRatio_limit.mul (tail_profile_limit.comp (tendsto_add_atTop_nat 1))
  have hb := orderRatio_limit.mul (probe_profile_limit.comp (tendsto_add_atTop_nat 1))
  rw [one_mul] at ht hb
  constructor
  · apply ht.congr
    intro k
    unfold tailLower nativeLower alpha pairRatio bulkRatio lowerTailProfile parameters
    simp only [Function.comp_apply]
    ring
  · apply hb.congr
    intro k
    unfold probeLower nativeLower pairRatio lowerProbeProfile parameters
    simp only [Function.comp_apply]
    ring


namespace FiveCell

open RangeCertificate DirectionalSpectralMass RectangularSweep
open SelectedBand.FiveCell (cutoff cutoff_centered trial)
open RectangularSweep.RT0Weak (weakKernel)

local instance (k : ℕ) : FiniteDimensional ℝ (trial k) := LinearMap.finiteDimensional_range _
local instance (k : ℕ) : FiniteDimensional ℝ (nativeQuotient k) := Submodule.finiteDimensional_inf_left _ _

/-- Complete native projection of the physical coarse top-trace Riesz vector. -/
def nativePart (k : ℕ) : PatchField := (nativeSpace k).starProjection (coarseTopRiesz k)

/-- The exact out-of-trial leakage before applying the continuum gradient projector. -/
def leakage (k : ℕ) : PatchField := (trial k)ᗮ.starProjection (centeredCutoff (nativePart k))

/-- The squared tail of the registered quotient probe after the continuum projection. -/
def gradientTail (k : ℕ) := tail (trial k) weakKernelᗮ (probe k : PatchField)

private theorem weight_le_alpha {k n : ℕ} (hk : 1 ≤ k) (hn : k ≤ n) {h : ℝ}
    (hh : h ∈ Set.Icc 0 1) : SelectedBand.CoordinateEdge.weight h n ≤ alpha (k+1) := by
  have hc : h^2 ≤ 1 := by nlinarith only [mul_nonneg (sub_nonneg.mpr hh.2) (add_nonneg hh.1 zero_le_one)]
  have hkn : (k:ℝ) ≤ n := by exact_mod_cast hn
  have hs : ((k:ℝ)+1)^2 ≤ ((n:ℝ)+1)^2 := by gcongr
  rw [SelectedBand.CoordinateEdge.weight, (finite_formulas (p := k+1) (by omega)).1]
  push_cast
  have hd : 0 < (16:ℝ)*(4*((k:ℝ)+1)^2-1) := by nlinarith [Nat.cast_nonneg (α := ℝ) k, sq_nonneg (k:ℝ)]
  calc
    _ ≤ ((n:ℝ)+1)^2/(16*(2*n+1)*(2*n+3)) := by
      apply div_le_div_of_nonneg_right _ (by positivity)
      simpa only [one_mul] using mul_le_mul_of_nonneg_right hc (sq_nonneg ((n:ℝ)+1))
    _ ≤ _ := (div_le_div_iff₀ (by positivity) hd).mpr (by nlinarith only [hs])

private def cap {k : ℕ} (s : Slot k) : ℕ := match s.2 with | .inl _ => k | .inr _ => k+1
private def side (c : Cell) : ℚ := if c=0 then 1 else 1/2

private theorem mode_leak {k : ℕ} (hk : 1 ≤ k) (s : Slot k) :
    (SelectedBand.WeightedPatch.coeff s : ℝ)^2*(slotMass (SelectedBand.WeightedPatch.bump s) : ℝ) ≤
    alpha (k+1)*(slotMass s : ℝ) := by
  have edge : SelectedBand.WeightedPatch.coeff s =
      if (degrees s.2).2 = cap s then SelectedBand.CoordinateEdge.edge (-side s.1) (degrees s.2).2 else 0 := by
    rcases s with ⟨c,⟨i,j⟩|⟨i,j⟩⟩ <;> rfl
  have degrees' : degrees (SelectedBand.WeightedPatch.bump s).2 =
      ((degrees s.2).1,(degrees s.2).2+1) := by rcases s with ⟨c,⟨i,j⟩|⟨i,j⟩⟩ <;> rfl
  have hm : (0:ℝ) ≤ (slotMass s : ℝ) := by exact_mod_cast (slotMass_pos s).le
  rw [edge]
  split
  next ht =>
    have hcap : k ≤ cap s := by rcases s with ⟨c,j|j⟩ <;> simp [cap]
    have hw : (side s.1 : ℝ) ∈ Set.Icc 0 1 := by by_cases h : s.1=0 <;> norm_num [side,h]
    apply le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_right (weight_le_alpha hk (ht ▸ hcap) hw) hm)
    simp only [SelectedBand.CoordinateEdge.edge, SelectedBand.CoordinateEdge.weight, slotMass, degrees']
    rw [show (SelectedBand.WeightedPatch.bump s).1 = s.1 by rfl]
    push_cast
    field_simp
    ring
  next =>
    have ha := (constants_pos (p := k+1) (by omega)).1
    simpa only [Rat.cast_zero,zero_pow (by decide : 2 ≠ 0),zero_mul] using mul_nonneg ha.le hm

private theorem mass_sum {ι : Type*} [Fintype ι] {k : ℕ} (f : ι → Slot k)
    (inj : Function.Injective f) (x : ι → ℝ) :
    ‖∑ i, x i • basisField (f i)‖^2 = ∑ i, (x i)^2*(slotMass (f i) : ℝ) := by
  classical
  simp only [← real_inner_self_eq_norm_sq, sum_inner,inner_sum,real_inner_smul_left,
    real_inner_smul_right,basisField_gram,inj.eq_iff]
  apply Finset.sum_congr rfl
  intro i _
  simp [mul_ite,pow_two,mul_assoc]

/-- The exact two physical cap rows give the degree-dependent leakage bound for
every broken trial field on the original five cells. The centering term is in the trial. -/
theorem cutoff_leak {k : ℕ} (hk : 1 ≤ k) {u : PatchField} (hu : u ∈ trial k) :
    ‖(trial k)ᗮ.starProjection (centeredCutoff u)‖^2 ≤ alpha (k+1)*‖u‖^2 := by
  classical
  have hz := (trial k).starProjection_orthogonal_apply_eq_zero hu
  change ‖(trial k)ᗮ.starProjection (cutoff u - (3/4:ℝ) • u)‖^2 ≤ _
  rw [map_sub,map_smul,hz,smul_zero,sub_zero]
  rcases hu with ⟨x,rfl⟩
  have inj : Function.Injective (@SelectedBand.WeightedPatch.bump k) := by
    rintro ⟨c,⟨a,b⟩|⟨a,b⟩⟩ ⟨d,⟨e,f⟩|⟨e,f⟩⟩ <;> simp [SelectedBand.WeightedPatch.bump]
  simp only [evaluate,Fintype.linearCombination_apply,map_sum,map_smul,SelectedBand.WeightedPatch.column_projection,
    smul_smul]
  rw [mass_sum _ inj, show ‖∑ s, x s • basisField s‖^2 =
    ∑ s, (x s)^2*(slotMass s : ℝ) from mass_sum id Function.injective_id x,Finset.mul_sum]
  apply Finset.sum_le_sum
  intro s _
  have h := mul_le_mul_of_nonneg_left (mode_leak hk s) (sq_nonneg (x s))
  nlinarith only [h]

theorem native_leak {k : ℕ} (hk : 1 ≤ k) :
    ‖leakage k‖^2 ≤ alpha (k+1)*‖nativePart k‖^2 :=
  cutoff_leak hk ((nativeSpace k).starProjection_apply_mem (coarseTopRiesz k)).1


/-- A single admitted scalar rotation with unit top trace gives the required
lower Riesz energy. The two premises are its actual trace pairing and energy. -/
theorem native_lower_of_test {k : ℕ} (hk : 1 ≤ k) (v : PatchField) (hv : v ∈ nativeSpace k)
    (trace : inner ℝ (coarseTopRiesz k) v = 2*Real.sqrt (2*((k+1:ℕ):ℝ)-1))
    (test : ‖v‖^2 ≤ 4*((k+1:ℕ):ℝ)^2/((2*((k+1:ℕ):ℝ)+1)*(2*((k+1:ℕ):ℝ)-3)) +
      8*(2*((k+1:ℕ):ℝ)-1)/(2*((k+1:ℕ):ℝ)+1)) :
    nativeLower (k+1) ≤ ‖nativePart k‖^2 := by
  let p : ℝ := (k+1:ℕ)
  have hp : 2 ≤ p := by dsimp [p]; exact_mod_cast (show 2 ≤ k+1 by omega)
  have hd : 0 < 2*p-3 := by linarith
  have he : 0 < 2*p-1 := by linarith
  have ht : 0 < 4*p^2/((2*p+1)*(2*p-3)) + 8*(2*p-1)/(2*p+1) := by positivity
  have hh : inner ℝ (nativePart k) v = 2 * Real.sqrt (2*p-1) := by
    rw [nativePart, (nativeSpace k).inner_starProjection_left_eq_right,
      (nativeSpace k).starProjection_eq_self_iff.mpr hv,trace]
  have c := real_inner_le_norm (nativePart k) v
  rw [hh] at c
  have h2 := pow_le_pow_left₀ (show 0 ≤ 2*Real.sqrt (2*p-1) by positivity) c 2
  rw [mul_pow,mul_pow,Real.sq_sqrt he.le] at h2
  rw [(finite_formulas (p := k+1) (by omega)).2.1]
  apply (div_le_iff₀ ht).mpr
  exact (show 4*(2*p-1) ≤ ‖nativePart k‖^2*‖v‖^2 by linarith only [h2]).trans
    (mul_le_mul_of_nonneg_left test (sq_nonneg _))

/-- The endpoint estimate on the coarse top mode and the Riesz identity
suffice for the strict upper scale of the actual native energy. -/
theorem native_upper_of_trace {k : ℕ} (w : ℝ)
    (riesz : ‖nativePart k‖^2 = 2*Real.sqrt (2*((k+1:ℕ):ℝ)-1)*w)
    (endpoint : 2*Real.sqrt ((2*((k+1:ℕ):ℝ)-1)/(2*((k+1:ℕ):ℝ)+1))*w^2 ≤ ‖nativePart k‖^2) :
    ‖nativePart k‖^2 < 4*((k+1:ℕ):ℝ) := by
  let p : ℝ := (k+1:ℕ)
  have hp : 1 ≤ p := by dsimp [p]; exact_mod_cast (show 1 ≤ k+1 by omega)
  have hm : 0 < 2*p-1 := by linarith
  have hP : 0 < 2*p+1 := by linarith
  have hs : 0 < Real.sqrt (2*p-1) := Real.sqrt_pos.mpr hm
  have hs' : 0 < Real.sqrt (2*p+1) := Real.sqrt_pos.mpr hP
  change ‖nativePart k‖^2 = 2*Real.sqrt (2*p-1)*w at riesz
  change 2*Real.sqrt ((2*p-1)/(2*p+1))*w^2 ≤ _ at endpoint
  rw [Real.sqrt_div hm.le] at endpoint
  have hw : w^2 ≤ Real.sqrt (2*p+1)*w := by
    rw [riesz] at endpoint
    have ep : (2*Real.sqrt (2*p-1)*w^2)/Real.sqrt (2*p+1) ≤ 2*Real.sqrt (2*p-1)*w := by
      convert endpoint using 1
      ring
    have hm' := (div_le_iff₀ hs').mp ep
    apply le_of_mul_le_mul_left (a := 2*Real.sqrt (2*p-1))
    · linarith only [hm',show (2*Real.sqrt (2*p-1)*w)*Real.sqrt (2*p+1) =
        (2*Real.sqrt (2*p-1))*(Real.sqrt (2*p+1)*w) by ring]
    · positivity
  have wcap : w ≤ Real.sqrt (2*p+1) := by
    by_contra! hf
    nlinarith only [hw,mul_pos (sub_pos.mpr hf) (hs'.trans hf)]
  have hc : 2*Real.sqrt (2*p-1)*Real.sqrt (2*p+1) < 4*p := by
    apply lt_of_pow_lt_pow_left₀ 2 (by positivity)
    rw [mul_pow,mul_pow,mul_pow,Real.sq_sqrt hm.le,Real.sq_sqrt hP.le]
    nlinarith
  exact (riesz.le.trans (mul_le_mul_of_nonneg_left wcap (by positivity))).trans_lt hc


private theorem probe_center (k : ℕ) :
    (probe k : PatchField) = (nativeQuotient k).starProjection (centeredCutoff (nativePart k)) := by
  change (nativeQuotient k).starProjection (cutoff (nativePart k)) = _
  have hn : nativePart k ∈ (nativeQuotient k)ᗮ :=
    Submodule.le_orthogonal_iff_le_orthogonal.mp
      (show nativeQuotient k ≤ (nativeSpace k)ᗮ from inf_le_right) ((nativeSpace k).starProjection_apply_mem _)
  simp [centeredCutoff, (nativeQuotient k).starProjection_apply_eq_zero_iff.mpr hn]

theorem probe_leakage (k : ℕ) :
    (probe k : PatchField) + leakage k =
      centeredCutoff (nativePart k) - (nativeSpace k).starProjection (centeredCutoff (nativePart k)) := by
  rw [probe_center, DegreeEdgeTransport.quotient_projection (trial k) (nativeSpace k) inf_le_left,
    leakage, (trial k).starProjection_orthogonal_val]
  abel

/-- Multiplication by the centered physical window is pointwise real. Its
pairing with the quarter turn of any broken square-integrable field vanishes. -/
theorem centered_rotation_pair (n : PatchField) :
    inner ℝ (centeredCutoff n) (Complex.I • n) = 0 := by
  rw [PiLp.inner_apply]
  apply Finset.sum_eq_zero
  intro c _
  rw [MeasureTheory.L2.inner_def]
  apply MeasureTheory.integral_eq_zero_of_ae
  filter_upwards [SelectedBand.FiveCell.cutoff_ae n c,
    MeasureTheory.Lp.coeFn_sub (cutoff n c) ((3/4:ℝ) • n c),
    MeasureTheory.Lp.coeFn_smul (3/4:ℝ) (n c), MeasureTheory.Lp.coeFn_smul Complex.I (n c)] with z hw hsub hs hr
  change inner ℝ (((cutoff n c) - (3/4:ℝ) • n c) z) ((Complex.I • n c) z) = 0
  rw [hsub, Pi.sub_apply, hw, hs, hr, Pi.smul_apply, Pi.smul_apply,
    ← sub_smul, real_inner_smul_left]
  have hz : inner ℝ (n c z) (Complex.I • n c z) = 0 := real_inner_I_smul_self ℂ (n c z)
  rw [hz, mul_zero]

/-- Physical inputs for the original order and geometry. The half bulk vector is
half the stream times the horizontal unit vector. Its norm estimate is the
auxiliary Dirichlet approximation input. The product membership uses the
zero-exterior stream. The signed pairing is the two-half interface identity. -/
structure Inputs (k : ℕ) where
  gradient : PatchField
  halfBulk : PatchField
  gradient_mem : gradient ∈ weakKernelᗮ
  gradient_norm : ‖gradient‖ = ‖nativePart k‖
  product_mem : centeredCutoff (nativePart k) + halfBulk ∈ weakKernel
  rotation_pair : inner ℝ (centeredCutoff (nativePart k)) gradient = 0
  pairing : inner ℝ (leakage k) gradient =
    alpha (k+1)*beta (k+1)/((k+1:ℕ):ℝ) * (‖nativePart k‖^2)^2
  energy : nativeLower (k+1) ≤ ‖nativePart k‖^2
  bulk : ‖halfBulk‖ ≤ ‖nativePart k‖*bulkRatio (k+1)

theorem projected_product {k : ℕ} (h : PatchField) (hprod : centeredCutoff (nativePart k)+h ∈ weakKernel) :
    weakKernelᗮ.starProjection (probe k : PatchField) =
      -weakKernelᗮ.starProjection (leakage k) - weakKernelᗮ.starProjection h := by
  have hn : (nativeSpace k).starProjection (centeredCutoff (nativePart k)) ∈ weakKernel :=
    (show nativeSpace k ≤ weakKernel from inf_le_right) ((nativeSpace k).starProjection_apply_mem _)
  have hh := weakKernel.starProjection_orthogonal_apply_eq_zero hprod
  rw [map_add, add_eq_zero_iff_eq_neg] at hh
  have hsplit := congrArg (fun x : PatchField => weakKernelᗮ.starProjection x) (probe_leakage k)
  simp only [map_add,map_sub,weakKernel.starProjection_orthogonal_apply_eq_zero hn,sub_zero,hh] at hsplit
  calc
    _ = (weakKernelᗮ.starProjection (probe k : PatchField) + weakKernelᗮ.starProjection (leakage k)) -
        weakKernelᗮ.starProjection (leakage k) := by abel
    _ = _ := by rw [hsplit]; abel

theorem probe_gradient_pair {k : ℕ} (g : PatchField) (hg : g ∈ weakKernelᗮ)
    (hrot : inner ℝ (centeredCutoff (nativePart k)) g = 0) :
    inner ℝ (probe k : PatchField) g = -inner ℝ (leakage k) g := by
  have hn : (nativeSpace k).starProjection (centeredCutoff (nativePart k)) ∈ weakKernel :=
    (show nativeSpace k ≤ weakKernel from inf_le_right) ((nativeSpace k).starProjection_apply_mem _)
  have h := congrArg (fun x : PatchField => inner ℝ x g) (probe_leakage k)
  simp only [inner_add_left,inner_sub_left,hrot,Submodule.inner_right_of_mem_orthogonal hn hg] at h
  linarith

/-- Lower enclosures for both physical quantities. A nonpositive finite tail
margin contributes exactly zero through the positive-part branch. -/
theorem lower_bounds {k : ℕ} (hk : 1 ≤ k) (v : Inputs k) :
    tailLower (k+1) ≤ gradientTail k ∧ probeLower (k+1) ≤ ‖probe k‖^2 := by
  let p := k+1
  let t := ‖nativePart k‖
  have hp : 2 ≤ p := by dsimp [p]; omega
  obtain ⟨ha,hE,hb,hr⟩ := constants_pos hp
  have ht : 0 < t := by
    have hh : 0 < t^2 := hE.trans_le v.energy
    nlinarith only [hh, norm_nonneg (nativePart k)]
  have hp0 : (0:ℝ) < p := by exact_mod_cast (show 0 < p by omega)
  have ratio : pairRatio p = alpha p*beta p/(p:ℝ)*nativeLower p := by
    unfold pairRatio relativePair alpha beta nativeLower
    field_simp
  have D : t^2*pairRatio p ≤ inner ℝ (leakage k) v.gradient := by
    rw [ratio,v.pairing]
    have h := mul_le_mul_of_nonneg_left v.energy
      (mul_nonneg (div_nonneg (mul_nonneg ha.le hb) hp0.le) (sq_nonneg t))
    change t^2*(alpha p*beta p/(p:ℝ)*nativeLower p) ≤ alpha p*beta p/(p:ℝ)*(t^2)^2
    nlinarith only [h]
  have lower := pairing_tail (trial k) weakKernelᗮ (probe k : PatchField) (leakage k) _ _
    ((trial k)ᗮ.starProjection_apply_mem _) v.gradient_mem (projected_product _ v.product_mem)
    ht ha hr v.gradient_norm.le D (native_leak hk) v.bulk
  have total := pairing_energy (probe k : PatchField) v.gradient ht hr v.gradient_norm.le
    (D.trans (by rw [probe_gradient_pair _ v.gradient_mem v.rotation_pair, neg_neg]))
  exact ⟨(mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
    (div_le_div_of_nonneg_right v.energy ha.le) (sq_nonneg _)) (sq_nonneg _)).trans lower,
    (mul_le_mul_of_nonneg_right v.energy (sq_nonneg _)).trans total⟩

theorem order320 (v : Inputs 320) :
    (1/2000 : ℝ) < gradientTail 320 ∧ (1/640000 : ℝ) < gradientTail 320 / 320 := by
  have h := order320_strict.trans_le (lower_bounds (by decide) v).1
  exact ⟨h, (lt_div_iff₀ (by norm_num)).mpr (by linarith only [h])⟩

/-- The cutoff and the half-reflection identity give both upper bounds directly
in the true physical metric. Only the native energy enters the right sides. -/
theorem upper_bounds (k : ℕ) :
    gradientTail k ≤ ‖nativePart k‖^2/64 ∧ ‖probe k‖^2 ≤ ‖nativePart k‖^2/16 := by
  let b : PatchField := probe k
  have bnorm : ‖b‖ ≤ (1/4:ℝ)*‖nativePart k‖ := by
    rw [show b = _ from probe_center k]
    exact ((nativeQuotient k).norm_starProjection_apply_le _).trans
      ((centeredCutoff.le_opNorm _).trans (mul_le_mul_of_nonneg_right cutoff_centered (norm_nonneg _)))
  have zero := (trial k).starProjection_orthogonal_apply_eq_zero (probe k).property.1
  have hh : (trial k)ᗮ.starProjection (weakKernelᗮ.starProjection b) =
      (trial k)ᗮ.starProjection (weakKernelᗮ.starProjection b - (1/2:ℝ) • b) := by
    simp only [map_sub,map_smul,show (trial k)ᗮ.starProjection b = 0 from zero,smul_zero,sub_zero]
  have tnorm : ‖(trial k)ᗮ.starProjection (weakKernelᗮ.starProjection b)‖ ≤ ‖b‖/2 := by
    rw [hh, ← DirectionalSpectralMass.centered_projection_norm weakKernelᗮ b]
    exact (trial k)ᗮ.norm_starProjection_apply_le _
  have hb := pow_le_pow_left₀ (norm_nonneg b) bnorm 2
  have ht := pow_le_pow_left₀ (norm_nonneg _) tnorm 2
  change ‖(trial k)ᗮ.starProjection (weakKernelᗮ.starProjection b)‖^2 ≤ _ ∧ ‖b‖^2 ≤ _
  constructor <;> nlinarith only [hb,ht]

theorem strict_upper {k : ℕ} (hE : ‖nativePart k‖^2 < 4*((k+1:ℕ):ℝ)) :
    gradientTail k < ((k+1:ℕ):ℝ)/16 ∧ ‖probe k‖^2 < ((k+1:ℕ):ℝ)/4 := by
  obtain ⟨ht,hb⟩ := upper_bounds k
  constructor <;> linarith

/-- Quantitative reduction from the tail of the actual probe to the
tail of its explicitly rejected polynomial modes. -/
theorem bulk_squared_error {k : ℕ} (hk : 1 ≤ k) (v : Inputs k) :
    |gradientTail k - tail (trial k) weakKernelᗮ (leakage k)| ≤
      ‖nativePart k‖^2 * (2*Real.sqrt (alpha (k+1))*bulkRatio (k+1) + bulkRatio (k+1)^2) := by
  have ht := leakage_error (trial k) weakKernelᗮ (probe k : PatchField) (leakage k) v.halfBulk
    (projected_product _ v.product_mem)
  have hn := native_leak hk
  have ha := (constants_pos (p := k+1) (by omega)).1
  have hl : ‖leakage k‖ ≤ Real.sqrt (alpha (k+1))*‖nativePart k‖ := by
    apply le_of_sq_le_sq _ (by positivity)
    rwa [mul_pow,Real.sq_sqrt ha.le]
  apply ht.trans
  calc
    _ ≤ (2*(Real.sqrt (alpha (k+1))*‖nativePart k‖)+‖nativePart k‖*bulkRatio (k+1))*
        (‖nativePart k‖*bulkRatio (k+1)) := by
      exact mul_le_mul (add_le_add (mul_le_mul_of_nonneg_left hl (by norm_num)) v.bulk)
        v.bulk (norm_nonneg _) (add_nonneg (by positivity) ((norm_nonneg _).trans v.bulk))
    _ = _ := by ring

/-- Every smaller slope eventually bounds the physical observables from below. -/
theorem eventually_linear (data : ∀ᶠ k in atTop, Nonempty (Inputs k))
    {c d : ℝ} (hc : c < 1/472392) (hd : d < 1/5832) :
    ∀ᶠ k : ℕ in atTop, c*(k:ℝ) < gradientTail k ∧ d*(k:ℝ) < ‖probe k‖^2 := by
  filter_upwards [data, eventually_ge_atTop 1,
    certificate_limits.1.eventually_const_lt hc, certificate_limits.2.eventually_const_lt hd]
    with k ⟨v⟩ hk ht he
  have hk' : (0:ℝ) < k := by exact_mod_cast hk
  exact ⟨((lt_div_iff₀ hk').mp ht).trans_le (lower_bounds hk v).1,
    ((lt_div_iff₀ hk').mp he).trans_le (lower_bounds hk v).2⟩

/-- The upper Riesz-energy estimate also bounds both normalized sequences,
so the finite-real order-theoretic liminf has the stated physical lower values. -/
theorem liminf_lower (data : ∀ᶠ k in atTop, Nonempty (Inputs k))
    (energyUpper : ∀ᶠ k : ℕ in atTop, ‖nativePart k‖^2 ≤ 4*((k+1:ℕ):ℝ)) :
    1/472392 ≤ liminf (fun k : ℕ => gradientTail k / (k:ℝ)) atTop ∧
    1/5832 ≤ liminf (fun k : ℕ => ‖probe k‖^2 / (k:ℝ)) atTop := by
  have cmp : ∀ᶠ k : ℕ in atTop, tailLower (k+1)/(k:ℝ) ≤ gradientTail k/(k:ℝ) ∧
      probeLower (k+1)/(k:ℝ) ≤ ‖probe k‖^2/(k:ℝ) := by
    filter_upwards [data, eventually_ge_atTop 1] with k ⟨v⟩ hk
    exact ⟨div_le_div_of_nonneg_right (lower_bounds hk v).1 (by positivity),
      div_le_div_of_nonneg_right (lower_bounds hk v).2 (by positivity)⟩
  have cap : ∀ᶠ k : ℕ in atTop, gradientTail k/(k:ℝ) ≤ 1 ∧ ‖probe k‖^2/(k:ℝ) ≤ 1 := by
    filter_upwards [energyUpper,eventually_ge_atTop 1] with k he hk
    have hk' : (1:ℝ) ≤ k := by exact_mod_cast hk
    push_cast at he
    have h := upper_bounds k
    constructor <;> apply (div_le_iff₀ (by positivity)).mpr <;> linarith [h.1,h.2]
  constructor
  · rw [← certificate_limits.1.liminf_eq]
    exact liminf_le_liminf (cmp.mono fun _ h => h.1) certificate_limits.1.isBoundedUnder_ge
      (isCoboundedUnder_ge_of_eventually_le atTop (cap.mono fun _ h => h.1))
  · rw [← certificate_limits.2.liminf_eq]
    exact liminf_le_liminf (cmp.mono fun _ h => h.2) certificate_limits.2.isBoundedUnder_ge
      (isCoboundedUnder_ge_of_eventually_le atTop (cap.mono fun _ h => h.2))

end FiveCell

end
end Navier.HangingFaceFlux.RepairContract.FiniteComparison.TailCoupling.GradientTailBound

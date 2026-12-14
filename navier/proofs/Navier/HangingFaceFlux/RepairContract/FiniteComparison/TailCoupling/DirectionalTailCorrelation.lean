import Navier.HangingFaceFlux.RepairContract.FiniteComparison.TailCoupling.GradientTailCertificate
import Navier.HangingFaceFlux.RepairContract.FiniteComparison.TailCoupling.GradientTailEnergy

/-! Directional observation of the native multiplication tail on an entire closed spectral band. -/

namespace Navier.HangingFaceFlux.RepairContract.FiniteComparison.TailCoupling.DirectionalTailCorrelation

noncomputable section

open RangeCertificate DirectionalSpectralMass
open GradientTailBound.FiveCell (nativePart leakage projected_product)
open SelectedBand.FiveCell (trial operator)
open RectangularSweep.RT0Weak (weakKernel)

local instance (k : ℕ) : FiniteDimensional ℝ (trial k) := LinearMap.finiteDimensional_range _
local instance (k : ℕ) : FiniteDimensional ℝ (nativeQuotient k) := Submodule.finiteDimensional_inf_left _ _

/-- All eigenspaces of the physical compression in the closed window, with full multiplicity. -/
abbrev band (k : ℕ) (a b : ℝ) := SelectedBand.space (operator k) a b

/-- The physical gradient load, returned to the quotient. -/
def load (k : ℕ) : PatchField →L[ℝ] nativeQuotient k :=
  (nativeQuotient k).orthogonalProjectionOnto.comp weakKernelᗮ.starProjection

/-- Project the physical load to the complete selected space. -/
def bandLoad (k : ℕ) (a b : ℝ) : PatchField →L[ℝ] band k a b :=
  (band k a b).orthogonalProjectionOnto.comp (load k)

/-- The observed vector, whose norm squared is the registered spectral mass. -/
def bandProbe (k : ℕ) (a b : ℝ) : band k a b :=
  (band k a b).orthogonalProjectionOnto (probe k)

theorem bandProbe_norm (k : ℕ) (a b : ℝ) :
    ‖bandProbe k a b‖ = Real.sqrt (bandMass (operator k) a b (probe k)) := by
  change ‖(band k a b).starProjection (probe k)‖ = Real.sqrt (‖(band k a b).starProjection (probe k)‖^2)
  rw [Real.sqrt_sq (norm_nonneg _)]

theorem load_pair (k : ℕ) (z : PatchField) (v : nativeQuotient k) :
    inner ℝ (load k z) v = inner ℝ z (weakKernelᗮ.starProjection (v : PatchField)) := by
  rw [load,ContinuousLinearMap.comp_apply,Submodule.inner_orthogonalProjectionOnto_eq_of_mem_right,
    Submodule.inner_starProjection_left_eq_right]

theorem bandLoad_pair {k : ℕ} {a b : ℝ} (z : PatchField) (v : band k a b) :
    inner ℝ (bandLoad k a b z) v = inner ℝ z (weakKernelᗮ.starProjection (v : PatchField)) := by
  rw [bandLoad,ContinuousLinearMap.comp_apply,Submodule.inner_orthogonalProjectionOnto_eq_of_mem_right,
    load_pair]

private theorem leakage_pair (k : ℕ) (x : PatchField) :
    inner ℝ (leakage k) x = inner ℝ (leakage k) ((trial k)ᗮ.starProjection x) := by
  have hm : leakage k ∈ (trial k)ᗮ := (trial k)ᗮ.starProjection_apply_mem _
  rw [← Submodule.inner_starProjection_left_eq_right,(trial k)ᗮ.starProjection_eq_self_iff.mpr hm]

private theorem operator_symmetric (k : ℕ) : (operator k).toLinearMap.IsSymmetric :=
  SelectedBand.physical_symmetric _ _

/-- Exact affine action on the registered quotient. -/
theorem probe_action {k : ℕ} (h : PatchField) (prod : centeredCutoff (nativePart k)+h ∈ weakKernel) :
    operator k (probe k) = -load k (leakage k) - load k h := by
  change (nativeQuotient k).orthogonalProjectionOnto (weakKernelᗮ.starProjection (probe k : PatchField)) =
    -(nativeQuotient k).orthogonalProjectionOnto (weakKernelᗮ.starProjection (leakage k)) -
      (nativeQuotient k).orthogonalProjectionOnto (weakKernelᗮ.starProjection h)
  rw [projected_product h prod,map_sub,map_neg]

/-- On an exact eigenvector the signed overlap is the sum of the two physical pairings.
The bulk premise is the conforming product identity for the native scalar. -/
theorem eigen_overlap {k : ℕ} (h : PatchField) (prod : centeredCutoff (nativePart k)+h ∈ weakKernel)
    {μ : ℝ} {v : nativeQuotient k} (ev : operator k v = μ • v) :
    μ * inner ℝ (probe k) v =
      -inner ℝ (leakage k) ((trial k)ᗮ.starProjection (weakKernelᗮ.starProjection (v : PatchField))) -
       inner ℝ h (weakKernelᗮ.starProjection (v : PatchField)) := by
  calc
    _ = inner ℝ (operator k (probe k)) v := by
      rw [(operator_symmetric k).apply_clm]
      rw [ev,real_inner_smul_right]
    _ = _ := by rw [probe_action h prod,inner_sub_left,inner_neg_left,load_pair,load_pair,leakage_pair]

/-- Restriction of the physical compression to its reducing band. -/
def bandOperator (k : ℕ) (a b : ℝ) : band k a b →ₗ[ℝ] band k a b :=
  (operator k).toLinearMap.restrict fun _ hv => SelectedBand.invariant _ _ _ hv

/-- The affine signed relation holds as a vector identity on the entire band. -/
theorem band_action {k : ℕ} (a b : ℝ) (h : PatchField)
    (prod : centeredCutoff (nativePart k)+h ∈ weakKernel) :
    bandOperator k a b (bandProbe k a b) = -bandLoad k a b (leakage k) - bandLoad k a b h := by
  apply Subtype.ext
  change operator k ((band k a b).starProjection (probe k)) =
    -(band k a b).starProjection (load k (leakage k)) - (band k a b).starProjection (load k h)
  rw [SelectedBand.reducing (operator k) (operator_symmetric k) a b,probe_action h prod,map_sub,map_neg]

private theorem rayleigh {k : ℕ} {a b : ℝ} (v : band k a b) :
    a*‖v‖^2 ≤ ‖weakKernelᗮ.starProjection (v : PatchField)‖^2 ∧
    ‖weakKernelᗮ.starProjection (v : PatchField)‖^2 ≤ b*‖v‖^2 := by
  have hl := SelectedBand.rayleigh_band _ (SelectedBand.physical_symmetric _ _) v.property
  rw [SelectedBand.physical_energy] at hl
  exact hl

private theorem gradient_bounds {k : ℕ} {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (v : band k a b) :
    Real.sqrt a * ‖v‖ ≤ ‖weakKernelᗮ.starProjection (v : PatchField)‖ ∧
    ‖weakKernelᗮ.starProjection (v : PatchField)‖ ≤ Real.sqrt b * ‖v‖ := by
  obtain ⟨hl,hu⟩ := rayleigh v
  constructor
  · apply le_of_sq_le_sq _ (norm_nonneg _)
    rwa [mul_pow,Real.sq_sqrt ha]
  · apply le_of_sq_le_sq _ (by positivity)
    rwa [mul_pow,Real.sq_sqrt hb]

private theorem cancel_norm {t s : ℝ} (hs : 0 ≤ s) (h : t^2 ≤ s*t) : t ≤ s := by
  by_contra! hf
  nlinarith only [h,mul_pos (sub_pos.mpr hf) (hs.trans_lt hf)]

/-- The returned bulk load has norm at most sqrt(b) times its physical norm. -/
theorem bandLoad_norm {k : ℕ} {a b : ℝ} (hb : 0 ≤ b) (z : PatchField) :
    ‖bandLoad k a b z‖ ≤ Real.sqrt b * ‖z‖ := by
  let w := bandLoad k a b z
  have hA : ‖weakKernelᗮ.starProjection (w : PatchField)‖ ≤ Real.sqrt b*‖w‖ := by
    apply le_of_sq_le_sq _ (by positivity)
    rw [mul_pow,Real.sq_sqrt hb]
    exact (rayleigh w).2
  apply cancel_norm (by positivity)
  calc
    ‖w‖^2 = inner ℝ (bandLoad k a b z) w := (real_inner_self_eq_norm_sq w).symm
    _ = _ := bandLoad_pair z w
    _ ≤ ‖z‖ * ‖weakKernelᗮ.starProjection (w : PatchField)‖ := real_inner_le_norm ..
    _ ≤ ‖z‖*(Real.sqrt b*‖w‖) := mul_le_mul_of_nonneg_left hA (norm_nonneg _)
    _ = _ := by ring

private theorem act_energy {k : ℕ} {a b : ℝ} (v : band k a b) :
    inner ℝ (bandOperator k a b v) v = ‖weakKernelᗮ.starProjection (v : PatchField)‖^2 :=
  SelectedBand.physical_energy _ _ v.val

theorem bandOperator_bounds {k : ℕ} {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (v : band k a b) :
    a*‖v‖ ≤ ‖bandOperator k a b v‖ ∧ ‖bandOperator k a b v‖ ≤ b*‖v‖ := by
  constructor
  · by_cases hv : ‖v‖ = 0
    · rw [hv,mul_zero]; exact norm_nonneg _
    · have c := real_inner_le_norm (bandOperator k a b v) v
      rw [act_energy] at c
      apply le_of_mul_le_mul_right (a := ‖v‖) _ (lt_of_le_of_ne (norm_nonneg _) (Ne.symm hv))
      simpa only [mul_assoc,← sq] using (rayleigh v).1.trans c
  · have eqn : bandOperator k a b v = bandLoad k a b (weakKernelᗮ.starProjection (v : PatchField)) := by
      apply Subtype.ext
      change operator k v.val = (band k a b).starProjection ((nativeQuotient k).orthogonalProjectionOnto
        (weakKernelᗮ.starProjection (weakKernelᗮ.starProjection (v : PatchField))))
      rw [weakKernelᗮ.starProjection_eq_self_iff.mpr (weakKernelᗮ.starProjection_apply_mem _)]
      change operator k v.val = (band k a b).starProjection (operator k v.val)
      exact ((band k a b).starProjection_eq_self_iff.mpr (SelectedBand.invariant _ _ _ v.property)).symm
    rw [eqn]
    calc
      _ ≤ _ := bandLoad_norm hb _
      _ ≤ Real.sqrt b*(Real.sqrt b*‖v‖) :=
        mul_le_mul_of_nonneg_left (gradient_bounds ha hb v).2 (Real.sqrt_nonneg _)
      _ = _ := by rw [← mul_assoc,Real.mul_self_sqrt hb]

/-- Invert the compressed operator only on the positive selected window. -/
def bandEquiv (k : ℕ) {a : ℝ} (ha : 0 < a) (b : ℝ) : band k a b ≃ₗ[ℝ] band k a b :=
  LinearEquiv.ofInjectiveEndo (bandOperator k a b) (by
    apply (LinearMap.ker_eq_bot).mp
    apply (Submodule.eq_bot_iff _).mpr
    intro x hx
    have z : bandOperator k a b x = 0 := hx
    have e := (rayleigh x).1
    rw [← act_energy x,z,inner_zero_left] at e
    have d : ‖x‖ = 0 := by
      by_contra h
      exact (not_lt_of_ge e) (mul_pos ha (sq_pos_of_ne_zero h))
    exact norm_eq_zero.mp d)

/-- The inverse selected gradient load. Zero eigenvalues never enter its definition. -/
def inverseLoad (k : ℕ) {a : ℝ} (ha : 0 < a) (b : ℝ) : PatchField →ₗ[ℝ] band k a b :=
  (bandEquiv k ha b).symm.toLinearMap.comp (bandLoad k a b).toLinearMap

theorem apply_inverseLoad {k : ℕ} {a b : ℝ} (ha : 0 < a) (z : PatchField) :
    bandOperator k a b (inverseLoad k ha b z) = bandLoad k a b z :=
  (bandEquiv k ha b).apply_symm_apply _

/-- Testing the inverse equation against its solution saves one power of sqrt(a). -/
theorem inverseLoad_norm {k : ℕ} {a b : ℝ} (ha : 0 < a) (z : PatchField) :
    ‖inverseLoad k ha b z‖ ≤ ‖z‖ / Real.sqrt a := by
  let x := inverseLoad k ha b z
  let g := weakKernelᗮ.starProjection (x : PatchField)
  have test : ‖g‖^2 = inner ℝ z g := by
    rw [← bandLoad_pair z x,← apply_inverseLoad ha z,act_energy]
  have bound : ‖g‖ ≤ ‖z‖ := cancel_norm (norm_nonneg _) (test.trans_le (real_inner_le_norm _ _))
  apply (le_div_iff₀ (Real.sqrt_pos.mpr ha)).mpr
  apply le_trans _ bound
  apply le_of_sq_le_sq _ (norm_nonneg _)
  rw [mul_pow,Real.sq_sqrt ha.le,mul_comm]
  exact (rayleigh x).1

theorem band_inverse_identity {k : ℕ} {a b : ℝ} (ha : 0 < a) (h : PatchField)
    (prod : centeredCutoff (nativePart k)+h ∈ weakKernel) :
    bandProbe k a b = -inverseLoad k ha b (leakage k) - inverseLoad k ha b h := by
  apply (bandEquiv k ha b).injective
  change bandOperator k a b _ = bandOperator k a b _
  rw [map_sub,map_neg,apply_inverseLoad,apply_inverseLoad,band_action a b h prod]

private theorem signed_sum_norm {G : Type*} [NormedAddCommGroup G] (x y : G) :
    |‖-x-y‖-‖x‖| ≤ ‖y‖ := by
  rw [show -x-y = -(x+y) by abel,norm_neg]
  simpa only [add_sub_cancel_left] using abs_norm_sub_norm_le (x+y) x

/-- The inverse-load amplitude differs from the square root of the actual closed-band mass
by at most the physical bulk norm divided by sqrt(a). -/
theorem inverse_amplitude {k : ℕ} {a b : ℝ} (ha : 0 < a) (h : PatchField)
    (prod : centeredCutoff (nativePart k)+h ∈ weakKernel) :
    |Real.sqrt (bandMass (operator k) a b (probe k))-‖inverseLoad k ha b (leakage k)‖| ≤
      ‖h‖ / Real.sqrt a := by
  rw [← bandProbe_norm,band_inverse_identity ha h prod]
  exact (signed_sum_norm _ _).trans (inverseLoad_norm ha h)

/-- The absolute correlation values of the actual multiplication tail against the unit ball
of the complete closed band. The zero test belongs to the ball at every order. -/
def correlationValues (k : ℕ) (a b : ℝ) : Set ℝ :=
  {t | ∃ v : band k a b, ‖v‖ ≤ 1 ∧
    |inner ℝ (leakage k) ((trial k)ᗮ.starProjection (weakKernelᗮ.starProjection (v : PatchField)))| = t}

/-- The uniform directional target in the physical mass metric. -/
def correlation (k : ℕ) (a b : ℝ) : ℝ := sSup (correlationValues k a b)

/-- The extremum is attained, including when the projected load or the band is zero. -/
theorem greatest_correlation (k : ℕ) (a b : ℝ) :
    IsGreatest (correlationValues k a b) ‖bandLoad k a b (leakage k)‖ := by
  let w := bandLoad k a b (leakage k)
  have repr (v : band k a b) : inner ℝ w v =
      inner ℝ (leakage k) ((trial k)ᗮ.starProjection (weakKernelᗮ.starProjection (v : PatchField))) :=
    (bandLoad_pair _ v).trans (leakage_pair _ _)
  constructor
  · by_cases hw : ‖w‖ = 0
    · exact ⟨0,by simp,by rw [← repr,inner_zero_right,abs_zero]; exact hw.symm⟩
    · have pos : 0 < ‖w‖ := lt_of_le_of_ne (norm_nonneg _) (Ne.symm hw)
      refine ⟨‖w‖⁻¹ • w,?_,?_⟩
      · rw [norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr pos),inv_mul_cancel₀ hw]
      · rw [← repr,real_inner_smul_right,real_inner_self_eq_norm_sq,abs_of_nonneg (by positivity)]
        change ‖w‖⁻¹ * ‖w‖^2 = ‖w‖
        field_simp
  · rintro _ ⟨v,hv,rfl⟩
    rw [← repr]
    exact (abs_real_inner_le_norm w v).trans <| (mul_le_mul_of_nonneg_left hv (norm_nonneg w)).trans_eq (mul_one _)

theorem correlation_eq (k : ℕ) (a b : ℝ) :
    correlation k a b = ‖bandLoad k a b (leakage k)‖ := (greatest_correlation k a b).csSup_eq

/-- Sharp endpoint constants for the direct band action. Testing the bulk load on the
band also yields the factor sqrt(b) in both additive errors. -/
theorem direct_bounds {k : ℕ} {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (h : PatchField)
    (prod : centeredCutoff (nativePart k)+h ∈ weakKernel) :
    a*Real.sqrt (bandMass (operator k) a b (probe k))-Real.sqrt b*‖h‖ ≤ correlation k a b ∧
    correlation k a b ≤ b*Real.sqrt (bandMass (operator k) a b (probe k))+Real.sqrt b*‖h‖ := by
  have err : |‖bandOperator k a b (bandProbe k a b)‖ - ‖bandLoad k a b (leakage k)‖| ≤ Real.sqrt b*‖h‖ := by
    rw [band_action a b h prod]
    exact (signed_sum_norm _ _).trans (bandLoad_norm hb h)
  obtain ⟨e1,e2⟩ := abs_le.mp err
  obtain ⟨lo,hi⟩ := bandOperator_bounds ha hb (bandProbe k a b)
  rw [correlation_eq,← bandProbe_norm]
  constructor <;> linarith

/-- Direct observable consequence of any uniform bound on the tail correlation.
The physical bulk is propagated through the restricted inverse at its sharper scale. -/
theorem mass_amplitude_le {k : ℕ} {a b : ℝ} (ha : 0 < a) (hb : 0 ≤ b) (h : PatchField)
    (prod : centeredCutoff (nativePart k)+h ∈ weakKernel) :
    Real.sqrt (bandMass (operator k) a b (probe k)) ≤
      correlation k a b / a + ‖h‖ / Real.sqrt a := by
  have e := (abs_le.mp (inverse_amplitude (b := b) ha h prod)).2
  have fl := (bandOperator_bounds ha.le hb (inverseLoad k ha b (leakage k))).1
  rw [apply_inverseLoad,← correlation_eq] at fl
  have f : ‖inverseLoad k ha b (leakage k)‖ ≤ correlation k a b / a :=
    (le_div_iff₀ ha).mpr (by linarith only [fl])
  linarith only [e,f]

/-- At the registered order, a certified physical bulk of size 1/sqrt(320)
costs at most one quarter in the inverse amplitude. -/
theorem order320_inverse (h : PatchField) (prod : centeredCutoff (nativePart 320)+h ∈ weakKernel)
    (bulk : ‖h‖ ≤ 1/Real.sqrt 320) :
    |Real.sqrt (bandMass (operator 320) (1/20) (2299/10000) (probe 320))-
      ‖inverseLoad 320 (by norm_num : 0 < (1/20:ℝ)) (2299/10000) (leakage 320)‖| ≤ 1/4 := by
  apply (inverse_amplitude (by norm_num : 0 < (1/20:ℝ)) h prod).trans
  calc
    _ ≤ (1/Real.sqrt 320)/Real.sqrt (1/20) := div_le_div_of_nonneg_right bulk (Real.sqrt_nonneg _)
    _ = _ := by rw [div_div,← Real.sqrt_mul (by norm_num)]; norm_num

open Filter Topology

/-- At the absolute scale the two questions are equivalent. The physical bulk needs
only be negligible compared with sqrt(k), and the conforming product is required
only eventually. No restriction on increasing spectral multiplicities appears. -/
theorem sublinear_iff {a b : ℝ} (ha : 0 < a) (hb : 0 ≤ b) (h : ℕ → PatchField)
    (prod : ∀ᶠ k in atTop, centeredCutoff (nativePart k)+h k ∈ weakKernel)
    (small : Tendsto (fun k : ℕ => ‖h k‖/Real.sqrt k) atTop (𝓝 0)) :
    Tendsto (fun k : ℕ => bandMass (operator k) a b (probe k)/(k:ℝ)) atTop (𝓝 0) ↔
    Tendsto (fun k : ℕ => correlation k a b / Real.sqrt k) atTop (𝓝 0) := by
  let m (k : ℕ) := bandMass (operator k) a b (probe k)
  let H (k : ℕ) := correlation k a b
  have posM k : 0 ≤ m k := sq_nonneg _
  have posH k : 0 ≤ H k := by dsimp [H]; rw [correlation_eq]; exact norm_nonneg _
  change Tendsto (fun k : ℕ => m k / (k:ℝ)) _ _ ↔ Tendsto (fun k : ℕ => H k / Real.sqrt k) _ _
  constructor
  · intro hm
    have amp : Tendsto (fun k : ℕ => Real.sqrt (m k)/Real.sqrt k) atTop (𝓝 0) := by
      simpa only [Real.sqrt_div (posM _), Real.sqrt_zero] using hm.sqrt
    apply squeeze_zero' (Eventually.of_forall fun k => div_nonneg (posH k) (Real.sqrt_nonneg _))
    · filter_upwards [prod] with k hk
      have u := div_le_div_of_nonneg_right (direct_bounds ha.le hb (h k) hk).2 (Real.sqrt_nonneg (k:ℝ))
      change H k / Real.sqrt k ≤ (b*Real.sqrt (m k)+Real.sqrt b*‖h k‖)/Real.sqrt k at u
      simpa only [add_div,mul_div_assoc] using u
    · simpa only [mul_zero,add_zero] using (amp.const_mul b).add (small.const_mul (Real.sqrt b))
  · intro hH
    have amp : Tendsto (fun k : ℕ => Real.sqrt (m k)/Real.sqrt k) atTop (𝓝 0) := by
      apply squeeze_zero' (Eventually.of_forall fun k => div_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))
      · filter_upwards [prod] with k hk
        have u := div_le_div_of_nonneg_right (mass_amplitude_le ha hb (h k) hk) (Real.sqrt_nonneg (k:ℝ))
        change Real.sqrt (m k)/Real.sqrt k ≤ (H k/a + ‖h k‖/Real.sqrt a)/Real.sqrt k at u
        simpa only [add_div,div_right_comm (H k) a,div_right_comm ‖h k‖ (Real.sqrt a)] using u
      · simpa only [zero_div,add_zero] using (hH.div_const a).add (small.div_const (Real.sqrt a))
    simpa only [div_pow,Real.sq_sqrt (posM _),Real.sq_sqrt (Nat.cast_nonneg _),zero_pow (by decide : 2 ≠ 0)]
      using amp.pow 2


/-- The gradient of a quotient field outside the original polynomial trial space. -/
def exterior (k : ℕ) : nativeQuotient k →L[ℝ] PatchField :=
  ((trial k)ᗮ.starProjection.comp weakKernelᗮ.starProjection).comp (nativeQuotient k).subtypeL

private theorem exterior_mem {k : ℕ} (v : nativeQuotient k) : exterior k v ∈ (trial k)ᗮ :=
  (trial k)ᗮ.starProjection_apply_mem _

private theorem exterior_pair {k : ℕ} {a b : ℝ} {z : PatchField} (hz : z ∈ (trial k)ᗮ)
    (v : band k a b) : inner ℝ (bandLoad k a b z) v = inner ℝ z (exterior k v) := by
  rw [bandLoad_pair]
  change _ = inner ℝ z ((trial k)ᗮ.starProjection _)
  rw [← (trial k)ᗮ.inner_starProjection_left_eq_right z _,(trial k)ᗮ.starProjection_eq_self_iff.mpr hz]
  rfl

private theorem return_gradient {k : ℕ} (v : nativeQuotient k) :
    (trial k).starProjection (weakKernelᗮ.starProjection (v : PatchField)) =
      (operator k v : PatchField) :=
  (DegreeEdgeTransport.quotient_detect (trial k) (nativeSpace k) weakKernelᗮ
    inf_le_left (inf_le_right.trans weakKernel.le_orthogonal_orthogonal) (v : PatchField)).symm

/-- Feeding an exterior gradient back to the exact quotient gives T(I−T) on every input. -/
theorem matched_load {k : ℕ} (v : nativeQuotient k) :
    load k (exterior k v) = operator k v - operator k (operator k v) := by
  change load k ((trial k)ᗮ.starProjection (weakKernelᗮ.starProjection (v : PatchField))) = _
  rw [(trial k).starProjection_orthogonal_val,return_gradient,map_sub]
  change (nativeQuotient k).orthogonalProjectionOnto (weakKernelᗮ.starProjection
    (weakKernelᗮ.starProjection (v : PatchField))) - operator k (operator k v) = _
  rw [weakKernelᗮ.starProjection_eq_self_iff.mpr (weakKernelᗮ.starProjection_apply_mem _)]
  rfl

private theorem matched_band {k : ℕ} {a b : ℝ} (v : band k a b) :
    bandLoad k a b (exterior k v) = bandOperator k a b v - bandOperator k a b (bandOperator k a b v) := by
  apply Subtype.ext
  change (band k a b).starProjection (load k (exterior k v.val)) = _
  rw [matched_load,(band k a b).starProjection_eq_self_iff.mpr ((band k a b).sub_mem
    (SelectedBand.invariant _ _ _ v.property) (SelectedBand.invariant _ _ _ (SelectedBand.invariant _ _ _ v.property)))]
  rfl

/-- The norm-only obstruction is attained along the exterior gradient of each physical
eigenvector. It concerns freely chosen exterior inputs. The native leakage is fixed. -/
theorem matched_eigen {k : ℕ} {v : nativeQuotient k} {μ : ℝ} (ev : operator k v = μ • v) :
    load k (exterior k v) = (μ*(1-μ)) • v ∧
    ‖exterior k v‖^2 = μ*(1-μ)*‖v‖^2 := by
  have action : load k (exterior k v) = (μ*(1-μ)) • v := by
    rw [matched_load,ev,map_smul,ev,smul_smul,← sub_smul]
    congr 1
    ring
  refine ⟨action,?_⟩
  have pair : inner ℝ (load k (exterior k v)) v = inner ℝ (exterior k v) (exterior k v) := by
    rw [load_pair]
    change _ = inner ℝ (exterior k v) ((trial k)ᗮ.starProjection _)
    rw [← (trial k)ᗮ.inner_starProjection_left_eq_right (exterior k v) _,(trial k)ᗮ.starProjection_eq_self_iff.mpr (exterior_mem v)]
    rfl
  calc
    _ = inner ℝ (exterior k v) (exterior k v) := (real_inner_self_eq_norm_sq _).symm
    _ = inner ℝ (load k (exterior k v)) v := pair.symm
    _ = _ := by rw [action,real_inner_smul_left v v (μ*(1-μ)),real_inner_self_eq_norm_sq]

/-- On a positive low band every squared singular value of the exterior gradient
lies between the sharp endpoint values a(1−a) and b(1−b). -/
theorem exterior_band_bounds {k : ℕ} {a b : ℝ} (hb : b ≤ 1/2) (v : band k a b) :
    a*(1-a)*‖v‖^2 ≤ ‖exterior k v‖^2 ∧ ‖exterior k v‖^2 ≤ b*(1-b)*‖v‖^2 := by
  let T := bandOperator k a b
  have hs : T.IsSymmetric := fun x y => (operator_symmetric k).apply_clm x.val y.val
  let n := Module.finrank ℝ (band k a b)
  let e := hs.eigenvectorBasis (n := n) rfl
  let vals := hs.eigenvalues (n := n) rfl
  have ev i : T (e i) = vals i • e i := hs.apply_eigenvectorBasis rfl i
  have val i : a ≤ vals i ∧ vals i ≤ b := by
    have r := rayleigh (e i)
    rw [← act_energy] at r
    change a*‖e i‖^2 ≤ inner ℝ (T (e i)) (e i) ∧ inner ℝ (T (e i)) (e i) ≤ b*‖e i‖^2 at r
    simpa only [ev,real_inner_smul_left,real_inner_self_eq_norm_sq,e.orthonormal.norm_eq_one,one_pow,mul_one] using r
  let w i := (inner ℝ (e i) v)^2
  have mass : ∑ i, w i = ‖v‖^2 := by
    simpa only [w,Real.norm_eq_abs,sq_abs] using e.sum_sq_norm_inner_right v
  have coord (x : band k a b) i : inner ℝ (T x) (e i) = vals i * inner ℝ x (e i) := by
    rw [hs x (e i),ev,real_inner_smul_right]
  have energy : ‖exterior k v‖^2 = ∑ i, vals i*(1-vals i)*w i := by
    rw [← real_inner_self_eq_norm_sq,← exterior_pair (exterior_mem v.val) v,matched_band,
      ← e.sum_inner_mul_inner]
    apply Finset.sum_congr rfl
    intro i _
    change inner ℝ (T v - T (T v)) (e i)*inner ℝ (e i) v = _
    rw [inner_sub_left,coord,coord,coord]
    dsimp only [w]
    have eqi : inner ℝ (e i) v = inner ℝ v (e i) := real_inner_comm _ _
    simp only [eqi]
    ring
  rw [energy,← mass,Finset.mul_sum,Finset.mul_sum]
  constructor
  · apply Finset.sum_le_sum
    intro i _
    apply mul_le_mul_of_nonneg_right _ (sq_nonneg _)
    nlinarith only [mul_nonneg (sub_nonneg.mpr (val i).1) (show 0 ≤ 1 - a - vals i by linarith [(val i).1,(val i).2])]
  · apply Finset.sum_le_sum
    intro i _
    apply mul_le_mul_of_nonneg_right _ (sq_nonneg _)
    nlinarith only [mul_nonneg (sub_nonneg.mpr (val i).2) (show 0 ≤ 1 - b - vals i by linarith [(val i).2])]

/-- The finite-dimensional moving physical space tested by this particular band. -/
def exteriorSpace (k : ℕ) (a b : ℝ) : Submodule ℝ PatchField :=
  ((exterior k).toLinearMap.comp (band k a b).subtype).range

local instance (k : ℕ) (a b : ℝ) : FiniteDimensional ℝ (exteriorSpace k a b) :=
  LinearMap.finiteDimensional_range _

set_option maxHeartbeats 650000 in
/-- Correlation is equivalent to the norm of the native leakage projected onto the moving
exterior gradient space. Both conditioning constants are the sharp endpoint weights. -/
theorem exterior_observation {k : ℕ} {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) (hb : b ≤ 1/2) :
    let y := (exteriorSpace k a b).starProjection (leakage k)
    Real.sqrt (a*(1-a))*‖y‖ ≤ correlation k a b ∧ correlation k a b ≤ Real.sqrt (b*(1-b))*‖y‖ := by
  let R := exteriorSpace k a b
  let y := R.starProjection (leakage k)
  let w := bandLoad k a b (leakage k)
  have al : 0 < a*(1-a) := mul_pos ha (by linarith)
  have bu : 0 ≤ b*(1-b) := mul_nonneg (ha.le.trans hab) (by linarith)
  have dual (v : band k a b) : inner ℝ w v = inner ℝ y (exterior k v) := by
    have hm : exterior k v.val ∈ R := ⟨v,rfl⟩
    rw [show inner ℝ w v = inner ℝ (leakage k) (exterior k v) from
      exterior_pair ((trial k)ᗮ.starProjection_apply_mem _) v]
    change _ = inner ℝ (R.starProjection (leakage k)) (exterior k v)
    rw [R.inner_starProjection_left_eq_right,R.starProjection_eq_self_iff.mpr hm]
  have sv (v : band k a b) :
      Real.sqrt (a*(1-a))*‖v‖ ≤ ‖exterior k v‖ ∧ ‖exterior k v‖ ≤ Real.sqrt (b*(1-b))*‖v‖ := by
    constructor
    · apply le_of_sq_le_sq _ (norm_nonneg _)
      rw [mul_pow,Real.sq_sqrt al.le]
      exact (exterior_band_bounds hb v).1
    · apply le_of_sq_le_sq _ (by positivity)
      rw [mul_pow,Real.sq_sqrt bu]
      exact (exterior_band_bounds hb v).2
  rw [correlation_eq]
  change Real.sqrt (a*(1-a))*‖y‖ ≤ ‖w‖ ∧ ‖w‖ ≤ Real.sqrt (b*(1-b))*‖y‖
  constructor
  · obtain ⟨v,hv⟩ := R.starProjection_apply_mem (leakage k)
    change exterior k v.val = y at hv
    have pairs := (real_inner_le_norm w v)
    rw [dual,hv,real_inner_self_eq_norm_sq] at pairs
    have vnorm := (sv v).1
    rw [hv] at vnorm
    have aux : ‖y‖ ≤ ‖w‖ / Real.sqrt (a*(1-a)) := by
      apply cancel_norm (div_nonneg (norm_nonneg _) (Real.sqrt_nonneg _))
      calc
        ‖y‖^2 ≤ ‖w‖*‖v‖ := pairs
        _ ≤ ‖w‖*(‖y‖/Real.sqrt (a*(1-a))) := mul_le_mul_of_nonneg_left
          ((le_div_iff₀ (Real.sqrt_pos.mpr al)).mpr (by linarith only [vnorm])) (norm_nonneg _)
        _ = _ := by ring
    linarith only [(le_div_iff₀ (Real.sqrt_pos.mpr al)).mp aux]
  · apply cancel_norm (mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg _))
    calc
      ‖w‖^2 = inner ℝ w w := (real_inner_self_eq_norm_sq _).symm
      _ = _ := dual w
      _ ≤ ‖y‖*‖exterior k w‖ := real_inner_le_norm ..
      _ ≤ ‖y‖*(Real.sqrt (b*(1-b))*‖w‖) := mul_le_mul_of_nonneg_left (sv w).2 (norm_nonneg _)
      _ = _ := by ring


/-- The unconditional native energy estimate supplies an absolute order-k ceiling for
the correlation. Resolving its distribution in the moving exterior space needs more input. -/
theorem native_correlation_ceiling {k : ℕ} (hk : 1 ≤ k) {a b : ℝ} (ha : 0 < a) (hab : a ≤ b)
    (hb : b ≤ 1/2) :
    (correlation k a b)^2 < b*(1-b)*GradientTailBound.alpha (k+1)*(4*((k+1:ℕ):ℝ)) := by
  have pos : 0 < b*(1-b) := mul_pos (ha.trans_le hab) (by linarith)
  have apos := (GradientTailBound.constants_pos (p := k+1) (by omega)).1
  have u := (exterior_observation (k := k) ha hab hb).2.trans (mul_le_mul_of_nonneg_left
    ((exteriorSpace k a b).norm_starProjection_apply_le _) (Real.sqrt_nonneg _))
  have h0 : 0 ≤ correlation k a b := by rw [correlation_eq]; exact norm_nonneg _
  have sqr := pow_le_pow_left₀ h0 u 2
  rw [mul_pow,Real.sq_sqrt pos.le] at sqr
  calc
    _ ≤ _ := sqr
    _ ≤ b*(1-b)*(GradientTailBound.alpha (k+1)*‖nativePart k‖^2) :=
      mul_le_mul_of_nonneg_left (GradientTailBound.FiveCell.native_leak hk) pos.le
    _ < _ := by
      rw [← mul_assoc]
      exact mul_lt_mul_of_pos_left (GradientTailEnergy.native_energy_strict k) (mul_pos pos apos)

/-- The absolute-scale band question is equivalent to decay of an ordinary physical
projection of the native leakage onto the moving exterior gradient space. -/
theorem sublinear_iff_exterior {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) (hb : b ≤ 1/2)
    (h : ℕ → PatchField) (prod : ∀ᶠ k in atTop, centeredCutoff (nativePart k)+h k ∈ weakKernel)
    (small : Tendsto (fun k : ℕ => ‖h k‖/Real.sqrt k) atTop (𝓝 0)) :
    Tendsto (fun k : ℕ => bandMass (operator k) a b (probe k)/(k:ℝ)) atTop (𝓝 0) ↔
    Tendsto (fun k : ℕ => ‖(exteriorSpace k a b).starProjection (leakage k)‖/Real.sqrt k) atTop (𝓝 0) := by
  rw [sublinear_iff ha (ha.le.trans hab) h prod small]
  let c := Real.sqrt (a*(1-a))
  let d := Real.sqrt (b*(1-b))
  let y (k : ℕ) := (exteriorSpace k a b).starProjection (leakage k)
  have hc : 0 < c := Real.sqrt_pos.mpr (mul_pos ha (by linarith))
  have hn k : 0 ≤ correlation k a b := by rw [correlation_eq]; exact norm_nonneg _
  have bd k : c*‖y k‖ ≤ correlation k a b ∧ correlation k a b ≤ d*‖y k‖ := exterior_observation ha hab hb
  constructor
  · intro lim
    apply squeeze_zero' (Eventually.of_forall fun k => div_nonneg (norm_nonneg _) (Real.sqrt_nonneg _))
    · refine Eventually.of_forall fun k => ?_
      have bound : ‖y k‖ ≤ correlation k a b / c := (le_div_iff₀ hc).mpr (by linarith only [(bd k).1])
      simpa only [div_right_comm (correlation k a b) c] using div_le_div_of_nonneg_right bound (Real.sqrt_nonneg (k:ℝ))
    · simpa only [zero_div] using lim.div_const c
  · intro lim
    apply squeeze_zero' (Eventually.of_forall fun k => div_nonneg (hn k) (Real.sqrt_nonneg _))
    · refine Eventually.of_forall fun k => ?_
      simpa only [mul_div_assoc] using div_le_div_of_nonneg_right (bd k).2 (Real.sqrt_nonneg (k:ℝ))
    · simpa only [mul_zero] using lim.const_mul d


end
end Navier.HangingFaceFlux.RepairContract.FiniteComparison.TailCoupling.DirectionalTailCorrelation

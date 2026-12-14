import Navier.HangingFaceFlux.RepairContract.FiniteComparison.TailCoupling.RangeCertificate.Geometry
import Navier.HangingFaceFlux.RepairContract.FiniteComparison.TailCoupling.SignedExterior.Filter

/-! The signed blocks on the intact five-cell geometry, with physical action and load bounds. -/

namespace Navier.HangingFaceFlux.RepairContract.FiniteComparison.TailCoupling.SignedExterior

open Submodule Module.End

noncomputable section

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
variable (V W : Submodule ℝ H) [V.HasOrthogonalProjection] [W.HasOrthogonalProjection]

/-- Feasible components enclose the continuum action with their common decomposition residual. -/
theorem continuum_defect_sq (v : H) (g : W) (z : Wᗮ) :
    ‖W.starProjection v - g‖ ^ 2 + ‖Wᗮ.starProjection v - z‖ ^ 2 =
      ‖v - (g : H) - z‖ ^ 2 := by
  have hW : W.starProjection (v - (g : H) - z) = W.starProjection v - g := by
    rw [map_sub, map_sub, W.starProjection_eq_self_iff.mpr g.property,
      W.starProjection_apply_eq_zero_iff.mpr z.property, sub_zero]
  have hWperp : Wᗮ.starProjection (v - (g : H) - z) = Wᗮ.starProjection v - z := by
    rw [map_sub, map_sub, W.starProjection_orthogonal_apply_eq_zero g.property,
      Wᗮ.starProjection_eq_self_iff.mpr z.property, sub_zero]
  rw [← hW, ← hWperp, ← W.norm_sq_eq_add_norm_sq_starProjection]

/-- The action may be projected back onto any registered output space in the same metric. -/
theorem projected_gradient_defect (v : H) (g : W) (z : Wᗮ) :
    ‖V.orthogonalProjectionOnto (W.starProjection v) - V.orthogonalProjectionOnto g‖ ≤
      ‖v - (g : H) - z‖ := by
  rw [← map_sub]
  apply (V.norm_orthogonalProjectionOnto_apply_le _).trans
  apply (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  linarith only [continuum_defect_sq W v g z, sq_nonneg ‖Wᗮ.starProjection v - z‖]

/-- The trial part of a true gradient is already orthogonal to the whole native kernel. -/
theorem trial_gradient_mem_quotient (v : H) :
    V.starProjection (W.starProjection v) ∈ V ⊓ (V ⊓ Wᗮ)ᗮ := by
  refine ⟨V.starProjection_apply_mem _, (Submodule.mem_orthogonal _ _).mpr ?_⟩
  intro z hz
  rw [← V.inner_starProjection_left_eq_right, V.starProjection_eq_self_iff.mpr hz.1,
    ← W.inner_starProjection_left_eq_right, W.starProjection_apply_eq_zero_iff.mpr hz.2,
    inner_zero_left]

/-- Nonzero trial eigenspaces lie in the native quotient. -/
theorem eigenBand_mem_quotient {B : Set ℝ} (hB : 0 ∉ B) {v : V}
    (hv : v ∈ eigenBand (T V W) B) : (v : H) ∈ V ⊓ (V ⊓ Wᗮ)ᗮ := by
  suffices h : eigenBand (T V W) B ≤ (V ⊓ (V ⊓ Wᗮ)ᗮ).comap V.subtype from h hv
  apply iSup_le
  intro μ u hu
  have he : V.starProjection (W.starProjection u) = μ.val • (u : H) :=
    congrArg Subtype.val (mem_eigenspace_iff.mp hu)
  have hn : μ.val ≠ 0 := fun h => hB (h ▸ μ.property)
  apply (Submodule.smul_mem_iff _ hn).mp
  change μ.val • (u : H) ∈ V ⊓ (V ⊓ Wᗮ)ᗮ
  rw [← he]
  exact trial_gradient_mem_quotient V W (u : H)

/-- Removing native content leaves the interior band projection unchanged. -/
theorem band_project_sub_native [FiniteDimensional ℝ V] {B : Set ℝ} (hB : 0 ∉ B)
    (v z : V) (hz : (z : H) ∈ V ⊓ Wᗮ) :
    (eigenBand (T V W) B).starProjection (v - z) = (eigenBand (T V W) B).starProjection v := by
  have horth : z ∈ (eigenBand (T V W) B)ᗮ := by
    refine (Submodule.mem_orthogonal _ _).mpr fun u hu => ?_
    change inner ℝ (u : H) (z : H) = 0
    rw [real_inner_comm]
    exact (eigenBand_mem_quotient V W hB hu).2 (z : H) hz
  rw [map_sub, (eigenBand (T V W) B).starProjection_apply_eq_zero_iff.mpr horth, sub_zero]

/-- Splitting the multiplied field into its original trial and exterior components
preserves the product-rule equation. The native component is killed by the gradient. -/
theorem product_rule_trial (v h : H) (hprod : v + h ∈ Wᗮ) :
    T V W (V.orthogonalProjectionOnto v) =
      -(Fstar V W (Vᗮ.orthogonalProjectionOnto v) +
        V.orthogonalProjectionOnto (W.starProjection h)) := by
  have hzero : V.orthogonalProjectionOnto (W.starProjection (v + h)) = 0 := by
    rw [W.starProjection_apply_eq_zero_iff.mpr hprod, map_zero]
  change V.orthogonalProjectionOnto (W.starProjection (V.starProjection v)) =
    -(V.orthogonalProjectionOnto (W.starProjection (Vᗮ.starProjection v)) +
      V.orthogonalProjectionOnto (W.starProjection h))
  apply eq_neg_of_add_eq_zero_left
  rw [← add_assoc, ← map_add, ← map_add, ← map_add, ← map_add,
    V.starProjection_add_starProjection_orthogonal, hzero]

/-- The discarded physical energy tightens every band cap within the trial. -/
theorem projection_cap (S : Submodule ℝ V) [S.HasOrthogonalProjection] (v : H) :
    ‖S.starProjection (V.orthogonalProjectionOnto v)‖ ^ 2 ≤
      ‖v‖ ^ 2 - ‖Vᗮ.orthogonalProjectionOnto v‖ ^ 2 := by
  have hs : ‖S.starProjection (V.orthogonalProjectionOnto v)‖ ^ 2 ≤
      ‖V.starProjection v‖ ^ 2 :=
    (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mpr (S.norm_starProjection_apply_le _)
  change _ ≤ ‖v‖ ^ 2 - ‖Vᗮ.starProjection v‖ ^ 2
  linarith only [hs, V.norm_sq_eq_add_norm_sq_starProjection v]

private theorem inner_trial_gradient (h : H) (u : V) :
    inner ℝ (V.orthogonalProjectionOnto (W.starProjection h)) u =
      inner ℝ h (W.starProjection (u : H)) := by
  rw [Submodule.inner_orthogonalProjectionOnto_eq_of_mem_right,
    W.inner_starProjection_left_eq_right]

/-- Inverting the band equation for a gradient-projected correction costs
the reciprocal square root of the lower endpoint. -/
theorem closedBand_gradient_correction [FiniteDimensional ℝ V] {β γ : ℝ} (hβ : 0 < β) (h : H) :
    ∃ c : V, c ∈ closedBand (T V W) β γ ∧
      T V W c = (closedBand (T V W) β γ).starProjection
        (V.orthogonalProjectionOnto (W.starProjection h)) ∧ ‖c‖ ≤ ‖h‖ / Real.sqrt β := by
  let S := closedBand (T V W) β γ
  let u := V.orthogonalProjectionOnto (W.starProjection h)
  obtain ⟨c, hc, hTc⟩ := exists_closedBand_correction (T V W) (T_isSymmetric V W) hβ u
  refine ⟨c, hc, hTc, ?_⟩
  let y := W.starProjection (c : H)
  have henergy : inner ℝ (T V W c) c = ‖y‖ ^ 2 := by
    change inner ℝ (V.orthogonalProjectionOnto y) c = _
    rw [inner_trial_gradient V W]
    change inner ℝ (c : H) y = _
    rw [← real_inner_self_eq_norm_sq, W.inner_starProjection_left_eq_right,
      W.starProjection_eq_self_iff.mpr (W.starProjection_apply_mem (c : H))]
  have hcorrelation : inner ℝ (T V W c) c = inner ℝ h y := by
    change T V W c = S.starProjection u at hTc
    rw [hTc, S.inner_starProjection_left_eq_right, S.starProjection_eq_self_iff.mpr hc]
    exact inner_trial_gradient V W h c
  have hynorm : ‖y‖ ≤ ‖h‖ := by
    have hpair := real_inner_le_norm h y
    rw [← hcorrelation, henergy] at hpair
    by_contra! hlt
    nlinarith only [hpair, mul_pos (norm_nonneg h |>.trans_lt hlt) (sub_pos.mpr hlt)]
  have hb := closedBand_coercive (T V W) (T_isSymmetric V W) hc
  rw [henergy] at hb
  apply (le_div_iff₀ (Real.sqrt_pos.2 hβ)).mpr
  apply le_trans _ hynorm
  apply (sq_le_sq₀ (by positivity) (norm_nonneg y)).mp
  simpa only [mul_pow, Real.sq_sqrt hβ.le, mul_comm] using hb

/-- The full closed-band amplitude of the trial part is bounded by the
signed exterior filter and the separate product-rule correction. -/
theorem norm_band_le_signed_filter [FiniteDimensional ℝ V]
    (r : ℕ) {β γ : ℝ} (hβ : 0 < β) (hβγ : β ≤ γ) (hγ : γ < 1)
    (v h : H) (hprod : v + h ∈ Wᗮ) :
    ‖(closedBand (T V W) β γ).starProjection (V.orthogonalProjectionOnto v)‖ ≤
      ‖Fstar V W ((C V W ^ r) (Vᗮ.orthogonalProjectionOnto v))‖ /
        Real.sqrt (filterConstant r β γ) + ‖h‖ / Real.sqrt β := by
  obtain ⟨c, -, hc, hnorm⟩ := closedBand_gradient_correction V W (γ := γ) hβ h
  rw [Fstar_filter_eq_quotient]
  exact norm_closedBandProjection_le_filter (T V W) (T_isSymmetric V W) r hβ hβγ hγ
    _ _ _ c (product_rule_trial V W v h hprod) hc hnorm

/-- Each recorded contraction and the final trial projection apply to the same
multiplied load. The correction is charged separately from those eight actions. -/
theorem band_mass_le_of_exterior_actions [FiniteDimensional ℝ V]
    (v h : H) (hprod : v + h ∈ Wᗮ) (hcorrection : ‖h‖ / Real.sqrt (1 / 20) ≤ 1 / 4)
    (recorded : Fin 8 → Vᗮ) (output : V)
    (h₀ : ‖recorded 0 - Vᗮ.orthogonalProjectionOnto v‖ ≤ 1 / 10000)
    (hstep : ∀ j : Fin 7, ‖recorded j.succ - C V W (recorded j.castSucc)‖ ≤ 1 / 10000)
    (hfinal : ‖output - Fstar V W (recorded (Fin.last 7))‖ ≤ 1 / 10000)
    (haccept : ‖output‖ ≤ 599 / 2000) :
    ‖(closedBand (T V W) (1 / 20) (2299 / 10000)).starProjection
      (V.orthogonalProjectionOnto v)‖ ^ 2 < 78178076 / 1000000 := by
  have hC : ‖C V W‖ ≤ 1 := by
    refine ContinuousLinearMap.opNorm_le_bound _ (by norm_num) fun x => ?_
    change ‖Vᗮ.orthogonalProjectionOnto (W.starProjection x)‖ ≤ 1 * ‖x‖
    rw [one_mul]
    exact (Vᗮ.norm_orthogonalProjectionOnto_apply_le _).trans (W.norm_starProjection_apply_le _)
  have hF : ‖Fstar V W‖ ≤ 1 / 2 := by
    refine ContinuousLinearMap.opNorm_le_bound _ (by norm_num) fun x => ?_
    simpa only [div_eq_mul_inv, mul_comm, one_mul] using norm_Fstar_le_half V W x
  have hfilter := order320_exterior_accepted (C V W) (Fstar V W) hC hF _ recorded output
    h₀ hstep hfinal haccept
  have hband := norm_band_le_signed_filter V W 7 (β := 1 / 20) (γ := 2299 / 10000)
    (by norm_num) (by norm_num) (by norm_num) v h hprod
  exact order320_acceptance_cap (norm_nonneg _) hfilter
    (hband.trans (add_le_add (le_refl _) hcorrection))

section FiveCell

open RangeCertificate
open Navier.HangingFaceFlux.RepairContract.RectangularSweep.RT0Weak (weakKernel)

local instance (k : ℕ) : FiniteDimensional ℝ (evaluate k).range :=
  LinearMap.finiteDimensional_range _

local instance (k : ℕ) : (evaluate k).range.HasOrthogonalProjection := by
  letI := FiniteDimensional.complete ℝ (evaluate k).range
  exact Submodule.HasOrthogonalProjection.ofCompleteSpace _

local instance (k : ℕ) : (nativeQuotient k).HasOrthogonalProjection := by
  letI : FiniteDimensional ℝ (nativeQuotient k) := Submodule.finiteDimensional_inf_left _ _
  letI := FiniteDimensional.complete ℝ (nativeQuotient k)
  exact Submodule.HasOrthogonalProjection.ofCompleteSpace _

/-- The quotient probe is the projected trial field with its native component removed. -/
theorem five_cell_quotient_projection (k : ℕ) (v : PatchField) :
    (nativeQuotient k).starProjection v =
      (evaluate k).range.starProjection v - (nativeSpace k).starProjection v := by
  let V := (evaluate k).range
  let Z := nativeSpace k
  let U := nativeQuotient k
  have hZV : Z ≤ V := inf_le_left
  have hsplit : Z.starProjection (V.starProjection v) = Z.starProjection v :=
    congrArg Subtype.val (Submodule.orthogonalProjectionOnto_starProjection_of_le hZV v)
  have hmem : V.starProjection v - Z.starProjection v ∈ U := by
    refine ⟨V.sub_mem (V.starProjection_apply_mem _) (hZV (Z.starProjection_apply_mem _)), ?_⟩
    rw [← hsplit]
    exact Z.sub_starProjection_mem_orthogonal _
  have hV : Vᗮ ≤ Uᗮ := Submodule.orthogonal_le inf_le_left
  have hZ : Z ≤ Uᗮ := Z.le_orthogonal_orthogonal.trans (Submodule.orthogonal_le inf_le_right)
  refine Submodule.eq_starProjection_of_mem_orthogonal hmem ?_
  rw [show v - (V.starProjection v - Z.starProjection v) =
    Z.starProjection v + (v - V.starProjection v) by abel]
  exact Uᗮ.add_mem (hZ (Z.starProjection_apply_mem v))
    (hV (V.sub_starProjection_mem_orthogonal v))

/-- The trial uses one polynomial per component on each original cell. In particular the
gradient action requires no further native solve after projecting onto that trial. -/
theorem five_cell_trial_gradient_mem (k : ℕ) (v : PatchField) :
    (evaluate k).range.starProjection (weakKernelᗮ.starProjection v) ∈ nativeQuotient k := by
  simpa only [nativeQuotient, nativeSpace, Submodule.orthogonal_orthogonal] using
    trial_gradient_mem_quotient (evaluate k).range weakKernelᗮ v

/-- The signed exterior image includes all interior trial eigenspaces, which already
belong to the exact native quotient. -/
theorem five_cell_band (k : ℕ) {B : Set ℝ} (hB : B ⊆ Set.Ioo 0 1) :
    let V := (evaluate k).range
    let W := weakKernelᗮ
    ((eigenBand (T V W) B).map (F V W).toLinearMap = eigenBand (D V W) B) ∧
      ∀ u ∈ eigenBand (T V W) B, (u : PatchField) ∈ nativeQuotient k := by
  dsimp only
  refine ⟨map_eigenBand _ _ hB, fun u hu => ?_⟩
  have h₀ : 0 ∉ B := fun h => (lt_irrefl (0 : ℝ)) (hB h).1
  simpa only [Submodule.orthogonal_orthogonal] using
    eigenBand_mem_quotient _ weakKernelᗮ h₀ hu

/-- The nonzero band measures the native quotient probe even when computed on trial
coordinates. -/
theorem five_cell_band_projection_eq (k : ℕ) {B : Set ℝ} (hB : 0 ∉ B) (v : PatchField) :
    let V := (evaluate k).range
    let S := eigenBand (T V weakKernelᗮ) B
    S.starProjection (V.orthogonalProjectionOnto ((nativeQuotient k).starProjection v)) =
      S.starProjection (V.orthogonalProjectionOnto v) := by
  dsimp only
  let V := (evaluate k).range
  let Z := nativeSpace k
  let z := V.orthogonalProjectionOnto (Z.starProjection v)
  have hz : (z : PatchField) ∈ V ⊓ weakKernelᗮᗮ := by
    have hZ : Z ≤ V := inf_le_left
    change V.starProjection (Z.starProjection v) ∈ V ⊓ weakKernelᗮᗮ
    rw [V.starProjection_eq_self_iff.mpr (hZ (Z.starProjection_apply_mem v)),
      Submodule.orthogonal_orthogonal]
    exact Z.starProjection_apply_mem v
  rw [five_cell_quotient_projection, map_sub, Submodule.orthogonalProjectionOnto_starProjection_of_le le_rfl]
  exact band_project_sub_native V weakKernelᗮ hB _ z hz

/-- The proposed order-320 bound on the intact patch, conditional on the admitted
product-rule correction and the eight feasible action enclosures. -/
theorem five_cell_order320_mass_le_of_exterior_actions
    (v h : PatchField) (hprod : v + h ∈ weakKernel) (hh : ‖h‖ ≤ 1 / Real.sqrt 320) :
    let V := (evaluate 320).range
    let W := weakKernelᗮ
    ∀ (recorded : Fin 8 → Vᗮ) (output : V),
      ‖recorded 0 - Vᗮ.orthogonalProjectionOnto v‖ ≤ 1 / 10000 →
      (∀ j : Fin 7, ‖recorded j.succ - C V W (recorded j.castSucc)‖ ≤ 1 / 10000) →
      ‖output - Fstar V W (recorded (Fin.last 7))‖ ≤ 1 / 10000 →
      ‖output‖ ≤ 599 / 2000 →
      ‖(closedBand (T V W) (1 / 20) (2299 / 10000)).starProjection
        (V.orthogonalProjectionOnto ((nativeQuotient 320).starProjection v))‖ ^ 2 <
        78178076 / 1000000 := by
  dsimp only
  intro recorded output h₀ hstep hfinal haccept
  have hnot : (0 : ℝ) ∉ Set.Icc (1 / 20) (2299 / 10000) := by norm_num
  rw [five_cell_band_projection_eq 320 hnot]
  have hc : ‖h‖ / Real.sqrt (1 / 20) ≤ 1 / 4 := by
    calc
      _ ≤ (1 / Real.sqrt 320) / Real.sqrt (1 / 20) :=
        div_le_div_of_nonneg_right hh (Real.sqrt_nonneg _)
      _ = _ := by
        rw [div_div, ← Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 320)]
        norm_num
  have hprod' : v + h ∈ weakKernelᗮᗮ := by simpa only [Submodule.orthogonal_orthogonal] using hprod
  exact band_mass_le_of_exterior_actions _ weakKernelᗮ v h hprod' hc _ _ h₀ hstep hfinal haccept

end FiveCell

end

end Navier.HangingFaceFlux.RepairContract.FiniteComparison.TailCoupling.SignedExterior

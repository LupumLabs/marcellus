import Mhd.Hall.Reversal.Lift
import Mathlib.Analysis.Normed.Operator.Compact.Basic
import Mathlib.RingTheory.Finiteness.Finsupp

/-!
# Full-window uncertainty of the loss history

A single finite-dimensional linear map collects all visible amplitudes and
extra measurements. Its kernel still contains a unit vector surviving almost
unchanged at short times. At the very same time compactness supplies an
orthogonal unit vector in that kernel with arbitrarily little surviving mass.
The two records agree exactly, including the separately recorded initial mass.

The minimax statements use least achievable uniform error bounds. This also
handles predictors with unbounded error, without a boundedness assumption
on the range of a real supremum.
-/

namespace Mhd.HallReversal

open Set Filter
open scoped Topology InnerProductSpace

noncomputable section

variable {X V : Type*} [NormedAddCommGroup X] [InnerProductSpace ℂ X]
  [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]

/-- Even jointly, finitely many linear measurements leave an infinite-dimensional kernel. -/
theorem observation_kernel_infinite (L : X →ₗ[ℂ] V) (hX : ¬ FiniteDimensional ℂ X) :
    ¬ FiniteDimensional ℂ (LinearMap.ker L) := by
  intro hker
  haveI := Module.Finite.equiv L.quotKerEquivRange.symm
  exact hX (Module.Finite.of_submodule_quotient (LinearMap.ker L))

/-- A blind input with prescribed unit mass. -/
theorem exists_blind_unit (L : X →ₗ[ℂ] V) (hX : ¬ FiniteDimensional ℂ X) :
    ∃ x : X, ‖x‖ = 1 ∧ L x = 0 := by
  have hker : LinearMap.ker L ≠ ⊥ := by
    intro h
    apply observation_kernel_infinite L hX
    rw [h]
    infer_instance
  obtain ⟨x, hL, hx⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hker
  refine ⟨(‖x‖ : ℂ)⁻¹ • x, norm_smul_inv_norm hx, ?_⟩
  rw [map_smul, LinearMap.mem_ker.mp hL, smul_zero]

/-- For any compact operator, a blind unit input can have arbitrarily small
output mass. Impose the additional linear constraints that the output be
orthogonal to each centre of a finite cover of the image of the unit ball. -/
theorem exists_blind_small (L : X →ₗ[ℂ] V) (hX : ¬ FiniteDimensional ℂ X)
    (A : X →L[ℂ] X) (hA : IsCompactOperator A) {δ : ℝ} (hδ : 0 < δ) :
    ∃ y : X, ‖y‖ = 1 ∧ L y = 0 ∧ ‖A y‖ ^ 2 < δ := by
  obtain ⟨K, hK, hsub⟩ :=
    IsCompactOperator.image_closedBall_subset_compact (f := A.toLinearMap) hA 1
  obtain ⟨s, _, hs, hcover⟩ := hK.finite_cover_balls (Real.sqrt_pos.mpr hδ)
  haveI := hs.fintype
  let B : X →ₗ[ℂ] (s → ℂ) :=
    LinearMap.pi (fun z : s => (innerₛₗ ℂ (z : X)).comp A.toLinearMap)
  obtain ⟨y, hy, hLB⟩ := exists_blind_unit (L.prod B) hX
  refine ⟨y, hy, congrArg Prod.fst hLB, ?_⟩
  have hym : A y ∈ K := hsub ⟨y, by simp [Metric.mem_closedBall, hy], rfl⟩
  obtain ⟨z, hz, hdist⟩ := mem_iUnion₂.mp (hcover hym)
  have horth : ⟪z, A y⟫_ℂ = 0 := congrFun (congrArg Prod.snd hLB) ⟨z, hz⟩
  rw [Metric.mem_ball, dist_comm, dist_eq_norm] at hdist
  have hsq := (sq_lt_sq₀ (norm_nonneg _) (Real.sqrt_nonneg _)).mpr hdist
  rw [Real.sq_sqrt hδ.le, norm_sub_sq (𝕜 := ℂ), horth, map_zero] at hsq
  linarith [sq_nonneg ‖z‖]

/-- Every set of requested times accumulating at zero from the right admits
two orthogonal unit inputs with the identical record `(0, 1)`. Their surviving
masses at a common requested time approach opposite ends of the unit interval. -/
theorem exists_blind_pair_on (F : ContractiveFlow X) (L : X →ₗ[ℂ] V)
    (hX : ¬ FiniteDimensional ℂ X) (hc : ∀ t > 0, IsCompactOperator (F.S t))
    {s : Set ℝ} (hs : ∃ᶠ t in 𝓝[>] (0 : ℝ), t ∈ s) {δ : ℝ} (hδ : 0 < δ) :
    ∃ t ∈ s, 0 < t ∧ ∃ x y : X, ‖x‖ = 1 ∧ ‖y‖ = 1 ∧ L x = 0 ∧ L y = 0 ∧
      ⟪x, y⟫_ℂ = 0 ∧ 1 - δ < ‖F.S t x‖ ^ 2 ∧ ‖F.S t y‖ ^ 2 < δ := by
  obtain ⟨x, hx, hLx⟩ := exists_blind_unit L hX
  have hlim : Tendsto (fun t => ‖F.S t x‖ ^ 2) (𝓝[>] (0 : ℝ)) (𝓝 1) := by
    have h := (((F.strong x 0 (mem_Ici.mpr le_rfl)).mono Ioi_subset_Ici_self).norm.pow 2).tendsto
    simpa [F.zero, hx] using h
  have hlarge := hlim.eventually_const_lt (sub_lt_self 1 hδ)
  have hpos : ∀ᶠ t in 𝓝[>] (0 : ℝ), 0 < t := self_mem_nhdsWithin
  obtain ⟨t, ht, ht₀, htx⟩ := (hs.and_eventually (hpos.and hlarge)).exists
  obtain ⟨y, hy, hLy, hty⟩ :=
    exists_blind_small (L.prod (innerₛₗ ℂ x)) hX (F.S t) (hc t ht₀) hδ
  exact ⟨t, ht, ht₀, x, y, hx, hy, hLx, congrArg Prod.fst hLy, congrArg Prod.snd hLy,
    htx, hty⟩

/-- A collision on the strictly positive portion of any nontrivial full window. -/
theorem exists_blind_pair (F : ContractiveFlow X) (L : X →ₗ[ℂ] V)
    (hX : ¬ FiniteDimensional ℂ X) (hc : ∀ t > 0, IsCompactOperator (F.S t))
    {T : ℝ} (hT : 0 < T) {δ : ℝ} (hδ : 0 < δ) :
    ∃ t ∈ Ioc 0 T, ∃ x y : X, ‖x‖ = 1 ∧ ‖y‖ = 1 ∧ L x = 0 ∧ L y = 0 ∧
      ⟪x, y⟫_ℂ = 0 ∧ 1 - δ < ‖F.S t x‖ ^ 2 ∧ ‖F.S t y‖ ^ 2 < δ := by
  have hs : ∀ᶠ t in 𝓝[>] (0 : ℝ), t ∈ Ioc 0 T := Ioc_mem_nhdsGT hT
  obtain ⟨t, ht, _, h⟩ := exists_blind_pair_on F L hX hc hs.frequently hδ
  exact ⟨t, ht, h⟩

/-- Uniform prediction of the mass deficit on the closed unit ball. The
predictor receives the full linear observation, initial squared norm and time. -/
def LossBoundOn (F : ContractiveFlow X) (L : X →ₗ[ℂ] V) (s : Set ℝ)
    (p : V → ℝ → ℝ → ℝ) (r : ℝ) : Prop :=
  ∀ x : X, ‖x‖ ≤ 1 → ∀ t ∈ s,
    |(‖x‖ ^ 2 - ‖F.S t x‖ ^ 2) - p (L x) (‖x‖ ^ 2) t| ≤ r

/-- Uniform prediction of the loss history over a full closed window. -/
abbrev LossBound (F : ContractiveFlow X) (L : X →ₗ[ℂ] V) (T : ℝ)
    (p : V → ℝ → ℝ → ℝ) (r : ℝ) : Prop :=
  LossBoundOn F L (Icc 0 T) p r

/-- Report the known loss at zero and half the initial mass thereafter. -/
def midpointLoss (_ : V) (m t : ℝ) : ℝ := if t = 0 then 0 else m / 2

omit [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V] in
@[simp] theorem midpointLoss_zero (v : V) (m : ℝ) : midpointLoss v m 0 = 0 := by
  simp [midpointLoss]

omit [FiniteDimensional ℂ V] in
/-- Contraction alone suffices to attain the half bound, including at time zero. -/
theorem midpointLoss_bound (F : ContractiveFlow X) (L : X →ₗ[ℂ] V)
    {s : Set ℝ} (hs : s ⊆ Ici 0) : LossBoundOn F L s midpointLoss (1 / 2) := by
  intro x hx t ht
  by_cases ht₀ : t = 0
  · simp [ht₀, F.zero]
  rw [midpointLoss, if_neg ht₀]
  have hsurv := (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mpr (F.contract (hs ht) x)
  have hmass := (sq_le_sq₀ (norm_nonneg _) zero_le_one).mpr hx
  exact abs_le.mpr ⟨by linarith, by linarith [sq_nonneg ‖F.S t x‖]⟩

omit [FiniteDimensional ℂ V] in
/-- At the single time zero the initial mass is still present, so the
nontrivial-window hypothesis in the half bound is essential. -/
theorem zero_window_minimax (F : ContractiveFlow X) (L : X →ₗ[ℂ] V) :
    IsLeast {r | ∃ p, LossBound F L 0 p r} 0 := by
  constructor
  · refine ⟨midpointLoss, ?_⟩
    intro x _ t ht
    have ht₀ := le_antisymm ht.2 ht.1
    simp [ht₀, F.zero]
  rintro r ⟨p, hp⟩
  exact (abs_nonneg _).trans (hp 0 (by simp) 0 (by simp))

/-- Any predictor on the common data must cover both ends of the loss interval. -/
theorem LossBoundOn.half_le {F : ContractiveFlow X} {L : X →ₗ[ℂ] V}
    {s : Set ℝ} {p : V → ℝ → ℝ → ℝ} {r : ℝ} (h : LossBoundOn F L s p r)
    (hX : ¬ FiniteDimensional ℂ X) (hc : ∀ t > 0, IsCompactOperator (F.S t))
    (hs : ∃ᶠ t in 𝓝[>] (0 : ℝ), t ∈ s) : 1 / 2 ≤ r := by
  apply le_of_forall_pos_lt_add
  intro δ hδ
  obtain ⟨t, ht, _, x, y, hx, hy, hLx, hLy, _, htx, hty⟩ :=
    exists_blind_pair_on F L hX hc hs hδ
  have hlow := (abs_le.mp (h x hx.le t ht)).1
  have hhigh := (abs_le.mp (h y hy.le t ht)).2
  rw [hx, hLx] at hlow
  rw [hy, hLy] at hhigh
  linarith

/-- The exact minimax error on any nonnegative time set accumulating at zero
from the right, with arbitrary nonlinear history predictors. -/
theorem accumulating_times_minimax (F : ContractiveFlow X) (L : X →ₗ[ℂ] V)
    (hX : ¬ FiniteDimensional ℂ X) (hc : ∀ t > 0, IsCompactOperator (F.S t))
    {s : Set ℝ} (hs₀ : s ⊆ Ici 0) (hs : ∃ᶠ t in 𝓝[>] (0 : ℝ), t ∈ s) :
    IsLeast {r | ∃ p, LossBoundOn F L s p r} (1 / 2) := by
  refine ⟨⟨midpointLoss, midpointLoss_bound F L hs₀⟩, ?_⟩
  rintro r ⟨p, hp⟩
  exact hp.half_le hX hc hs

/-- At every resolution, any finite linear record supplemented by initial
mass gives exactly one half minimax error over a nontrivial full window. -/
theorem full_window_minimax (F : ContractiveFlow X) (L : X →ₗ[ℂ] V)
    (hX : ¬ FiniteDimensional ℂ X) (hc : ∀ t > 0, IsCompactOperator (F.S t))
    {T : ℝ} (hT : 0 < T) :
    IsLeast {r | ∃ p, LossBound F L T p r} (1 / 2) := by
  have hs : ∀ᶠ t in 𝓝[>] (0 : ℝ), t ∈ Icc 0 T :=
    mem_of_superset (Ioc_mem_nhdsGT hT) Ioc_subset_Icc_self
  exact accumulating_times_minimax F L hX hc Icc_subset_Ici_self hs.frequently

/-- Continuity and correctness at zero are needed only on the single record
`(0, 1)` for this stronger obstruction. -/
theorem LossBoundOn.one_le {F : ContractiveFlow X} {L : X →ₗ[ℂ] V}
    {s : Set ℝ} {p : V → ℝ → ℝ → ℝ} {r : ℝ} (h : LossBoundOn F L s p r)
    (hX : ¬ FiniteDimensional ℂ X) (hc : ∀ t > 0, IsCompactOperator (F.S t))
    (hs : ∃ᶠ t in 𝓝[>] (0 : ℝ), t ∈ s)
    (hlim : Tendsto (p 0 1) (𝓝[>] (0 : ℝ)) (𝓝 0)) : 1 ≤ r := by
  apply le_of_forall_pos_lt_add
  intro δ hδ
  have hhalf := half_pos hδ
  have hpos : ∀ᶠ t in 𝓝[>] (0 : ℝ), 0 < t := self_mem_nhdsWithin
  obtain ⟨t, ht, ht₀, hpt⟩ := (hs.and_eventually
    (hpos.and (hlim.eventually_lt_const hhalf))).exists
  obtain ⟨y, hy, hLy, hty⟩ := exists_blind_small L hX (F.S t) (hc t ht₀) hhalf
  have hhigh := (abs_le.mp (h y hy.le t ht)).2
  rw [hy, hLy, one_pow] at hhigh
  linarith

/-- Requiring every reported history to be right-continuous at zero with
the exact initial value raises the minimax error to one. Reporting zero
throughout the window attains it. -/
theorem continuous_full_window_minimax (F : ContractiveFlow X) (L : X →ₗ[ℂ] V)
    (hX : ¬ FiniteDimensional ℂ X) (hc : ∀ t > 0, IsCompactOperator (F.S t))
    {T : ℝ} (hT : 0 < T) :
    IsLeast {r | ∃ p : V → ℝ → ℝ → ℝ,
      (∀ v m, p v m 0 = 0 ∧ ContinuousWithinAt (p v m) (Ici 0) 0) ∧
      LossBound F L T p r} 1 := by
  constructor
  · refine ⟨fun _ _ _ => 0, fun _ _ => ⟨rfl, continuousWithinAt_const⟩, ?_⟩
    intro x hx t ht
    have hsurv := (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mpr (F.contract ht.1 x)
    have hmass := (sq_le_sq₀ (norm_nonneg _) zero_le_one).mpr hx
    rw [sub_zero, abs_of_nonneg (sub_nonneg.mpr hsurv)]
    linarith [sq_nonneg ‖F.S t x‖]
  rintro r ⟨p, hp, h⟩
  have hs : ∀ᶠ t in 𝓝[>] (0 : ℝ), t ∈ Icc 0 T :=
    mem_of_superset (Ioc_mem_nhdsGT hT) Ioc_subset_Icc_self
  apply h.one_le hX hc hs.frequently
  obtain ⟨hzero, hcont⟩ := hp 0 1
  simpa only [hzero] using (hcont.mono Ioi_subset_Ici_self).tendsto

end

end Mhd.HallReversal

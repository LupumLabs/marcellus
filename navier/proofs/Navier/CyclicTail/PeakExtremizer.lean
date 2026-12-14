import Navier.CyclicTail.SwitchedRelaxation
import Navier.CyclicTail.DriftSupport
import Mathlib.Analysis.InnerProductSpace.Spectrum
import Mathlib.Analysis.Normed.Operator.Compact.FredholmAlternative

/-!
# Extremizing inputs for the transient peak

A cube cut approximates the drift in operator norm. Subtracting the
scalar background from the Gramian then gives a compact operator.
-/

namespace Navier.CyclicTail.Lattice.Relaxation.Transient

open scoped InnerProductSpace Topology
open ContinuousLinearMap Filter Module.End

set_option autoImplicit false
noncomputable section

local notation "Op" => Lattice →L[ℝ] Lattice

private theorem compact_inside (n : ℕ) : IsCompactOperator (inside n) := by
  let q := Fintype.piFinset (fun _ : Fin 3 => Finset.Icc (-(n : ℤ)) (n : ℤ))
  let e := lp.evalCLM ℝ (fun _ : Wave => Vec) 2
  let u := lp.singleContinuousLinearMap ℝ (fun _ : Wave => Vec) 2
  have eq : inside n = ∑ k ∈ q, (u k).comp (e k) := by
    apply ContinuousLinearMap.ext
    intro x
    apply lp.ext
    funext k
    have hk : k ∈ q ↔ ¬∃ i, n < (k i).natAbs := by
      simp only [q, Fintype.mem_piFinset, Finset.mem_Icc, not_exists]
      exact forall_congr' fun i => by omega
    simp only [inside, sub_apply, id_apply, lp.coeFn_sub, Pi.sub_apply, exterior_apply,
      sum_apply, comp_apply, u, lp.singleContinuousLinearMap_apply, lp.coeFn_sum, Finset.sum_apply]
    split
    · rename_i h
      rw [sub_self]
      exact (Finset.sum_eq_zero fun l hl =>
        lp.single_apply_ne _ _ _ (show k ≠ l from fun he => hk.mp (he.symm ▸ hl) h)).symm
    · rename_i h
      rw [sub_zero, Finset.sum_eq_single_of_mem k (hk.mpr h) (fun l _ hl =>
        lp.single_apply_ne _ _ _ (Ne.symm hl)), lp.single_apply_self]
      rfl
  rw [eq]
  apply (compactOperator (RingHom.id ℝ) Lattice Lattice).sum_mem
  intro k _
  exact ((isCompactOperator_id (E := Vec)).comp_clm (e k)).clm_comp (u k)

private theorem block_outer (n : ℕ) (k : Wave) (j : Fin 3) (s : Bool) (x : Lattice) :
    ‖block k j s (exterior n x (neighbor k j s))‖ ≤
      6 / ((n : ℝ) + 1) * ‖x (neighbor k j s)‖ := by
  let l := neighbor k j s
  rw [exterior_apply]
  split
  · rename_i h
    obtain ⟨i, hi⟩ := h
    have hw : ((n : ℝ) + 1) ^ 2 ≤ (weight l : ℝ) := by
      have hn : (n : ℤ) + 1 ≤ (l i).natAbs := by exact_mod_cast (Nat.succ_le_of_lt hi)
      have h := pow_le_pow_left₀ (by omega) hn 2
      rw [Int.natAbs_sq] at h
      exact_mod_cast h.trans (component_le_weight l i)
    have hy : |(k (j + 1) : ℝ)| ^ 2 ≤ (weight l : ℝ) := by
      have e : l (j + 1) = k (j + 1) :=
        if_neg ((by decide : ∀ i : Fin 3, i + 1 ≠ i) j)
      rw [sq_abs, ← e]
      exact_mod_cast component_le_weight l (j + 1)
    have hb : ((n : ℝ) + 1) * (|(k (j + 1) : ℝ)| + 1) ≤ 2 * (weight l : ℝ) := by
      linarith only [hw, hy, sq_nonneg (|(k (j + 1) : ℝ)| - ((n : ℝ) + 1)),
        sq_nonneg (n : ℝ), Nat.cast_nonneg (α := ℝ) n]
    have hp : (0 : ℝ) < weight l := lt_of_lt_of_le (by positivity) hw
    have hs : |(sign s : ℝ)| = 1 := by cases s <;> simp [sign]
    dsimp only [block]
    split
    · rw [norm_smul, Real.norm_eq_abs, abs_of_pos (show (0 : ℝ) < 3 / weight l by positivity)]
      calc
        _ ≤ 3 / (weight l : ℝ) * ((|(k (j + 1) : ℝ)| + 1) * ‖x l‖) := by
          refine mul_le_mul_of_nonneg_left
            ((norm_project_le _ _).trans ((norm_add_le _ _).trans ?_)) (by positivity)
          rw [norm_smul, norm_smul, Real.norm_eq_abs, abs_mul, hs, one_mul,
            PiLp.norm_single, norm_one, mul_one, add_mul, one_mul]
          exact add_le_add (mul_le_mul_of_nonneg_left (norm_project_le _ _) (abs_nonneg _))
            ((PiLp.norm_apply_le _ _).trans (norm_project_le _ _))
        _ ≤ _ := by
          rw [← mul_assoc]
          apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
          field_simp
          linarith only [hb]
    · rw [norm_zero]
      positivity
  · simp [block, project]
    positivity

/-- Cutting only the input suffices, including all outward crossings. -/
theorem drift_tail (n : ℕ) : ‖drift * exterior n‖ ≤ 36 / ((n : ℝ) + 1) := by
  rw [drift, operator, add_sub_cancel_left, Finset.sum_mul]
  refine (norm_sum_le _ _).trans ?_
  refine le_trans (Finset.sum_le_sum (g := fun _ => 12 / ((n : ℝ) + 1)) ?_) (by
    simp; ring_nf; exact le_rfl)
  intro j _
  rw [Finset.sum_mul]
  refine (norm_sum_le _ _).trans ?_
  refine le_trans (Finset.sum_le_sum (g := fun _ => 6 / ((n : ℝ) + 1)) ?_) (by
    simp; ring_nf; exact le_rfl)
  intro s _
  refine opNorm_le_bound _ (by positivity) fun x => ?_
  have mass : HasSum (fun k => ‖x (neighbor k j s)‖ ^ 2) (‖x‖ ^ 2) := by
    let e : Wave ≃ Wave :=
      { toFun := fun k => neighbor k j s
        invFun := fun k => neighbor k j (!s)
        left_inv := fun k => neighbor_reverse k j s
        right_inv := fun k => by simpa using neighbor_reverse k j (!s) }
    exact e.hasSum_iff.mpr (realization.parseval x)
  apply le_of_sq_le_sq _ (by positivity)
  rw [mul_pow]
  refine hasSum_le ?_ (realization.parseval _) (mass.mul_left ((6 / ((n : ℝ) + 1)) ^ 2))
  intro k
  rw [← mul_pow]
  exact pow_le_pow_left₀ (norm_nonneg _) (block_outer n k j s x) 2

theorem compact_drift : IsCompactOperator drift ∧ IsCompactOperator (adjoint drift) := by
  have lim : Tendsto (fun n => drift.comp (inside n)) atTop (𝓝 drift) := by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    have h := (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).const_mul 36
    simp only [mul_zero, ← mul_div_assoc, mul_one] at h
    refine squeeze_zero (fun _ => norm_nonneg _) (fun n => ?_) h
    rw [norm_sub_rev]
    change ‖drift - drift * (1 - exterior n)‖ ≤ _
    rw [mul_sub, mul_one, sub_sub_cancel]
    exact drift_tail n
  refine ⟨isCompactOperator_of_tendsto lim (Eventually.of_forall fun n =>
    (compact_inside n).clm_comp drift), ?_⟩
  refine isCompactOperator_of_tendsto ((adjoint.continuous.tendsto drift).comp lim)
    (Eventually.of_forall fun n => ?_)
  have self : adjoint (inside n) = inside n := by
    apply ContinuousLinearMap.ext
    intro x
    apply ext_inner_right ℝ
    intro y
    rw [adjoint_inner_left, inside, sub_apply, sub_apply, id_apply, id_apply, inner_sub_right,
      inner_sub_left, exterior_inner]
  simp only [Function.comp_apply, adjoint_comp, self]
  exact (compact_inside n).comp_clm (adjoint drift)

private theorem exp_compact {T : Op} (h : IsCompactOperator T) :
    IsCompactOperator (NormedSpace.exp T - (1 : Op)) ∧
    ∀ x : Lattice, T x = 0 → NormedSpace.exp T x = x := by
  let f (n : ℕ) : Op := ((n.factorial : ℝ)⁻¹) • T ^ n
  have hs : Summable f := NormedSpace.expSeries_summable' T
  have lim : Tendsto (fun s : Finset ℕ => ∑ n ∈ s, f (n + 1)) atTop
      (𝓝 (NormedSpace.exp T - 1)) := by
    have eq : NormedSpace.exp T - 1 = ∑' n, f (n + 1) := by
      rw [NormedSpace.exp_eq_tsum ℝ]
      change (∑' n, f n) - 1 = _
      rw [hs.tsum_eq_zero_add]
      simp [f]
    rw [eq]
    exact ((summable_nat_add_iff 1).mpr hs).hasSum
  constructor
  · refine isCompactOperator_of_tendsto lim (Eventually.of_forall fun s => ?_)
    apply (compactOperator (RingHom.id ℝ) Lattice Lattice).sum_mem
    intro n _
    simp only [f, pow_succ]
    exact (h.clm_comp (T ^ n)).smul (((n + 1).factorial : ℝ)⁻¹)
  intro x hx
  have ev : Continuous (fun A : Op => A x) := by fun_prop
  have ht := (ev.tendsto _).comp lim
  have eq : (NormedSpace.exp T - 1) x = 0 := by
    apply tendsto_nhds_unique ht
    simp only [Function.comp_def, sum_apply, f, pow_succ, smul_apply, mul_apply_eq_comp,
      hx, map_zero, smul_zero, Finset.sum_const_zero]
    exact tendsto_const_nhds
  exact sub_eq_zero.mp eq

/-- The whole amplitude family, in the norm used to define the peak. -/
def gainMap (t a : ℝ) : Op := Real.exp (t / 20) • NormedSpace.exp (t • (-atAmplitude a))

theorem gainMap_factor (t a : ℝ) : gainMap t a =
    Real.exp (-(19 / 20) * t) • NormedSpace.exp ((-(t * a) / 6) • drift) := by
  rw [gainMap, exposureFlow_const, exposureFlow, smul_smul, ← Real.exp_add]
  congr 2
  ring

theorem gainMap_compact (t a : ℝ) :
    IsCompactOperator (gainMap t a - Real.exp (-(19 / 20) * t) • (1 : Op)) ∧
    IsCompactOperator (adjoint (gainMap t a) - Real.exp (-(19 / 20) * t) • (1 : Op)) := by
  rw [gainMap_factor, ← smul_sub, map_smulₛₗ, RCLike.conj_to_real, ← smul_sub,
    ← star_eq_adjoint, NormedSpace.star_exp, star_eq_adjoint, map_smulₛₗ, RCLike.conj_to_real]
  exact ⟨(exp_compact (T := (-(t * a) / 6) • drift)
    (compact_drift.1.smul (-(t * a) / 6))).1.smul (Real.exp (-(19 / 20) * t)),
    (exp_compact (T := (-(t * a) / 6) • adjoint drift)
      (compact_drift.2.smul (-(t * a) / 6))).1.smul (Real.exp (-(19 / 20) * t))⟩

section Singular

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

/-- A near-maximizing input has small singular residual. -/
theorem singular_residual (T : H →L[ℝ] H) (x : H) :
    ‖adjoint T (T x) - ‖T‖ ^ 2 • x‖ ^ 2 ≤
      ‖T‖ ^ 2 * ((‖T‖ * ‖x‖) ^ 2 - ‖T x‖ ^ 2) := by
  rw [norm_sub_sq_real, norm_smul, Real.norm_of_nonneg (sq_nonneg _),
    real_inner_smul_right, adjoint_inner_left, real_inner_self_eq_norm_sq]
  have h := (adjoint T).le_opNorm (T x)
  rw [adjoint.norm_map] at h
  linarith only [pow_le_pow_left₀ (norm_nonneg _) h 2]

def topInputs (T : H →L[ℝ] H) : Submodule ℝ H :=
  eigenspace (adjoint T * T).toLinearMap (‖T‖ ^ 2)

theorem mem_topInputs (T : H →L[ℝ] H) (x : H) :
    x ∈ topInputs T ↔ ‖T x‖ = ‖T‖ * ‖x‖ := by
  rw [topInputs, mem_eigenspace_iff]
  change adjoint T (T x) = _ ↔ _
  constructor
  · intro h
    have eq := adjoint_inner_left T x (T x)
    rw [h, real_inner_smul_left, real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq] at eq
    exact (sq_eq_sq₀ (norm_nonneg _) (by positivity)).mp (by rw [mul_pow]; exact eq.symm)
  intro h
  have b := singular_residual T x
  rw [h, sub_self, mul_zero] at b
  exact sub_eq_zero.mp (norm_eq_zero.mp (by nlinarith only [b]))

/-- No spectral gap assumption. Fredholm boundedness below would strictly
improve the operator norm. -/
theorem topInputs_finite {T : H →L[ℝ] H} {r : ℝ}
    (hc : IsCompactOperator (adjoint T * T - r • (1 : H →L[ℝ] H)))
    (hp : 0 < ‖T‖) (hr : r < ‖T‖ ^ 2) :
    topInputs T ≠ ⊥ ∧ FiniteDimensional ℝ (topInputs T) := by
  let D := adjoint T * T - r • (1 : H →L[ℝ] H)
  let μ := ‖T‖ ^ 2 - r
  have ne : μ ≠ 0 := (sub_pos.mpr hr).ne'
  have eq : D - μ • (1 : H →L[ℝ] H) = adjoint T * T - ‖T‖ ^ 2 • (1 : H →L[ℝ] H) := by
    dsimp only [D, μ]
    rw [sub_smul]
    abel
  have e : topInputs T = eigenspace D.toLinearMap μ := by
    ext x
    rw [topInputs, mem_eigenspace_iff, mem_eigenspace_iff, ← sub_eq_zero,
      ← sub_eq_zero (a := D.toLinearMap x)]
    exact iff_of_eq (congrArg (· = 0) (DFunLike.congr_fun eq x)).symm
  rw [e]
  refine ⟨?_, finite_dimensional_eigenspace hc μ ne⟩
  rw [← hasEigenvalue_iff]
  by_contra bad
  obtain ⟨c, pos, low⟩ := antilipschitzWith_iff_exists_mul_le_norm.mp
    (hc.antilipschitz_of_not_hasEigenvalue ne bad)
  change ∀ x, c * ‖x‖ ≤ ‖(D - μ • (1 : H →L[ℝ] H)) x‖ at low
  rw [eq] at low
  refine (lt_irrefl ‖T‖) (lt_of_le_of_lt (b := Real.sqrt (‖T‖ ^ 2 - c ^ 2 / ‖T‖ ^ 2))
    (opNorm_le_of_unit_norm (Real.sqrt_nonneg _) ?_)
    ((Real.sqrt_lt' hp).mpr (sub_lt_self _ (by positivity))))
  intro x hx
  have h := (pow_le_pow_left₀ (by positivity) (low x) 2).trans (singular_residual T x)
  rw [hx, mul_one, mul_one] at h
  apply Real.le_sqrt_of_sq_le
  rw [le_sub_comm, div_le_iff₀ (by positivity)]
  rwa [mul_comm]

theorem topInputs_unit {T : H →L[ℝ] H} (h : topInputs T ≠ ⊥) :
    ∃ x : H, ‖x‖ = 1 ∧ ‖T x‖ = ‖T‖ := by
  obtain ⟨x, hx, ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot h
  have norm : ‖‖x‖⁻¹ • x‖ = 1 := by
    rw [norm_smul, Real.norm_of_nonneg (by positivity), inv_mul_cancel₀ (norm_ne_zero_iff.mpr ne)]
  refine ⟨_, norm, ?_⟩
  rw [(mem_topInputs T _).mp ((topInputs T).smul_mem ‖x‖⁻¹ hx), norm, mul_one]

end Singular

theorem gainMap_gram_compact (t a : ℝ) :
    IsCompactOperator (adjoint (gainMap t a) * gainMap t a -
      Real.exp (-(19 / 20) * t) ^ 2 • (1 : Op)) := by
  let d := Real.exp (-(19 / 20) * t)
  let T := gainMap t a
  have eq : adjoint T * T - d ^ 2 • (1 : Op) =
      adjoint T * (T - d • (1 : Op)) + d • (adjoint T - d • (1 : Op)) := by
    rw [mul_sub, mul_smul_comm, mul_one, smul_sub, smul_smul, sq]
    abel
  rw [eq]
  exact ((gainMap_compact t a).1.clm_comp (adjoint T)).add ((gainMap_compact t a).2.smul d)

theorem gainMap_finite (t a : ℝ) (h : Real.exp (-(19 / 20) * t) < ‖gainMap t a‖) :
    topInputs (gainMap t a) ≠ ⊥ ∧ FiniteDimensional ℝ (topInputs (gainMap t a)) :=
  topInputs_finite (gainMap_gram_compact t a) ((Real.exp_pos _).trans h)
    (pow_lt_pow_left₀ h (Real.exp_pos _).le (by decide : 2 ≠ 0))

/-- Near-maximizing sequences cannot lose mass to distant modes. -/
theorem gainMap_subseq {t a : ℝ} (h : Real.exp (-(19 / 20) * t) < ‖gainMap t a‖)
    (x : ℕ → Lattice) (unit : ∀ n, ‖x n‖ = 1)
    (near : Tendsto (fun n => ‖gainMap t a (x n)‖) atTop (𝓝 ‖gainMap t a‖)) :
    ∃ (y : Lattice) (φ : ℕ → ℕ), StrictMono φ ∧ Tendsto (x ∘ φ) atTop (𝓝 y) ∧
      ‖y‖ = 1 ∧ ‖gainMap t a y‖ = ‖gainMap t a‖ := by
  let T := gainMap t a
  let r := Real.exp (-(19 / 20) * t) ^ 2
  let D := adjoint T * T - r • (1 : Op)
  have ne : ‖T‖ ^ 2 - r ≠ 0 :=
    (sub_pos.mpr (pow_lt_pow_left₀ h (Real.exp_pos _).le (by decide : 2 ≠ 0))).ne'
  have small : Tendsto (fun n => adjoint T (T (x n)) - ‖T‖ ^ 2 • x n) atTop (𝓝 0) := by
    have lim := ((tendsto_const_nhds (x := ‖T‖ ^ 2)).sub (near.pow 2)).const_mul (‖T‖ ^ 2)
    have lim' := lim.sqrt
    simp only [T, sub_self, mul_zero, Real.sqrt_zero] at lim'
    rw [tendsto_zero_iff_norm_tendsto_zero]
    refine squeeze_zero (fun _ => norm_nonneg _) (fun n => Real.le_sqrt_of_sq_le ?_) lim'
    simpa only [unit, mul_one] using singular_residual T (x n)
  have hc : IsCompactOperator D := gainMap_gram_compact t a
  obtain ⟨K, hK, sub⟩ := hc.image_closedBall_subset_compact (f := D.toLinearMap) 1
  obtain ⟨z, _, φ, mono, lim⟩ := hK.tendsto_subseq (x := fun n => D (x n))
    (fun n => sub ⟨x n, by simp [Metric.mem_closedBall, unit], rfl⟩)
  have conv : Tendsto (x ∘ φ) atTop (𝓝 ((‖T‖ ^ 2 - r)⁻¹ • z)) := by
    have b := (lim.sub (small.comp mono.tendsto_atTop)).const_smul (‖T‖ ^ 2 - r)⁻¹
    rw [sub_zero] at b
    refine b.congr' (Eventually.of_forall fun n => ?_)
    simp only [Function.comp_apply, D, sub_apply, mul_apply_eq_comp, smul_apply,
      show (1 : Op) (x (φ n)) = x (φ n) from rfl, sub_sub_sub_cancel_left, ← sub_smul, inv_smul_smul₀ ne]
  refine ⟨_, φ, mono, conv, tendsto_nhds_unique conv.norm ?_,
    tendsto_nhds_unique ((T.continuous.tendsto _).comp conv).norm (near.comp mono.tendsto_atTop)⟩
  simp only [Function.comp_apply, unit]
  exact tendsto_const_nhds

private theorem longitudinal_zero (k : Wave) (c : ℝ) :
    drift (lp.single 2 k (c • waveVec k)) = 0 ∧
    adjoint drift (lp.single 2 k (c • waveVec k)) = 0 := by
  constructor
  · refine lp.ext (funext fun l => ?_)
    rw [drift_action]
    refine Finset.sum_eq_zero fun j _ => Finset.sum_eq_zero fun s _ => ?_
    by_cases he : neighbor l j s = k
    · subst k
      rw [lp.single_apply_self, block_longitudinal]
    rw [lp.single_apply_ne _ _ _ he]
    simpa only [zero_smul] using block_longitudinal l j s 0
  apply ext_inner_right ℝ
  intro y
  rw [adjoint_inner_left, lp.inner_single_left, drift_action, inner_zero_left,
    inner_sum]
  refine Finset.sum_eq_zero fun j _ => ?_
  rw [inner_sum]
  refine Finset.sum_eq_zero fun s _ => ?_
  rw [real_inner_comm, block_inner, project_longitudinal]
  simp [edge]

private theorem scalar_fixed (t a : ℝ) {x : Lattice}
    (h : drift x = 0) (h' : adjoint drift x = 0) :
    gainMap t a x = Real.exp (-(19 / 20) * t) • x ∧
    adjoint (gainMap t a) x = Real.exp (-(19 / 20) * t) • x := by
  let b := -(t * a) / 6
  rw [gainMap_factor, map_smulₛₗ, RCLike.conj_to_real, ← star_eq_adjoint,
    NormedSpace.star_exp, star_eq_adjoint, map_smulₛₗ, RCLike.conj_to_real,
    smul_apply, smul_apply]
  rw [(exp_compact (T := b • drift) (compact_drift.1.smul b)).2 x
      (by rw [smul_apply, h, smul_zero]),
    (exp_compact (T := b • adjoint drift) (compact_drift.2.smul b)).2 x
      (by rw [smul_apply, h', smul_zero])]
  exact ⟨rfl, rfl⟩

private theorem top_orthogonal {t a : ℝ} (h : Real.exp (-(19 / 20) * t) < ‖gainMap t a‖)
    {x : Lattice} (hx : x ∈ topInputs (gainMap t a))
    {z : Lattice} (hz : drift z = 0) (hz' : adjoint drift z = 0) : ⟪x, z⟫_ℝ = 0 := by
  have b := scalar_fixed t a hz hz'
  rw [topInputs, mem_eigenspace_iff] at hx
  change adjoint (gainMap t a) (gainMap t a x) = _ at hx
  have eq := congrArg (fun y => ⟪y, z⟫_ℝ) hx
  rw [adjoint_inner_left, b.1, real_inner_smul_right, ← adjoint_inner_right,
    b.2, real_inner_smul_right, real_inner_smul_left] at eq
  have pos := pow_lt_pow_left₀ h (Real.exp_pos _).le (by decide : 2 ≠ 0)
  apply mul_left_cancel₀ (sub_pos.mpr pos).ne'
  linarith only [eq]

/-- Above the scalar background every maximizing input lies on the
undeleted sites, even though the operator was extended to the full lattice. -/
theorem gainMap_exterior {t a : ℝ} (h : Real.exp (-(19 / 20) * t) < ‖gainMap t a‖)
    {x : Lattice} (hx : x ∈ topInputs (gainMap t a)) : exterior 2 x = x := by
  let z := x - exterior 2 x
  have hz : exterior 2 z = 0 := by unfold z; rw [map_sub, exterior_idem, sub_self]
  have eq := top_orthogonal h hx (z := z)
    (by rw [← drift_exterior_two, hz, map_zero])
    (by rw [← adjoint_drift_exterior_two, hz, map_zero])
  apply Eq.symm
  apply sub_eq_zero.mp
  apply (inner_self_eq_zero (𝕜 := ℝ)).mp
  change ⟪x - exterior 2 x, z⟫_ℝ = 0
  rw [inner_sub_left, exterior_inner, hz, inner_zero_right, sub_zero, eq]

theorem gainMap_transverse {t a : ℝ} (h : Real.exp (-(19 / 20) * t) < ‖gainMap t a‖)
    {x : Lattice} (hx : x ∈ topInputs (gainMap t a)) (k : Wave) : transverse k (x k) := by
  obtain ⟨l, r⟩ := longitudinal_zero k 1
  have eq := top_orthogonal h hx l r
  rw [lp.inner_single_right, one_smul, real_inner_comm] at eq
  simpa only [transverse, waveVec, PiLp.inner_apply, Real.inner_apply] using eq

/-- The scalar background is present on infinitely many surviving sites. -/
theorem gainMap_background (t a : ℝ) :
    ∃ u : ℕ → Lattice, Orthonormal ℝ u ∧
      ∀ i, exterior 2 (u i) = u i ∧ ‖gainMap t a (u i)‖ = Real.exp (-(19 / 20) * t) := by
  let k (i : ℕ) : Wave := ![(i : ℤ) + 3, 0, 0]
  let c (i : ℕ) := ‖waveVec (k i)‖⁻¹
  let u (i : ℕ) : Lattice := lp.single 2 (k i) (c i • waveVec (k i))
  have unit (i : ℕ) : ‖u i‖ = 1 := by
    have ne : waveVec (k i) ≠ 0 := by
      intro e
      have h := congrArg (fun v : Vec => v 0) e
      simp [waveVec, k] at h
      linarith [Nat.cast_nonneg (α := ℝ) i]
    unfold u c
    rw [lp.norm_single (by norm_num : (0 : ENNReal) < 2), norm_smul,
      Real.norm_of_nonneg (by positivity), inv_mul_cancel₀ (norm_ne_zero_iff.mpr ne)]
  refine ⟨u, ⟨unit, ?_⟩, ?_⟩
  · intro i j hij
    have ne : k i ≠ k j := by
      intro e
      exact hij (by simpa [k] using congrFun e 0)
    unfold u
    rw [lp.inner_single_left, lp.single_apply_ne _ _ _ ne, inner_zero_right]
  intro i
  constructor
  · refine lp.ext (funext fun l => ?_)
    rw [exterior_apply]
    split
    · rfl
    · rename_i hl
      symm
      exact lp.single_apply_ne _ _ _ (show l ≠ k i from fun e =>
        hl ⟨0, by rw [e]; simp [k]; omega⟩)
  obtain ⟨l, r⟩ := longitudinal_zero (k i) (c i)
  rw [(scalar_fixed t a l r).1, norm_smul, Real.norm_of_nonneg (Real.exp_pos _).le]
  change _ * ‖u i‖ = _
  rw [unit, mul_one]

/-- Strict excess is necessary as well as sufficient for finite multiplicity. -/
theorem gainMap_finite_iff (t a : ℝ) :
    FiniteDimensional ℝ (topInputs (gainMap t a)) ↔ Real.exp (-(19 / 20) * t) < ‖gainMap t a‖ := by
  refine ⟨fun hf => ?_, fun h => (gainMap_finite t a h).2⟩
  by_contra bad
  obtain ⟨u, hu, bg⟩ := gainMap_background t a
  have mem (i : ℕ) : u i ∈ topInputs (gainMap t a) := by
    rw [mem_topInputs, hu.1 i, mul_one]
    refine le_antisymm (by simpa only [hu.1 i, mul_one] using (gainMap t a).le_opNorm (u i)) ?_
    exact (le_of_not_gt bad).trans_eq (bg i).2.symm
  let v (i : ℕ) : topInputs (gainMap t a) := ⟨u i, mem i⟩
  have ortho : Orthonormal ℝ v := ⟨hu.1, fun _ _ h => hu.2 h⟩
  exact @not_finite ℕ _ ortho.linearIndependent.finite

/-- The unit input belongs to the deleted lattice even in the equality case. -/
theorem gainMap_attained (t a : ℝ) :
    ∃ x : Lattice, ‖x‖ = 1 ∧ exterior 2 x = x ∧ ‖gainMap t a x‖ = ‖gainMap t a‖ := by
  by_cases h : Real.exp (-(19 / 20) * t) < ‖gainMap t a‖
  · obtain ⟨x, hx, eq⟩ := topInputs_unit (gainMap_finite t a h).1
    exact ⟨x, hx, gainMap_exterior h ((mem_topInputs _ _).mpr (by rw [eq, hx, mul_one])), eq⟩
  obtain ⟨u, hu, bg⟩ := gainMap_background t a
  refine ⟨u 0, hu.1 0, (bg 0).1, le_antisymm ?_ ((le_of_not_gt h).trans_eq (bg 0).2.symm)⟩
  simpa only [hu.1 0, mul_one] using (gainMap t a).le_opNorm (u 0)

/-- At a positive peak both ends of every maximizing orbit lie on the
same Rayleigh level. Only the orbit is differentiated. -/
theorem gainMap_stationary {t a : ℝ} (pos : 0 < t) (high : 0 < ‖gainMap t a‖)
    (wins : ∀ s : ℝ, 0 ≤ s → ‖gainMap s a‖ ≤ ‖gainMap t a‖)
    {x : Lattice} (hx : x ∈ topInputs (gainMap t a)) :
    ⟪x, atAmplitude a x⟫_ℝ = 1 / 20 * ‖x‖ ^ 2 ∧
    ⟪gainMap t a x, atAmplitude a (gainMap t a x)⟫_ℝ = 1 / 20 * ‖gainMap t a x‖ ^ 2 := by
  have norm := (mem_topInputs _ _).mp hx
  have localMax : IsLocalMax (fun s => ‖gainMap s a x‖ ^ 2) t := by
    refine IsMaxOn.isLocalMax (s := Set.Ici (0 : ℝ)) ?_ (Ici_mem_nhds pos)
    intro s hs
    dsimp only
    rw [norm]
    exact pow_le_pow_left₀ (norm_nonneg _) ((gainMap s a).le_of_opNorm_le (wins s hs) x) 2
  have d := ((hasDerivAt_id' t).div_const 20).exp
  have left : HasDerivAt (fun s => gainMap s a x)
      ((1 / 20 : ℝ) • gainMap t a x - gainMap t a (atAmplitude a x)) t := by
    refine (d.smul ((hasDerivAt_exp_smul_const (-atAmplitude a) t).clm_apply
      (hasDerivAt_const t x))).congr_deriv ?_
    simp only [gainMap, mul_apply_eq_comp, neg_apply, map_neg, smul_apply, map_zero, add_zero]
    module
  have right : HasDerivAt (fun s => gainMap s a x)
      ((1 / 20 : ℝ) • gainMap t a x - atAmplitude a (gainMap t a x)) t := by
    refine (d.smul ((hasDerivAt_exp_smul_const' (-atAmplitude a) t).clm_apply
      (hasDerivAt_const t x))).congr_deriv ?_
    simp only [gainMap, mul_apply_eq_comp, neg_apply, smul_apply, map_smul, map_zero, add_zero]
    module
  have e := localMax.hasDerivAt_eq_zero left.norm_sq
  have f := localMax.hasDerivAt_eq_zero right.norm_sq
  rw [topInputs, mem_eigenspace_iff] at hx
  change adjoint (gainMap t a) (gainMap t a x) = _ at hx
  rw [inner_sub_right, real_inner_smul_right, real_inner_self_eq_norm_sq,
    ← adjoint_inner_left, hx, real_inner_smul_left, norm, mul_pow] at e
  rw [inner_sub_right, real_inner_smul_right, real_inner_self_eq_norm_sq] at f
  constructor
  · apply mul_left_cancel₀ (pow_pos high 2).ne'
    linarith only [e]
  · linarith only [f]

end
end Navier.CyclicTail.Lattice.Relaxation.Transient

/-- info: 'Navier.CyclicTail.Lattice.Relaxation.Transient.drift_tail' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.CyclicTail.Lattice.Relaxation.Transient.drift_tail

/-- info: 'Navier.CyclicTail.Lattice.Relaxation.Transient.compact_drift' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.CyclicTail.Lattice.Relaxation.Transient.compact_drift

/-- info: 'Navier.CyclicTail.Lattice.Relaxation.Transient.gainMap_factor' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.CyclicTail.Lattice.Relaxation.Transient.gainMap_factor

/-- info: 'Navier.CyclicTail.Lattice.Relaxation.Transient.gainMap_compact' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.CyclicTail.Lattice.Relaxation.Transient.gainMap_compact

/-- info: 'Navier.CyclicTail.Lattice.Relaxation.Transient.singular_residual' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.CyclicTail.Lattice.Relaxation.Transient.singular_residual

/-- info: 'Navier.CyclicTail.Lattice.Relaxation.Transient.mem_topInputs' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.CyclicTail.Lattice.Relaxation.Transient.mem_topInputs

/-- info: 'Navier.CyclicTail.Lattice.Relaxation.Transient.topInputs_finite' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.CyclicTail.Lattice.Relaxation.Transient.topInputs_finite

/-- info: 'Navier.CyclicTail.Lattice.Relaxation.Transient.topInputs_unit' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.CyclicTail.Lattice.Relaxation.Transient.topInputs_unit

/-- info: 'Navier.CyclicTail.Lattice.Relaxation.Transient.gainMap_gram_compact' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.CyclicTail.Lattice.Relaxation.Transient.gainMap_gram_compact

/-- info: 'Navier.CyclicTail.Lattice.Relaxation.Transient.gainMap_finite' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.CyclicTail.Lattice.Relaxation.Transient.gainMap_finite

/-- info: 'Navier.CyclicTail.Lattice.Relaxation.Transient.gainMap_subseq' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.CyclicTail.Lattice.Relaxation.Transient.gainMap_subseq

/-- info: 'Navier.CyclicTail.Lattice.Relaxation.Transient.gainMap_background' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.CyclicTail.Lattice.Relaxation.Transient.gainMap_background

/-- info: 'Navier.CyclicTail.Lattice.Relaxation.Transient.gainMap_finite_iff' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.CyclicTail.Lattice.Relaxation.Transient.gainMap_finite_iff

/-- info: 'Navier.CyclicTail.Lattice.Relaxation.Transient.gainMap_attained' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.CyclicTail.Lattice.Relaxation.Transient.gainMap_attained

/-- info: 'Navier.CyclicTail.Lattice.Relaxation.Transient.gainMap_exterior' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.CyclicTail.Lattice.Relaxation.Transient.gainMap_exterior

/-- info: 'Navier.CyclicTail.Lattice.Relaxation.Transient.gainMap_transverse' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.CyclicTail.Lattice.Relaxation.Transient.gainMap_transverse

/-- info: 'Navier.CyclicTail.Lattice.Relaxation.Transient.gainMap_stationary' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.CyclicTail.Lattice.Relaxation.Transient.gainMap_stationary

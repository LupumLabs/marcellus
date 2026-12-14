import Mhd.Frontiers.RankOneKypSparseMoving
import Mhd.Frontiers.RankOneKypStrictTangentRecovery

/-! A moving sparse witness gives a feasible tangent matrix after a vanishing
margin relaxation. Only the storage needs to converge in this comparison. -/

namespace Mhd.RankOneKypSparseLimit

open Matrix Filter Topology RankOneKypCollisionBase RankOneKypLowerCertificates
open RankOneKypGrowthData RankOneKypPerspective RankOneKypRecoveryBounds
open RankOneKypStrictTangent RankOneKypSparseMoving RankOneKypTraceGap
open RankOneKypWitness (StrictFeasible)

noncomputable section

def Trial (p : ReducedPoint) (η : ℝ) : Prop :=
  p.ρ = 1 + η ^ 2 ∧
  StrictFeasible (storage p) (p.A / p.W) (p.B / p.W) p.W p.ρ (4 / 3 - η) (η ^ 2)

variable {p : ReducedPoint} {η : ℝ}

theorem Trial.outer (h : Trial p η) : RankOneKypTailBounds.OuterFeasible p := by
  have ho := RankOneKypOuterProjection.outer_of_strict h.2
  have he : ofStorage (storage p) (p.A / p.W) (p.B / p.W) p.W p.ρ = p := by
    have hw := h.2.w_pos.ne'
    simp only [ofStorage, mul_div_cancel₀ _ hw]
    rfl
  rwa [he] at ho

private theorem endpoint_eq (p : ReducedPoint) (h : 0 < p.W) (q : ℝ) :
    endpoint p q = pencil (storage p) (p.A / p.W) (p.B / p.W) (q * p.W) (4 / 3) :=
  (terminal_pencil_eq_blocks p h.ne' q).symm

private theorem restore_symm (U : Mat4) (t : ℝ) : (restoration U t).IsSymm := by
  simp only [Matrix.IsSymm, restoration, lowerProjector, transpose_add, transpose_smul, transpose_mul,
    transpose_transpose, diagonal_transpose, Matrix.mul_assoc]

private theorem storage_limit {ι : Type*} {l : Filter ι} {p : ι → ReducedPoint} {r : Root}
    (hp : Tendsto (fun i => coordinates (p i)) l (𝓝 (coordinates r.point))) :
    Tendsto (fun i => storage (p i)) l (𝓝 (storage r.point)) := by
  have hv := tendsto_pi_nhds.mp hp
  apply tendsto_pi_nhds.mpr
  intro i
  apply tendsto_pi_nhds.mpr
  intro j
  fin_cases i <;> fin_cases j <;>
    first | exact tendsto_const_nhds | exact hv 0 | exact hv 1 | exact hv 2 | exact hv 3

private theorem restore_limit {ι : Type*} {l : Filter ι} {p : ι → ReducedPoint} {r : Root}
    {η : ι → ℝ} (hη : Tendsto η l (𝓝 0))
    (hp : Tendsto (fun i => coordinates (p i)) l (𝓝 (coordinates r.point))) :
    Tendsto (fun i => restoration (storage (p i)) (4 / 3 - η i)) l (𝓝 (penalty r)) := by
  have hc : ContinuousAt (fun x : Mat4 × ℝ => restoration x.1 (4 / 3 - x.2))
      (storage r.point, 0) := by
    unfold restoration
    fun_prop (disch := norm_num)
  simpa only [Function.comp_def, sub_zero, penalty] using
    hc.tendsto.comp ((storage_limit hp).prodMk_nhds hη)

private theorem scaled_slack (h : Trial p η) (hη : 0 < η) :
    (η⁻¹ • endpoint p 1 - restoration (storage p) (4 / 3 - η)).PosSemidef := by
  have hs := h.2.pencil_w_posSemidef
  rw [pencil_restoration, sub_sub_cancel] at hs
  have he := endpoint_eq p h.2.w_pos 1
  rw [one_mul] at he
  rw [← he] at hs
  simpa only [smul_sub, inv_smul_smul₀ hη.ne'] using hs.smul (inv_nonneg.mpr hη.le)

/-- The comparison matrix is the actual lower endpoint divided by η.
No bound on the difference quotient of the design is needed. -/
private theorem pairing (r : Root) (h : Trial p η) (hη : 0 < η) (ε : ℝ)
    (he : (restoration (storage p) (4 / 3 - η) - demand r 1 (-ε)).PosDef) :
    sparsePrice r 0 1 (-ε) * η ≤ trace (multiplier r * endpoint p 1) := by
  let X := η⁻¹ • endpoint p 1
  have hx : (X - demand r 1 (-ε)).PosSemidef := by
    simpa only [sub_add_sub_cancel] using (scaled_slack h hη).add he.posSemidef
  have hm : trace (multiplier r * X) ∈ sparseCosts r 0 1 (-ε) := by
    apply (sparse_cost_iff ..).mpr
    refine ⟨X, ?_, ?_, hx, by simpa using hx, by simp⟩
    · simpa only [sub_add_cancel] using
        (isHermitian_iff_isSymm.mp hx.isHermitian).add (demand_symm r 1 (-ε))
    · ext i
      fin_cases i <;> simp [X, cross, endpoint, cons_val_two, cons_val_three]
  have hl := (sparse_minimum r le_rfl zero_le_one (-ε)).2 hm
  rw [show X = η⁻¹ • endpoint p 1 from rfl, Matrix.mul_smul, trace_smul, smul_eq_mul,
    ← div_eq_inv_mul, le_div_iff₀ hη] at hl
  exact hl

/-- Moving designs cannot improve the tangent slope. No rate of convergence
to the collision is assumed. -/
theorem local_lower (r : Root) {ι : Type*} {l : Filter ι} {p : ι → ReducedPoint}
    {η : ι → ℝ} {c : ℝ} (hc : 0 ≤ c) (hlt : c < sparsePrice r 0 1 0)
    (hη : Tendsto η l (𝓝[>] 0))
    (hp : Tendsto (fun i => coordinates (p i)) l (𝓝 (coordinates r.point)))
    (hd : Tendsto (fun i => distSq r (p i)) l (𝓝 0)) :
    ∀ᶠ i in l, Trial (p i) (η i) → r.point.cost + c * η i < (p i).cost := by
  have hg : 0 < gamma r := lt_trans (by norm_num) (gamma_bounds r).1
  let ε := (sparsePrice r 0 1 0 - c) / (2 * gamma r)
  have he : 0 < ε := div_pos (sub_pos.mpr hlt) (by positivity)
  have hm : c < sparsePrice r 0 1 (-ε) := by
    rw [sparse_margin r le_rfl zero_le_one]
    have hε := div_mul_cancel₀ (sparsePrice r 0 1 0 - c) (show 2 * gamma r ≠ 0 by positivity)
    change ε * _ = _ at hε
    linarith only [hε, hlt]
  have ht := restore_limit (hη.mono_right nhdsWithin_le_nhds) hp
  have hnear : ∀ᶠ i in l,
      (restoration (storage (p i)) (4 / 3 - η i) - demand r 1 (-ε)).PosDef := by
    apply eventual_pd (ε := ε/8) (by positivity) _
      (fun _ => (restore_symm _ _).sub (demand_symm r 1 (-ε))) (ht.sub_const _)
    convert (PosDef.one.smul (show 0 < ε/2 by positivity) : ((ε/2) • (1 : Mat4)).PosDef) using 1
    unfold demand
    module
  filter_upwards [hnear, hη.eventually (moving_cost_gt r hc hm),
    hη.eventually self_mem_nhdsWithin,
    hd.eventually_lt_const (show (0 : ℝ) < (1/1000)^2 by norm_num)]
    with i hi hmove hpos hball
  intro h
  refine hmove _ h.1 hball.le ?_ ?_ (pairing r h hpos ε hi)
  · rw [endpoint_eq _ h.2.w_pos, one_mul]
    exact pencil_terminal_of_posSemidef h.2.t_lower h.2.t_upper.le h.2.pencil_w_posSemidef
  · rw [endpoint_eq _ h.2.w_pos, mul_comm]
    exact pencil_terminal_of_posSemidef h.2.t_lower h.2.t_upper.le h.2.pencil_v_posSemidef

end
end Mhd.RankOneKypSparseLimit

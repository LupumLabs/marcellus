import Mhd.Bridges.RankOneKypMomentDecision
import Mhd.Frontiers.RankOneKypFiniteRecovery

/-! Global collision optimality and the cost ranges of the terminal and strict pencils. -/

namespace Mhd.RankOneKypOptimality

open RankOneKypMomentCover RankOneKypCollisionBase RankOneKypLowerCertificates
open RankOneKypRecoveryArcs RankOneKypRecoveryBounds RankOneKypSparseChart
open RankOneKypTailBounds RankOneKypOuterProjection RankOneKypTraceGap
open RankOneKypWitness (StrictFeasible)

variable {U : Mat4} {a b W ρ t m C : ℝ} {p : ReducedPoint}

/-- Costs in the full physical terminal problem, with unrestricted rotation signs. -/
def terminalCosts : Set ℝ :=
  {J | ∃ U a b W ρ, TerminalFeasible U a b W ρ ∧ 32 * W ^ 2 * ρ * (7 - 5 * ρ) = J}

/-- Costs with a positive pencil margin and strictly separated frequencies. -/
def strictCosts : Set ℝ :=
  {J | ∃ U a b W ρ t m, StrictFeasible U a b W ρ t m ∧ 32 * W ^ 2 * ρ * (7 - 5 * ρ) = J}

variable (outer : Outer ℝ) (r : Root)
include outer

/-- Full storage and both rotations are unique in the nonnegative rotation chart. -/
theorem terminal_sublevel_iff :
    (TerminalFeasible U a b W ρ ∧ 0 ≤ a ∧ 0 ≤ b ∧
      32 * W ^ 2 * ρ * (7 - 5 * ρ) ≤ r.point.cost) ↔
    U = storage r.point ∧ a = r.A / r.W ∧ b = r.B / r.W ∧ W = r.W ∧ ρ = 1 := by
  constructor
  · rintro ⟨hf, ha, hb, hc⟩
    by_contra hn
    exact outer.no_competitor r ρ ⟨U, a, b, W, hf, ha, hb, hc, hn⟩
  · rintro ⟨rfl, rfl, rfl, rfl, rfl⟩
    exact ⟨r.terminal_feasible, (div_pos r.A_pos r.W_pos).le, (div_pos r.B_pos r.W_pos).le,
      le_rfl⟩

/-- Folding the signs and reconstructing the sparse storage preserves the cost.
Thus the entire sublevel consists of a single orbit of the sign symmetries. -/
theorem folded_sublevel_iff (h : OuterFeasible p) :
    p.cost ≤ r.point.cost ↔ signFold p = r.point := by
  constructor
  · intro hc
    have ho := h.fold_feasible
    have hf := terminal_of_endpoints ho.W_pos ho.rho_one_le ho.rho_lt
      ⟨ho.diag_one, ho.det14_one, ho.det23_one⟩ ⟨ho.diag_rho, ho.det14_rho, ho.det23_rho⟩
    have he := (terminal_sublevel_iff outer r).mp ⟨hf, (div_pos h.fold_A_pos ho.W_pos).le,
      (div_pos h.fold_B_pos ho.W_pos).le, hc⟩
    have ht := ((RankOneKypZeroFace.terminal_sublevel_iff r).mpr he).2.2.2.1
    apply (RankOneKypZeroFace.sublevel_iff r
      ⟨ho.diag_one, ho.det14_one, ho.det23_one⟩ ho.diag_rho _ ho.W_pos.le
      h.fold_A_pos.le h.fold_B_pos.le).mp hc
    exact ht
  · intro he
    exact (congrArg ReducedPoint.cost he).le

theorem cost_le_of_outer (h : OuterFeasible p) : r.point.cost ≤ p.cost := by
  by_contra! hc
  have he := congrArg ReducedPoint.cost ((folded_sublevel_iff outer r h).mp hc.le)
  exact hc.ne he

theorem cost_le_of_terminal (h : TerminalFeasible U a b W ρ) :
    r.point.cost ≤ 32 * W ^ 2 * ρ * (7 - 5 * ρ) :=
  cost_le_of_outer outer r (outer_of_terminal h)

/-- At equality the full storage must coincide with its sparse projection, even
when one or both rotations are negative. -/
theorem terminal_eq_iff (h : TerminalFeasible U a b W ρ) :
    32 * W ^ 2 * ρ * (7 - 5 * ρ) = r.point.cost ↔
      U = storage (ofStorage U a b W ρ) ∧ signFold (ofStorage U a b W ρ) = r.point := by
  constructor
  · intro hc
    have ho := outer_of_terminal h
    have he := (folded_sublevel_iff outer r ho).mp hc.le
    refine ⟨RankOneKypZeroFace.storage_eq_of_trace_zero h ?_, he⟩
    have sign_sq {x s : ℝ} (hs : s * x = |x|) (hp : 0 < s * x) : s ^ 2 = 1 := by
      have hn := abs_pos.mp (hs ▸ hp : 0 < |x|)
      apply mul_right_cancel₀ (pow_ne_zero 2 hn)
      rw [← mul_pow, hs, sq_abs, one_mul]
    have hA := signFold_A (ofStorage U a b W ρ)
    have hB := signFold_B (ofStorage U a b W ρ)
    dsimp only [signFold] at hA hB
    have ht : RankOneKypZeroFace.traceSlack (signFold (ofStorage U a b W ρ)) = 0 := by
      rw [he]
      change 4 / 5 - 15 / 4 * (r.z ^ 2 + r.w ^ 2 + 2 * r.y ^ 2) = 0
      rw [r.trace_sq]
      norm_num
    simpa only [RankOneKypZeroFace.traceSlack, signFold, mul_pow, sign_sq hA ho.fold_A_pos,
      sign_sq hB ho.fold_B_pos, one_mul] using ht
  · rintro ⟨_, he⟩
    exact congrArg ReducedPoint.cost he

/-- The orbit condition alone suffices for feasibility. Both rotation signs
are free, while the entries deleted by the projection are fixed. -/
theorem terminal_orbit_iff :
    (TerminalFeasible U a b W ρ ∧ 32 * W ^ 2 * ρ * (7 - 5 * ρ) ≤ r.point.cost) ↔
      U = storage (ofStorage U a b W ρ) ∧ signFold (ofStorage U a b W ρ) = r.point := by
  constructor
  · rintro ⟨hf, hc⟩
    exact (terminal_eq_iff outer r hf).mp (le_antisymm hc (cost_le_of_terminal outer r hf))
  · rintro ⟨hU, he⟩
    let p := ofStorage U a b W ρ
    have hw : 0 < p.W := (congrArg ReducedPoint.W he).symm ▸ r.W_pos
    have hr : p.ρ = 1 := congrArg ReducedPoint.ρ he
    have hf : Endpoint (signFold p) 1 := by
      rw [show signFold p = r.point from he]
      obtain ⟨h₁, h₂, h₃, h₄, h₁₄, h₂₃⟩ := r.zero_entries
      constructor <;> simp [ReducedPoint.DiagonalFeasible, ReducedPoint.det14, ReducedPoint.det23,
        h₁, h₂, h₃, h₄, h₁₄, h₂₃]
    have hp : Endpoint p 1 := ⟨(signFold_diagonal p 1).mp hf.diagonal,
      by simpa only [signFold_det14] using hf.block14,
      by simpa only [signFold_det23] using hf.block23⟩
    have ht := terminal_of_endpoints hw hr.ge (by rw [hr]; norm_num) hp (hr.symm ▸ hp)
    have hW : W ≠ 0 := hw.ne'
    refine ⟨?_, (congrArg ReducedPoint.cost he).le⟩
    rw [← show U = storage p from hU] at ht
    simpa [p, ofStorage, hW] using ht

theorem cost_lt_of_outer (h : OuterFeasible p) (hr : 1 < p.ρ) : r.point.cost < p.cost := by
  by_contra! hc
  have he := (folded_sublevel_iff outer r h).mp hc
  exact hr.ne' (congrArg ReducedPoint.ρ he)

theorem cost_lt_of_strict (h : StrictFeasible U a b W ρ t m) :
    r.point.cost < 32 * W ^ 2 * ρ * (7 - 5 * ρ) :=
  cost_lt_of_outer outer r (outer_of_strict h) h.rho_lower

omit outer in
private theorem outer_of_pencils (hU : U.IsSymm) (hW : 0 < W) (hl : 1 ≤ ρ)
    (ht : 1 < t) (hu : t ≤ 4 / 3)
    (h₁ : (pencil U a b W t).PosSemidef) (hρ : (pencil U a b (ρ * W) t).PosSemidef) :
    OuterFeasible (ofStorage U a b W ρ) := by
  have hr : ρ < 7 / 5 := by
    have hc := cost_gt_147_of_pencils hU ht hu hl h₁ hρ
    by_contra! h
    have hpos : 0 < ρ := zero_lt_one.trans_le hl
    have hn := mul_nonpos_of_nonneg_of_nonpos
      (show 0 ≤ 32 * W ^ 2 * ρ by positivity)
      (show 7 - 5 * ρ ≤ 0 by linarith)
    linarith
  obtain ⟨d, f, g⟩ := projected_blocks (ρ := ρ) (r := 1) hU hW
    (by simpa using pencil_terminal_of_posSemidef ht hu h₁)
  obtain ⟨d', f', g'⟩ := projected_blocks (ρ := ρ) hU hW
    (pencil_terminal_of_posSemidef ht hu hρ)
  have hf : TerminalFeasible (storage (ofStorage U a b W ρ)) a b W ρ := by
    simpa [ofStorage, hW.ne'] using terminal_of_endpoints (p := ofStorage U a b W ρ)
      hW hl hr ⟨d, f, g⟩ ⟨d', f', g'⟩
  exact outer_of_terminal (U := storage (ofStorage U a b W ρ)) hf

/-- The bound still holds if both storage inequalities are dropped. -/
theorem cost_le_of_pencils (hU : U.IsSymm) (hW : 0 < W) (hl : 1 ≤ ρ)
    (ht : 1 < t) (hu : t ≤ 4 / 3)
    (h₁ : (pencil U a b W t).PosSemidef) (hρ : (pencil U a b (ρ * W) t).PosSemidef) :
    r.point.cost ≤ 32 * W ^ 2 * ρ * (7 - 5 * ρ) :=
  cost_le_of_outer outer r (outer_of_pencils hU hW hl ht hu h₁ hρ)

/-- Semidefinite pencils at distinct frequencies already imply strict separation in cost. -/
theorem cost_lt_of_pencils (hU : U.IsSymm) (hW : 0 < W) (hl : 1 < ρ)
    (ht : 1 < t) (hu : t ≤ 4 / 3)
    (h₁ : (pencil U a b W t).PosSemidef) (hρ : (pencil U a b (ρ * W) t).PosSemidef) :
    r.point.cost < 32 * W ^ 2 * ρ * (7 - 5 * ρ) :=
  cost_lt_of_outer outer r (outer_of_pencils hU hW hl.le ht hu h₁ hρ) hl

theorem terminal_isLeast : IsLeast terminalCosts r.point.cost := by
  refine ⟨⟨_, _, _, _, _, r.terminal_feasible, rfl⟩, ?_⟩
  rintro _ ⟨_, _, _, _, _, h, rfl⟩
  exact cost_le_of_terminal outer r h

theorem strict_not_mem : r.point.cost ∉ strictCosts := by
  rintro ⟨_, _, _, _, _, _, _, h, he⟩
  exact (cost_lt_of_strict outer r h).ne' he

/-- Raising the lifted frequency attains every cost above the minimum. -/
theorem terminalCosts_eq : terminalCosts = Set.Ici r.point.cost := by
  ext C
  constructor
  · exact fun h => (terminal_isLeast outer r).2 h
  · intro h
    obtain ⟨U, W, hf, he⟩ := RankOneKypCostSaturation.terminal_sublevel_iff.mp
      ⟨_, _, r.terminal_feasible, h⟩
    exact ⟨U, _, _, W, _, hf, he⟩

omit outer in
/-- The strict recovery arc approaches the optimum at the two collision rotations. -/
theorem strict_below (h : r.point.cost < C) :
    ∃ U W ρ t m, StrictFeasible U (r.A / r.W) (r.B / r.W) W ρ t m ∧
      32 * W ^ 2 * ρ * (7 - 5 * ρ) < C := by
  have hc := RankOneKypFiniteRecovery.TerminalFeasible.cost_mem_closure r.terminal_feasible
  obtain ⟨_, hlt, ⟨⟨U, W, ρ, t⟩, ⟨m, hf⟩, rfl⟩⟩ :=
    mem_closure_iff.mp hc (Set.Iio C) isOpen_Iio h
  exact ⟨U, W, ρ, t, m, hf, hlt⟩

theorem strict_isGLB : IsGLB strictCosts r.point.cost := by
  constructor
  · rintro _ ⟨_, _, _, _, _, _, _, h, rfl⟩
    exact (cost_lt_of_strict outer r h).le
  · intro C hC
    by_contra! h
    obtain ⟨U, W, ρ, t, m, hf, hj⟩ := strict_below r h
    exact hj.not_ge (hC ⟨U, _, _, W, ρ, t, m, hf, rfl⟩)

theorem strict_sInf : sInf strictCosts = r.point.cost := by
  obtain ⟨U, W, ρ, t, m, hf, _⟩ := strict_below r (lt_add_one r.point.cost)
  exact (strict_isGLB outer r).csInf_eq ⟨_, U, _, _, W, ρ, t, m, hf, rfl⟩

include r in
theorem strict_no_minimum : ¬ ∃ C, IsLeast strictCosts C := by
  rintro ⟨C, h⟩
  have he := h.isGLB.unique (strict_isGLB outer r)
  exact strict_not_mem outer r (he ▸ h.1)

section Rescaling
omit outer
open Matrix RankOneKypPerspective

/-- Dropping the restoration terms preserves a prescribed pencil margin. -/
theorem terminal_margin (ht : 1 < t) (hu : t < 4 / 3)
    (hp : (pencil U a b W t - m • 1).PosDef) :
    (pencil U a b W (4 / 3) - m • 1).PosDef := by
  let P : Mat4 := diagonal ![1, 1, 0, 0]
  have hP : P.PosSemidef := by
    apply PosSemidef.diagonal
    intro i
    fin_cases i <;> norm_num [cons_val_two, cons_val_three]
  let B : Mat4 := 1 - (3 / 2 : ℝ) • U
  have h₁ := (hP.mul_mul_conjTranspose_same U).smul
    (show 0 ≤ (4 / 3 - t) / t by positivity)
  have h₂ := (lowerProjector_posSemidef.mul_mul_conjTranspose_same B).smul
    (show 0 ≤ (4 / 3 - t) / (t - 1) by positivity)
  rw [conjTranspose_eq_transpose_of_trivial] at h₁ h₂
  convert (hp.add_posSemidef h₁).add_posSemidef h₂ using 1
  rw [pencil_terminal_eq]
  change J0 + drift U a b W - terminalPenalty U - m • 1 =
    drift U a b W + J0 - (terminalPenalty U + ((4 / 3 - t) / t) • (U * P * Uᵀ) +
      ((4 / 3 - t) / (t - 1)) • (B * lowerProjector * Bᵀ)) - m • 1 +
      ((4 / 3 - t) / t) • (U * P * Uᵀ) + ((4 / 3 - t) / (t - 1)) • (B * lowerProjector * Bᵀ)
  abel

private noncomputable def contract (U : Mat4) (s : ℝ) : Mat4 :=
  s • U + (1 - s) • ((6 / 5 : ℝ) • 1)

/-- Contracting about the central storage by the reciprocal frequency change
leaves the drift fixed and decreases the terminal penalty quadratically. -/
private theorem contract_margin {s V : ℝ} (hs : 0 < s) (hs' : s < 1) (he : s * V = W)
    (h : (pencil U a b W (4 / 3) - m • 1).PosSemidef) :
    (pencil (contract U s) a b V (4 / 3) - m • 1).PosSemidef := by
  have hd : drift (contract U s) a b V = drift U a b W := by
    rw [← he]
    simp only [drift, contract, Matrix.add_mul, Matrix.mul_add, Matrix.smul_mul, Matrix.mul_smul,
      Matrix.one_mul, Matrix.mul_one]
    module
  have hq : contract U s - (6 / 5 : ℝ) • 1 = s • (U - (6 / 5 : ℝ) • 1) := by
    unfold contract
    module
  have hp : terminalPenalty (contract U s) = s ^ 2 • terminalPenalty U := by
    rw [terminalPenalty, hq]
    simp only [terminalPenalty, transpose_smul, Matrix.smul_mul, Matrix.mul_smul]
    module
  convert h.add ((terminalPenalty_posSemidef U).smul
    (show 0 ≤ 1 - s ^ 2 by nlinarith)) using 1
  rw [pencil_terminal_eq, pencil_terminal_eq, hd, hp]
  module

/-- A strictly feasible witness can be moved to any larger first frequency,
keeping the rotations and the frequency ratio. The parameter and margin may change. -/
theorem strict_raise_frequency {V : ℝ} (h : StrictFeasible U a b W ρ t m) (hV : W < V) :
    ∃ U' t' m', StrictFeasible U' a b V ρ t' m' := by
  let s := W / V
  have hv := h.w_pos.trans hV
  have hs : 0 < s := div_pos h.w_pos hv
  have hs' : s < 1 := (div_lt_one hv).mpr hV
  have he : s * V = W := div_mul_cancel₀ _ hv.ne'
  have he' : s * (V * ρ) = W * ρ := by rw [← mul_assoc, he]
  let L := (7 / 10) * (1 - s)
  let H := (4 / 5) * (1 - s)
  have hL : 0 < L := mul_pos (by norm_num) (sub_pos.mpr hs')
  have hH : 0 < H := mul_pos (by norm_num) (sub_pos.mpr hs')
  have hl : (contract U s - (1 / 2 : ℝ) • 1 - L • 1).PosSemidef := by
    convert h.storage_lower.posSemidef.smul hs.le using 1
    unfold contract L
    module
  have hu : ((2 : ℝ) • 1 - contract U s - H • 1).PosSemidef := by
    convert h.storage_upper.posSemidef.smul hs.le using 1
    unfold contract H
    module
  have hl' := hl.add (PosSemidef.one.smul hL.le)
  have hu' := hu.add (PosSemidef.one.smul hH.le)
  rw [sub_add_cancel] at hl' hu'
  let η := min (1 / 12) (m / 40)
  have hη : 0 < η := lt_min (by norm_num) (div_pos h.margin_pos (by norm_num))
  have hη' : η ≤ 1 / 12 := min_le_left _ _
  have hm : 0 < m - 96 * η / 5 := by linarith only [hη, show η ≤ m / 40 from min_le_right _ _]
  have harc : ArcMargins (contract U s) a b V ρ (4 / 3 - η) L H (m - 96 * η / 5) :=
    ⟨hv, h.rho_lower, h.rho_upper, by linarith only [hη'], sub_lt_self _ hη, hL, hH, hm,
      hl, hu, pencil_restore_margin hl' hu' hη.le hη'
        (contract_margin hs hs' he (terminal_margin h.t_lower h.t_upper h.pencil_w).posSemidef),
      pencil_restore_margin hl' hu' hη.le hη'
        (contract_margin hs hs' he' (terminal_margin h.t_lower h.t_upper h.pencil_v).posSemidef)⟩
  exact ⟨_, _, _, harc.strictFeasible⟩

open RankOneKypCostSaturation in
/-- Every price above the collision is strictly feasible at the collision rotations. -/
theorem strict_at_cost (h : r.point.cost < C) :
    ∃ U W ρ t m, StrictFeasible U (r.A / r.W) (r.B / r.W) W ρ t m ∧
      32 * W ^ 2 * ρ * (7 - 5 * ρ) = C := by
  obtain ⟨U, W, ρ, t, m, hf, hc⟩ := strict_below r h
  have hk := coefficient_pos hf.rho_lower.le hf.rho_upper
  rw [cost_eq, mul_comm] at hc
  have hq := (lt_div_iff₀ hk).mpr hc
  obtain ⟨U', t', m', hf'⟩ := strict_raise_frequency hf (Real.lt_sqrt hf.w_pos.le |>.mpr hq)
  refine ⟨U', _, ρ, t', m', hf', ?_⟩
  rw [cost_eq, Real.sq_sqrt ((sq_nonneg W).trans hq.le), mul_div_cancel₀ _ hk.ne']

end Rescaling

theorem strictCosts_eq : strictCosts = Set.Ioi r.point.cost := by
  ext C
  constructor
  · rintro ⟨_, _, _, _, _, _, _, h, rfl⟩
    exact cost_lt_of_strict outer r h
  · intro h
    obtain ⟨U, W, ρ, t, m, hf, he⟩ := strict_at_cost r h
    exact ⟨U, _, _, W, ρ, t, m, hf, he⟩

end Mhd.RankOneKypOptimality

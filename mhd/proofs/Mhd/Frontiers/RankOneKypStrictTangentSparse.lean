import Mhd.Frontiers.RankOneKypStrictTangentPrice

/-! Attainment and separation on the original four-entry storage chart.
The argument minimizes over a compact sublevel of the matrix slack, without
assuming boundedness of the design direction or attainment of a strict value. -/

namespace Mhd.RankOneKypStrictTangent

open Matrix RankOneKypCollisionBase RankOneKypLowerCertificates RankOneKypRecoveryBounds
open RankOneKypJointDual RankOneKypJointVariation RankOneKypPerspective
open scoped MatrixOrder

noncomputable section

def sparseCosts (r : Root) (δ η m : ℝ) : Set ℝ :=
  {j | ∃ d : Direction, Feasible r δ η m d ∧ Sparse d ∧ cost r d = j}

def sparsePrice (r : Root) (δ η m : ℝ) : ℝ := sInf (sparseCosts r δ η m)

theorem cost_eq_image {r : Root} {δ η m : ℝ} {d : Direction} (h : Feasible r δ η m d) :
    cost r d = trace (multiplier r * variation r d) - 96 * r.W ^ 2 * δ := by
  rw [stationarity r d h.symm, cost, normalizedCostVariation, h.ratio]
  ring

theorem feasible_symm {r : Root} {δ η m : ℝ} {d : Direction} (h : Feasible r δ η m d) :
    (variation r d).IsSymm := by
  simpa using (isHermitian_iff_isSymm.mp h.lower.isHermitian).add (demand_symm r η m)

theorem sparse_cost_iff (r : Root) (δ η m j : ℝ) :
    j ∈ sparseCosts r δ η m ↔
      ∃ X : Mat4, X.IsSymm ∧ cross X = 0 ∧ (X - demand r η m).PosSemidef ∧
        (X + δ • driftAt r - demand r η m).PosSemidef ∧
        trace (multiplier r * X) - 96 * r.W ^ 2 * δ = j := by
  constructor
  · rintro ⟨d, h, hs, rfl⟩
    refine ⟨variation r d, feasible_symm h, cross_sparse r d h.symm hs, h.lower, ?_,
      (cost_eq_image h).symm⟩
    rw [add_sub_right_comm]
    exact h.shifted
  · rintro ⟨X, hx, h0, hl, hu, rfl⟩
    obtain ⟨d, hs, hρ, hd, hsp⟩ := (sparse_image r δ hx).mpr h0
    have hf : Feasible r δ η m d := by
      refine ⟨hs, hρ, hd.symm ▸ hl, ?_⟩
      rw [upperVariation, hρ]
      change (variation r d + δ • driftAt r - demand r η m).PosSemidef
      rw [hd]
      exact hu
    exact ⟨d, hf, hsp, by rw [cost_eq_image hf, hd]⟩

theorem sparse_eq_iff (r : Root) {δ : ℝ} (hδ : 0 ≤ δ) (η m : ℝ) :
    price r δ η m ∈ sparseCosts r δ η m ↔ η = 0 := by
  constructor
  · rintro ⟨d, hf, hsp, hc⟩
    have h := cross_sparse r d hf.symm hsp
    rw [(price_eq_iff hδ hf).mp hc] at h
    have hz : (spectrum r).correction 0 1 = 0 := congrFun (correction_block r) 0
    have hp : penalty r 0 1 = 9 / 5 * r.x := by
      rw [penalty_eq]
      norm_num [storage, Root.point, lowerProjector, mul_apply, vecMul, dotProduct,
        Fin.sum_univ_four, cons_val_two, cons_val_three, diagonal_apply, one_apply]
      norm_num [Fin.ext_iff]
      ring
    have he : target r δ η m 0 1 = 0 := congrFun h 0
    simp [target, demand, hz, hp] at he
    rcases he with hη | hx
    · exact hη
    · exact (r.x_pos.ne' hx).elim
  · rintro rfl
    obtain ⟨d, hf, hc, ⟨h03, h12, _⟩, _, hd⟩ := attain r hδ 0 m
    exact ⟨d, hf, ⟨fun i => by rw [hd, zero_mul], h03, h12⟩, hc⟩

private def allowed (r : Root) (δ η m : ℝ) : Set Mat4 :=
  {X | X.PosSemidef ∧ (X + δ • driftAt r).PosSemidef ∧ cross (X + demand r η m) = 0}

private theorem by_slack (r : Root) (δ η m j : ℝ) :
    j ∈ sparseCosts r δ η m ↔
      ∃ X ∈ allowed r δ η m, trace (multiplier r * X) +
        (trace (multiplier r * demand r η m) - 96 * r.W ^ 2 * δ) = j := by
  rw [sparse_cost_iff]
  constructor
  · rintro ⟨X, _, hc, hl, hu, rfl⟩
    rw [add_sub_right_comm] at hu
    exact ⟨X - demand r η m, ⟨hl, hu, by simpa using hc⟩,
      by rw [Matrix.mul_sub, trace_sub]; ring⟩
  · rintro ⟨X, ⟨hl, hu, hc⟩, rfl⟩
    refine ⟨X + demand r η m, (isHermitian_iff_isSymm.mp hl.isHermitian).add
      (demand_symm r η m), hc, by simpa using hl, ?_, ?_⟩
    · rw [add_sub_right_comm, add_sub_cancel_right]
      exact hu
    · rw [Matrix.mul_add, trace_add]
      ring

private theorem allowed_nonempty (r : Root) {δ η : ℝ} (hδ : 0 ≤ δ) (hη : 0 ≤ η) (m : ℝ) :
    (allowed r δ η m).Nonempty := by
  let s := spectrum r
  let P := trace (penalty r) • 1 - penalty r
  have hp : P.PosSemidef := posSemidef_trace_smul_one_sub (penalty_psd r)
  refine ⟨η • P + δ • s.correction, (hp.smul hη).add (s.correction_psd.smul hδ), ?_, ?_⟩
  · rw [add_assoc, ← smul_add]
    exact (hp.smul hη).add (s.shifted_psd.smul hδ)
  · have he : η • P + δ • s.correction + demand r η m =
        (η * trace (penalty r) + m) • 1 + δ • s.correction := by
      unfold P demand
      module
    rw [he]
    funext i
    have hi : cross s.correction i = 0 := congrFun (correction_block r) i
    fin_cases i <;> simp [cross, cons_val_two, cons_val_three] at hi ⊢ <;> simp [hi]

theorem closed_psd : IsClosed {X : Mat4 | X.PosSemidef} := by
  have he : {X : Mat4 | X.PosSemidef} =
      {X : Mat4 | Xᵀ = X} ∩ {X : Mat4 | ∀ v, 0 ≤ star v ⬝ᵥ X *ᵥ v} := by
    ext X
    exact ⟨fun h => ⟨(isHermitian_iff_isSymm.mp h.isHermitian).eq, h.dotProduct_mulVec_nonneg⟩,
      fun h => PosSemidef.of_dotProduct_mulVec_nonneg (isHermitian_iff_isSymm.mpr h.1) h.2⟩
  rw [he, Set.setOf_forall]
  apply IsClosed.inter (isClosed_eq (by fun_prop) continuous_id)
  apply isClosed_iInter
  intro v
  apply isClosed_le continuous_const
  unfold dotProduct mulVec
  fun_prop

private theorem allowed_closed (r : Root) (δ η m : ℝ) : IsClosed (allowed r δ η m) := by
  apply closed_psd.inter
  apply IsClosed.inter (closed_psd.preimage (continuous_id.add continuous_const))
  apply isClosed_eq _ continuous_const
  apply continuous_pi
  intro i
  fin_cases i <;> simp [cross, cons_val_two, cons_val_three] <;> fun_prop

private theorem entry_bound {X : Mat4} (h : X.PosSemidef) (i j : Fin 4) :
    |X i j| ≤ trace X := by
  have hd (k : Fin 4) : X k k ≤ trace X :=
    Finset.single_le_sum (f := fun l => X l l) (fun _ _ => h.diag_nonneg) (Finset.mem_univ k)
  have hm := (h.submatrix (![i, j] : Fin 2 → Fin 4)).det_nonneg
  norm_num [det_fin_two, submatrix, (isHermitian_iff_isSymm.mp h.isHermitian).apply i j] at hm
  rw [← abs_of_nonneg h.trace_nonneg, ← sq_le_sq]
  nlinarith only [hm, mul_le_mul (hd i) (hd j) h.diag_nonneg h.trace_nonneg]

private theorem compact_sublevel (r : Root) (δ η m c : ℝ) :
    IsCompact (allowed r δ η m ∩ {X | trace (multiplier r * X) ≤ c}) := by
  have box : IsCompact {X : Mat4 | ∀ i j, X i j ∈ Set.Icc (-c / 8) (c / 8)} :=
    isCompact_pi_infinite fun _ => isCompact_pi_infinite fun _ => isCompact_Icc
  have hc : Continuous (fun X : Mat4 => trace (multiplier r * X)) :=
    (continuous_const.matrix_mul continuous_id).matrix_trace
  apply box.of_isClosed_subset ((allowed_closed r δ η m).inter (isClosed_le hc continuous_const))
  rintro X ⟨⟨hl, _, _⟩, hh⟩ i j
  have ht := trace_pairing_ge (multiplier_margin r) hl
  change trace (multiplier r * X) ≤ c at hh
  have hb := abs_le.mp (entry_bound hl i j)
  constructor <;> linarith only [ht, hh, hb.1, hb.2]

theorem sparse_minimum (r : Root) {δ η : ℝ} (hδ : 0 ≤ δ) (hη : 0 ≤ η) (m : ℝ) :
    IsLeast (sparseCosts r δ η m) (sparsePrice r δ η m) := by
  obtain ⟨A, ha⟩ := allowed_nonempty r hδ hη m
  let f := fun X : Mat4 => trace (multiplier r * X)
  have hc : Continuous f := (continuous_const.matrix_mul continuous_id).matrix_trace
  obtain ⟨B, ⟨hb, hba⟩, hmin⟩ := (compact_sublevel r δ η m (f A)).exists_isMinOn
    ⟨A, ha, (le_rfl : f A ≤ f A)⟩ hc.continuousOn
  let b := f B + (trace (multiplier r * demand r η m) - 96 * r.W ^ 2 * δ)
  have hleast : IsLeast (sparseCosts r δ η m) b := by
    refine ⟨(by_slack r δ η m b).mpr ⟨B, hb, rfl⟩, ?_⟩
    intro j hj
    obtain ⟨X, hx, rfl⟩ := (by_slack r δ η m j).mp hj
    apply add_le_add_left
    rcases le_total (f X) (f A) with h | h
    · exact hmin ⟨hx, h⟩
    · exact le_trans hba h
  rwa [sparsePrice, hleast.csInf_eq]

/-- The infimum gap is strictly positive on every ray with positive pencil loss,
even for arbitrarily large finite ratios of speed to pencil loss. -/
theorem sparse_strict (r : Root) {δ η : ℝ} (hδ : 0 ≤ δ) (hη : 0 < η) (m : ℝ) :
    price r δ η m < sparsePrice r δ η m := by
  have h := (sparse_minimum r hδ hη.le m).1
  have hne : price r δ η m ≠ sparsePrice r δ η m := by
    intro he
    rw [← he] at h
    exact hη.ne' ((sparse_eq_iff r hδ η m).mp h)
  obtain ⟨d, hf, _, hc⟩ := h
  exact lt_of_le_of_ne ((price_lower hδ hf).trans_eq hc) hne

end
end Mhd.RankOneKypStrictTangent

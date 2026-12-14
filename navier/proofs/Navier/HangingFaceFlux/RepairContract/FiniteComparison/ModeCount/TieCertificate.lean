import Navier.HangingFaceFlux.RepairContract.FiniteComparison.ModeCount.CongruenceCertificate

/-! Exact ties: null vectors with a signed dominant complement, and null vectors inside a bracket.

Null complement (`inertia_of_nullComplement`). For a symmetric real `S` of size `n`, a matrix
`N` of `z` columns with `S N = 0` and a left inverse up to a nonzero scalar (`T N = h • 1`,
`h ≠ 0`), and a matrix `U` of `m` columns with `m + z = n` and `Uᵀ S U` signed dominant, the
form of `S` has `sigPos` and `sigNeg` the numbers of positive and negative diagonal entries of
`Uᵀ S U`, and a radical of dimension `z`. The images under `U` of the positive and negative
coordinate subspaces carry definite forms of those dimensions, the columns of `N` span a
`z`-dimensional part of the radical, and Sylvester's law (`sigPos_add_sigNeg_add_radical`) leaves
no room for more.

Bracket saturation (`modeCount_add_null_le`). On a finite-dimensional space with `QR` positive
definite and `c < t`, if `z` linearly independent vectors `v k` satisfy
`polar (QB - c QR) (v k) y = 0` for every `y`, then `modeCount QB QR c + z ≤ modeCount QB QR t`:
a negative definite subspace for the threshold `c` and the span of the null vectors meet only in
zero, and their sum is negative definite for `QB - t QR`. -/

open scoped Matrix

namespace Navier.HangingFaceFlux.RepairContract.FiniteComparison.ModeCount

noncomputable section

open Finset Matrix QuadraticMap Module

variable {V : Type*} [AddCommGroup V] [Module ℝ V]

/-! ### Null complements -/

section NullComplement

variable {n m z : ℕ}

/-- The form of `Uᵀ S U` at `y` is the form of `S` at `U y`. -/
theorem pullback_form (S : Matrix (Fin n) (Fin n) ℝ) (U : Matrix (Fin n) (Fin m) ℝ)
    (y : Fin m → ℝ) : (Uᵀ * S * U).toQuadraticForm' y = S.toQuadraticForm' (U *ᵥ y) := by
  have key : ∀ w, y ⬝ᵥ Uᵀ *ᵥ w = (U *ᵥ y) ⬝ᵥ w := fun w => by
    rw [dotProduct_mulVec, vecMul_transpose]
  rw [matrixForm_apply, matrixForm_apply, ← mulVec_mulVec, ← mulVec_mulVec, key]

/-- A positive definite pullback on a subspace `P` gives `finrank P ≤ sigPos` of the form of
`S`. -/
theorem le_sigPos_of_pullback (S : Matrix (Fin n) (Fin n) ℝ) (U : Matrix (Fin n) (Fin m) ℝ)
    {P : Submodule ℝ (Fin m → ℝ)} (hP : ((Uᵀ * S * U).toQuadraticForm'.restrict P).PosDef) :
    finrank ℝ P ≤ sigPos S.toQuadraticForm' := by
  let f : P →ₗ[ℝ] (Fin n → ℝ) := U.mulVecLin.domRestrict P
  have hinj : Function.Injective f := by
    rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]
    intro y hy
    by_contra h0
    have h := hP y h0
    rw [QuadraticMap.restrict_apply, pullback_form] at h
    have hy' : U *ᵥ (y : Fin m → ℝ) = 0 := LinearMap.mem_ker.mp hy
    rw [hy', QuadraticMap.map_zero] at h
    exact lt_irrefl 0 h
  rw [← LinearMap.finrank_range_of_inj hinj]
  refine le_sigPos_of_posDef _ fun x hx => ?_
  obtain ⟨y, hy⟩ := LinearMap.mem_range.mp x.2
  have hy0 : y ≠ 0 := fun h => hx (Subtype.ext (by rw [← hy, h, map_zero]; rfl))
  have h := hP y hy0
  rw [QuadraticMap.restrict_apply, pullback_form] at h
  rw [QuadraticMap.restrict_apply, ← hy]
  exact h

/-- A vector annihilated by a symmetric `S` lies in the radical of its form. -/
theorem mem_radical_of_mulVec {S : Matrix (Fin n) (Fin n) ℝ} (hS : S.IsSymm) {v : Fin n → ℝ}
    (hv : S *ᵥ v = 0) : v ∈ S.toQuadraticForm'.radical := by
  have hleft : ∀ w, v ⬝ᵥ S *ᵥ w = 0 := fun w => by
    rw [dotProduct_mulVec, ← mulVec_transpose, hS.eq, hv, zero_dotProduct]
  rw [QuadraticMap.mem_radical_iff']
  refine ⟨by rw [matrixForm_apply, hv, dotProduct_zero], fun w => ?_⟩
  rw [matrixForm_apply, matrixForm_apply, mulVec_add, hv, zero_add, add_dotProduct, hleft,
    zero_add]

private theorem card_pos_add_card_neg {W : Matrix (Fin m) (Fin m) ℝ} (hW : SignedDominant W) :
    (univ.filter fun i => 0 < W i i).card + (univ.filter fun i => W i i < 0).card = m := by
  have hne : ∀ i, W i i ≠ 0 := fun i h0 => by
    have h := hW i
    rw [h0, abs_zero] at h
    exact absurd h (not_lt.mpr (Finset.sum_nonneg fun j _ => abs_nonneg _))
  have htotal := Finset.card_filter_add_card_filter_not (s := (univ : Finset (Fin m)))
    (fun i => 0 < W i i)
  rw [Finset.card_univ, Fintype.card_fin] at htotal
  have hfilter : (univ.filter fun i => W i i < 0) = univ.filter fun i => ¬ 0 < W i i :=
    Finset.filter_congr fun i _ => ⟨fun h => not_lt.mpr h.le,
      fun h => lt_of_le_of_ne (not_lt.mp h) (hne i)⟩
  rw [hfilter]
  exact htotal

/-- Inertia with exact null vectors. For symmetric `S`, `S N = 0` for `N` with `z` columns and
`T N = h • 1` with `h ≠ 0`, and `U` with `m` columns, `m + z = n` and `Uᵀ S U` signed dominant:
`sigPos` and `sigNeg` of the form of `S` are the numbers of positive and negative diagonal entries
of `Uᵀ S U`, and its radical has dimension `z`. -/
theorem inertia_of_nullComplement {S : Matrix (Fin n) (Fin n) ℝ} (hS : S.IsSymm)
    (N : Matrix (Fin n) (Fin z) ℝ) (U : Matrix (Fin n) (Fin m) ℝ) (hmz : m + z = n)
    (hN : S * N = 0) (T : Matrix (Fin z) (Fin n) ℝ) {h : ℝ} (hh : h ≠ 0) (hT : T * N = h • 1)
    (hU : SignedDominant (Uᵀ * S * U)) :
    sigPos S.toQuadraticForm' = (univ.filter fun i => 0 < (Uᵀ * S * U) i i).card ∧
      sigNeg S.toQuadraticForm' = (univ.filter fun i => (Uᵀ * S * U) i i < 0).card ∧
      finrank ℝ S.toQuadraticForm'.radical = z := by
  classical
  set W := Uᵀ * S * U with hWdef
  have hWsymm : W.IsSymm := by
    unfold Matrix.IsSymm
    rw [hWdef, transpose_mul, transpose_mul, transpose_transpose, hS.eq, Matrix.mul_assoc]
  have hpos := posDef_restrict_spanSubset hWsymm {i | 0 < W i i} fun i hi => by
    have h := hU i
    rwa [abs_of_pos (show 0 < W i i from hi)] at h
  have hnegW : (-W) = Uᵀ * (-S) * U := by
    rw [hWdef, Matrix.mul_neg, Matrix.neg_mul]
  have hneg := posDef_restrict_spanSubset hWsymm.neg {i | W i i < 0} fun i hi => by
    have h := hU i
    rw [abs_of_neg (show W i i < 0 from hi)] at h
    simpa [abs_neg] using h
  rw [hnegW] at hneg
  have h1 := le_sigPos_of_pullback S U hpos
  have h2 := le_sigPos_of_pullback (-S) U hneg
  rw [← neg_toQuadraticForm', sigPos_neg] at h2
  rw [Pi.dim_spanSubset, Set.ncard_eq_toFinset_card', Set.toFinset_setOf] at h1 h2
  have hinj : Function.Injective N.mulVecLin := by
    rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]
    intro y hy
    have hy' : N *ᵥ y = 0 := LinearMap.mem_ker.mp hy
    have : h • y = 0 := by
      rw [← one_mulVec y, ← Matrix.smul_mulVec, ← hT, ← mulVec_mulVec, hy', mulVec_zero]
    exact (smul_eq_zero.mp this).resolve_left hh
  have hrange : LinearMap.range N.mulVecLin ≤ S.toQuadraticForm'.radical := by
    rintro _ ⟨y, rfl⟩
    refine mem_radical_of_mulVec hS ?_
    change S *ᵥ (N *ᵥ y) = 0
    rw [mulVec_mulVec, hN, zero_mulVec]
  have h4 := Submodule.finrank_mono hrange
  rw [LinearMap.finrank_range_of_inj hinj, Module.finrank_fin_fun] at h4
  have h3 := QuadraticForm.sigPos_add_sigNeg_add_radical (Q := S.toQuadraticForm')
  rw [Module.finrank_fintype_fun_eq_card, Fintype.card_fin] at h3
  have h5 := card_pos_add_card_neg hU
  refine ⟨?_, ?_, ?_⟩ <;> omega

end NullComplement

/-! ### Bracket saturation -/

/-- Null vectors inside a bracket. On a finite-dimensional space with `QR` positive definite and
`c < t`, `z` linearly independent vectors `v k` with `polar (QB - c QR) (v k) y = 0` for every `y`
give `modeCount QB QR c + z ≤ modeCount QB QR t`. -/
theorem modeCount_add_null_le [FiniteDimensional ℝ V] {QB QR : QuadraticForm ℝ V} {c t : ℝ}
    (hR : QR.PosDef) (hct : c < t) {z : ℕ} (v : Fin z → V) (hv : LinearIndependent ℝ v)
    (hnull : ∀ k y, QuadraticMap.polar (QB - c • QR) (v k) y = 0) :
    modeCount QB QR c + z ≤ modeCount QB QR t := by
  set Q₀ := QB - c • QR with hQ₀
  set K := Submodule.span ℝ (Set.range v) with hKdef
  have hK : K ≤ LinearMap.ker (QuadraticMap.polarBilin Q₀) := by
    refine Submodule.span_le.mpr (Set.range_subset_iff.mpr fun k => ?_)
    change QuadraticMap.polarBilin Q₀ (v k) = 0
    ext y
    exact hnull k y
  have hpolar : ∀ w ∈ K, ∀ y, QuadraticMap.polar Q₀ w y = 0 := fun w hw y => by
    have := hK hw
    rw [LinearMap.mem_ker] at this
    exact LinearMap.congr_fun this y
  have hzero : ∀ w ∈ K, Q₀ w = 0 := fun w hw => by
    have h := QuadraticMap.polar_self Q₀ w
    rw [hpolar w hw w, two_nsmul] at h
    linarith
  obtain ⟨Un, hUn, hneg⟩ := exists_finrank_eq_sigNeg_and_negDef Q₀
  have hUnle : ∀ u ∈ Un, Q₀ u ≤ 0 := fun u hu => by
    by_cases h0 : u = 0
    · rw [h0, QuadraticMap.map_zero]
    · have h := hneg ⟨u, hu⟩ (by simpa using h0)
      rw [QuadraticMap.restrict_apply, QuadraticMap.neg_apply] at h
      linarith
  have hdisj : Un ⊓ K = ⊥ := by
    rw [Submodule.eq_bot_iff]
    intro x hx
    by_contra h0
    have h := hneg ⟨x, hx.1⟩ (by simpa using h0)
    rw [QuadraticMap.restrict_apply, QuadraticMap.neg_apply, hzero x hx.2] at h
    linarith
  have hdim : finrank ℝ ↥(Un ⊔ K) = finrank ℝ Un + z := by
    have h := Submodule.finrank_sup_add_finrank_inf_eq Un K
    rw [hdisj, finrank_bot, add_zero] at h
    rw [h, hKdef, finrank_span_eq_card hv, Fintype.card_fin]
  have hnegt : ((-(QB - t • QR)).restrict (Un ⊔ K)).PosDef := by
    rintro ⟨x, hx⟩ hx0
    obtain ⟨u, hu, w, hw, rfl⟩ := Submodule.mem_sup.mp hx
    have hx0' : u + w ≠ 0 := fun h => hx0 (Subtype.ext h)
    rw [QuadraticMap.restrict_apply, QuadraticMap.neg_apply]
    have hsplit : (QB - t • QR) (u + w) = Q₀ (u + w) - (t - c) * QR (u + w) := by
      rw [hQ₀, shifted_apply, shifted_apply]
      ring
    have hadd : Q₀ (u + w) = Q₀ u + Q₀ w + QuadraticMap.polar Q₀ u w := by
      rw [QuadraticMap.polar]
      ring
    have hpw : QuadraticMap.polar Q₀ u w = 0 := by
      rw [QuadraticMap.polar_comm]
      exact hpolar w hw u
    have hR' := hR (u + w) hx0'
    rw [hsplit, hadd, hzero w hw, hpw]
    nlinarith [hUnle u hu, mul_pos (sub_pos.mpr hct) hR']
  have h := le_sigNeg_of_negDef _ hnegt
  rw [hdim, hUn] at h
  exact h

end

end Navier.HangingFaceFlux.RepairContract.FiniteComparison.ModeCount

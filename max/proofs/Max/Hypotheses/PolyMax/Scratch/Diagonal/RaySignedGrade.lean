import Max.Hypotheses.PolyMax.Scratch.Diagonal.RaySignedPatch

/-! # Both strict improvement and a uniform ceiling for the same six sites

The unit slot in the joined menu strictly beats both former weights
at all tiny nonzero projected fields on this patch. Even with arbitrary
additional lengths, however, the operator term alone makes every
possible payment small. Neither comparison depends on angular rank.
-/

namespace Max.Hypotheses.PolyMax.Scratch.Diagonal.RaySignedGrade

open Electrostatics (field)
open RayPairSplit RayPairSample RayPairReach RayAtlas RaySignedFee RaySignedMenu RaySignedPatch
open Resolution.BranchCuspImplicit
open scoped ENNReal
set_option autoImplicit false
noncomputable section

variable {A t u B δ : ℝ} {x : Space}

theorem lower (v : Valid A t u) (small : ‖x‖ < 1/8) (i : Fin 6) :
    1/2 ≤ ‖x-P u i‖ := by
  rw [← dist_eq_norm]
  have h := dist_triangle 0 x (P u i)
  rw [dist_zero_left x] at h
  linarith only [small,h,(RayPairGauge.radius v i).1]

theorem upper {ι : Type} [Fintype ι] [Nonempty ι] (v : Valid A t u)
    (d : x ∈ Domain (P u) (Q A t u)) (g : Good (P u) (Q A t u) x)
    (h : x ∈ tiny (P u) (Q A t u) (1048576*B) δ) (L : Fin 6 → ι → ℝ) :
    weight (P u) (Q A t u) L x ≤ (ENNReal.ofReal B ^ 2)⁻¹ := by
  apply Finset.sup'_le
  intro a _
  have fp := RayDipoleFee.pos d
  have low : B ≤ ‖J (P u) (Q A t u) x‖ * ‖x-P u a.1‖ /
      (4194304 * ‖field (P u) (Q A t u) x‖) := by
    rw [le_div_iff₀ (by positivity)]
    linarith only [h.2.2.2,mul_le_mul g.1.le (lower v h.1 a.1) (by norm_num)
      (norm_nonneg _)]
  rw [score,ENNReal.inv_le_inv]
  exact pow_le_pow_left₀ (by positivity)
    (ENNReal.ofReal_le_ofReal (le_max_of_le_right (le_max_of_le_left low))) _

theorem unit (v : Valid A t u) (d : x ∈ Domain (P u) (Q A t u))
    (g : Good (P u) (Q A t u) x) (small : ‖x‖ < 1/8)
    (low : ‖field (P u) (Q A t u) x‖ ≤ 1/64) :
    (ENNReal.ofReal ((1/64)/‖field (P u) (Q A t u) x‖) ^ 2)⁻¹ ≤
      weight (P u) (Q A t u) (joined (P u) (Q A t u)) x := by
  let i := Fin.succ (0:Fin 5)
  let w : RayLengths.Index 6 := (i,0)
  let N := ‖field (P u) (Q A t u) x‖
  have fp : 0 < N := RayDipoleFee.pos d
  have len : joined (P u) (Q A t u) i (.inl w) = 1 := by
    change adjust (dist (P u i) (P u i)) = 1
    simp [adjust]
  apply le_trans _ (slot (P u) (Q A t u) (joined (P u) (Q A t u)) i (.inl w) x)
  rw [len,score,ENNReal.inv_le_inv]
  apply pow_le_pow_left₀ (by positivity)
  apply ENNReal.ofReal_le_ofReal
  have rn : ‖x-P u i‖ ≤ 2 := by rw [← dist_eq_norm]; exact RayPairGauge.upper small u
  have cost : ‖J (P u) (Q A t u) x‖ * ‖x-P u i‖ ≤ 64 :=
    (mul_le_mul g.2.le rn (norm_nonneg _) (by norm_num)).trans_eq (by norm_num)
  have half := lower v small i
  have tp : 1/2 ≤ RayCrossover.tail ‖x-P u i‖ 1 := by
    rw [RayCrossover.tail,div_one,le_min_iff,le_div_iff₀ (by linarith only [half])]
    exact ⟨half,by linarith only [rn]⟩
  have eq : (1/64)/N*N = 1/64 := div_mul_cancel₀ _ fp.ne'
  apply RaySignedAxis.enough (nonzero d) (sub_ne_zero.mpr (d.1.1 i)) zero_lt_one
    ((one_le_div fp).mpr low) _ 0
  · rw [zero_smul,sub_zero,eq]
    apply ((J _ _ x).le_opNorm _).trans
    linarith only [cost,tp]
  rw [eq]
  exact cost.trans (by norm_num)

theorem strict (v : Valid A t u) (d : x ∈ Domain (P u) (Q A t u))
    (g : Good (P u) (Q A t u) x) (h : x ∈ tiny (P u) (Q A t u) (1048576*B) δ)
    (b : 1 ≤ B) : RayClusterLoss.best (P u) (Q A t u) x <
      weight (P u) (Q A t u) (joined (P u) (Q A t u)) x := by
  let N := ‖field (P u) (Q A t u) x‖
  have fp : 0 < N := RayDipoleFee.pos d
  have tiny' : x ∈ tiny (P u) (Q A t u) ((1/32)/N) δ := by
    refine ⟨h.1,h.2.1,h.2.2.1,?_⟩
    change (1/32)/N*N < 1/16
    rw [div_mul_cancel₀ _ fp.ne']
    norm_num
  have low : N ≤ 1/64 := by
    have z : 1048576 * B * N < 1/16 := h.2.2.2
    linarith only [z,le_mul_of_one_le_left fp.le b]
  apply lt_of_le_of_lt (RayPairLoss.upper v d tiny')
  apply lt_of_lt_of_le _ (unit v d g h.1 low)
  rw [ENNReal.inv_lt_inv,← ENNReal.ofReal_pow (by positivity),
    ← ENNReal.ofReal_pow (by positivity)]
  apply (ENNReal.ofReal_lt_ofReal_iff (by positivity)).mpr
  exact pow_lt_pow_left₀ (div_lt_div_of_pos_right (by norm_num) fp) (by positivity)
    (by decide)

end
end Max.Hypotheses.PolyMax.Scratch.Diagonal.RaySignedGrade

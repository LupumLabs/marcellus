import Mhd.Kyp.Hall.Locality.ModalTrial
import Mhd.Kyp.Hall.Locality.RateMix

/-!
# Strict recovery by increasing the modal rate

The affine exchange is linear in the offset scaled by the rate. The
penalty is convex jointly in this scaled offset and the squared rate.
An arbitrarily small share of a strict trial therefore suffices to
make the residual strict at any larger positive rate.
-/

namespace Mhd.Kyp.Hall.Model.Cycle.Recovery
noncomputable section

open Matrix
attribute [local simp] Matrix.cons_val_two Matrix.cons_val_three

variable {s l L q : ℝ} {U V : Matrix (Fin 4) (Fin 4) ℝ}

private theorem mix_performance (w : Weights l q L) (x : Fin 4 → ℝ) :
    (1-w.share)*modePerformance s l U x + w.share*modePerformance s q V x ≤
      modePerformance s L (w.mix U V) x := by
  have h (i : Fin 4) := w.penalty
    ((U *ᵥ x) i - 6/5*x i) ((V *ᵥ x) i - 6/5*x i)
  have hz : x ⬝ᵥ modeG s x = 0 := by
    simp [modeG,dotProduct,Fin.sum_univ_four]
    ring
  simp only [modePerformance,Weights.mix,add_mulVec,smul_mulVec,one_mulVec,add_dotProduct,
    smul_dotProduct,hz,Pi.add_apply,Pi.smul_apply,smul_eq_mul]
  linarith only [h 2,h 3,congrArg (· * ((U *ᵥ x) ⬝ᵥ modeG s x)) w.left_eq,
    congrArg (· * ((V *ᵥ x) ⬝ᵥ modeG s x)) w.right_eq]

theorem strict_of_weak (hs : 0 < s) (hu : s ≤ 1) (hl : 0 < l) (hL : l < L)
    (hsym : U.IsSymm) (h : ∀ x, 0 ≤ modePerformance s l U x) :
    ∃ W : Matrix (Fin 4) (Fin 4) ℝ, W.IsSymm ∧
      ∀ x, x ≠ 0 → 0 < modePerformance s L W x := by
  obtain ⟨hq,hv⟩ := jet_trial hs
  obtain ⟨V,hV⟩ := hv s le_rfl hu
  let w := Weights.of_lt hl hL (jetRate s)
  refine ⟨w.mix U V,((hsym.smul w.left).add (hV.symmetric.smul w.right)).add
    (isSymm_one.smul _),?_⟩
  intro x hx
  exact lt_of_lt_of_le
    (add_pos_of_nonneg_of_pos (mul_nonneg (sub_nonneg.mpr w.below.le) (h x))
      (mul_pos w.positive (hV.strict x hx))) (mix_performance w x)

end
end Mhd.Kyp.Hall.Model.Cycle.Recovery

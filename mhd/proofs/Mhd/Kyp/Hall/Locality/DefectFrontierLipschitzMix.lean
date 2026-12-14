import Mhd.Kyp.Hall.Locality.DefectFrontierLipschitzMargin
import Mhd.Kyp.Hall.Locality.LocalMix

/-!
# Transferring a feasible rate to a new contrast

The share of a target witness is its required error correction divided
by the sum of error and margin. The squared-rate interpolation then pays
an increment linear in the contrast change, independent of the source rate.
-/

namespace Mhd.Kyp.Hall.Model.Cycle.DefectFrontier
noncomputable section

open Matrix Mhd.HallCycle Recovery

variable {l q ε δ : ℝ}

private theorem choose_weights (hl : 0 < l) (he : 0 < ε) (hd : 0 < δ) (q : ℝ) :
    ∃ w : Weights l q (l + 2*q^2/ε*δ), (1-w.share)*(4*l*δ) = w.share*ε := by
  let s := 4*l*δ/(ε + 4*l*δ)
  let L := l + 2*q^2/ε*δ
  have hs : 0 < s := by unfold s; positivity
  have hu : s < 1 := (div_lt_one (by positivity)).mpr (by linarith)
  have ha : (1-s)*(4*l*δ) = s*ε := by
    unfold s
    field_simp
    ring
  have hL : 0 < L := by unfold L; positivity
  have hb : (1-s)*l^2 + s*q^2 ≤ L^2 := by
    have h₀ : s*ε ≤ 4*l*δ := by linarith only [ha,show 0 < s*(4*l*δ) by positivity]
    have h₁ : s*q^2 ≤ 2*l*(2*q^2/ε*δ) := by
      have h := mul_le_mul_of_nonneg_right h₀ (sq_nonneg q)
      field_simp
      linarith only [h]
    unfold L
    linarith only [h₁,sq_nonneg (2*q^2/ε*δ),mul_nonneg hs.le (sq_nonneg l)]
  exact ⟨⟨s,(1-s)*l/L,s*q/L,hs,hu,hL,mul_div_cancel₀ _ hL.ne',mul_div_cancel₀ _ hL.ne',hb⟩,ha⟩

variable {m R : ℕ} [NeZero (2*m)] {p : Prop} {c d : ℝ} {D : Storage m}

/-- Any source rate at c transfers to d using a storage with positive
relative margin at d. Only the target storage enters the coefficient. -/
theorem Margin.transfer (h : Margin d q ε D) (hd : Local p R D) (he : 0 < ε)
    (hl : l ∈ weakSet p m R c) :
    l + 2*q^2/ε*|d-c| ∈ weakSet p m R d := by
  by_cases hc : d = c
  · simpa [hc]
  obtain ⟨hp,B,hb,hw⟩ := hl
  obtain ⟨w,ha⟩ := choose_weights hp he (abs_pos.mpr (sub_ne_zero.mpr hc)) q
  have hv : Local p R (w.mix B D) :=
    ((hb.scale w.left).add (hd.scale w.right)).add (local_one.scale _)
  refine ⟨w.rate,_,hv,weak_of_unit ?_⟩
  intro x hx
  have h₁ := (abs_le.mp (contrast_loss hb.symm hw hp d hx.2)).1
  have h₂ : -(4*l*|d-c| * reference x) ≤ performance d l B x :=
    h₁.trans (sub_le_self _ (hw x hx.2))
  apply le_trans _ (w.mix_performance B D x d)
  linarith only [mul_le_mul_of_nonneg_left h₂ (sub_nonneg.mpr w.below.le),
    mul_le_mul_of_nonneg_left (h x hx) w.positive.le,congrArg (· * reference x) ha]

/-- The target minimum has a one-sided bound from every feasible source
contrast, even on another component of the domain. -/
theorem Margin.compare (h : Margin d q ε D) (hd : Local p R D) (he : 0 < ε)
    (hm : 3 ≤ m) (hn : (weakSet p m R c).Nonempty) :
    sInf (weakSet p m R d) ≤ sInf (weakSet p m R c) + 2*q^2/ε*|d-c| :=
  csInf_le ⟨0,fun _ hl => hl.1.le⟩ (h.transfer hd he (attained hm hn))

end
end Mhd.Kyp.Hall.Model.Cycle.DefectFrontier

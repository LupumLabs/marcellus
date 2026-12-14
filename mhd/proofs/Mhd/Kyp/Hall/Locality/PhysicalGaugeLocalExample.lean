import Mhd.Kyp.Hall.Locality.PhysicalGaugeLocal

/-!
# Two obstructions to scalar gauge arguments

The minimum trace can distinguish a target from its negative.
A unique minimizing completion can require a full-rank block.
-/

namespace Mhd.Kyp.Hall.Model.Cycle.Physical.Affine.Adjoint
noncomputable section

variable {y : ℝ}

private theorem gauge_family (hy : 0 < y) {v : ℝ} (hv : 0 ≤ v) :
    gauge y ⟨-1,1,0,v⟩ = 1+v := by
  let a : Columns := ⟨-1,1,0,v⟩
  have hp : (scaled y a 0 0).PSD := by
    simp [a,scaled,Multiplier.PSD,Block.PSD,hy.le,hv,mul_nonneg hy.le hv]
  have hu := gauge_le hy hp
  obtain ⟨b,f,⟨_,hq⟩,he⟩ := gauge_attained hy a
  rw [displayed_trace hy] at hu he
  simp [scaled,Block.PSD,a] at hq
  have hr := nonneg_of_mul_nonneg_right hq.1 hy
  change gauge y a = _
  simp only [a] at hu he ⊢
  linarith only [hu,he,hr,hq.2.1]

theorem gauge_asymmetric (hy : 0 < y) :
    gauge y ⟨-1,1,0,0⟩ = 1 ∧ 1 < gauge y ⟨1,-1,0,0⟩ := by
  refine ⟨by simpa using gauge_family hy (le_refl (0:ℝ)),?_⟩
  obtain ⟨b,f,⟨hp,_⟩,he⟩ := gauge_attained hy ⟨1,-1,0,0⟩
  rw [displayed_trace hy] at he
  simp [scaled,Block.PSD] at hp
  have hf := nonneg_of_mul_nonneg_right hp.1 hy
  by_contra! hn
  have hb : b = 1 := by linarith only [he,hn,hf,hp.2.1]
  have hg : f = 1 := by linarith only [he,hn,hf,hp.2.1]
  norm_num [hb,hg] at hp

theorem gauge_full_rank (hy : 0 < y) :
    let a : Columns := ⟨-1,1,0,1⟩
    gauge y a = 2 ∧ ∀ b f, (scaled y a b f).PSD →
      (displayed y a b f).normalizedTrace y = gauge y a →
      b = 0 ∧ f = 0 ∧ (scaled y a b f).U.PD ∧ (scaled y a b f).V = ⟨0,0,0⟩ := by
  have hg : gauge y ⟨-1,1,0,1⟩ = 2 := by
    simpa only [one_add_one_eq_two] using gauge_family hy zero_le_one
  refine ⟨hg,?_⟩
  rintro b f ⟨_,hq⟩ he
  rw [displayed_trace hy,hg] at he
  simp [scaled,Block.PSD] at hq
  have hr := nonneg_of_mul_nonneg_right hq.1 hy
  have hb : b = 0 := by linarith only [hr,hq.2.1,he]
  have hf : f = 0 := by linarith only [hr,hq.2.1,he]
  simp [hb,hf,scaled,Block.PD,hy]

end
end Mhd.Kyp.Hall.Model.Cycle.Physical.Affine.Adjoint

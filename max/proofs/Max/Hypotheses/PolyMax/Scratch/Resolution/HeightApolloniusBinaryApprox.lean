import Max.Hypotheses.PolyMax.Scratch.Resolution.HeightApolloniusBinaryLineStrong
import Max.Hypotheses.PolyMax.Scratch.Resolution.HeightApolloniusBinaryPacked
import Max.Hypotheses.PolyMax.Scratch.Resolution.HeightApolloniusBinaryFloor

/-! # Simultaneous near equality at every codeword and every packed root

The constant pair (1,1) works on the physical positive sheet.
As h tends to zero every used reference is a unit distance away
from each packed root. All limits are taken in the explicit data,
without any hypothesis on the selected positive strengths.
-/

namespace Max.Hypotheses.PolyMax.Scratch.Resolution.HeightApolloniusBinaryApprox

open HeightApolloniusBinaryRepeat HeightApolloniusBinaryLine HeightApolloniusBinaryPacked
open HeightApolloniusBinaryError HeightApolloniusRestriction Filter Topology
open HeightApolloniusBinary (Bits support)

set_option autoImplicit false
noncomputable section

variable {k r m : ℕ} {w : Bits (count k r m)} {ε : ℝ}

def sites (k r m : ℕ) (h : ℝ) := line ∘ site (k*(r+1)) m h

def rows (k r m : ℕ) (h : ℝ) := sample (k*(r+1)) m h

theorem central (f m : ℕ) (i : Fin m) : middle f m 0 (i.natAdd f) = 0 := by
  simp [middle,site,Fin.val_natAdd,show ¬f+i.val+1 < f by omega]

theorem unit_product (wc : w ∈ code k r m) (i : Fin m) :
    product (sites k r m 0) (support w) (row (k*(r+1)) m 0 i) = 1 := by
  apply Finset.prod_eq_one
  intro j hj
  simp only [sites,Function.comp_apply,row,central,distance]
  norm_num [site,left wc hj]

theorem smooth (w : Bits (count k r m)) (i : Fin m) :
    Continuous fun h => product (sites k r m h) (support w) (row (k*(r+1)) m h i) := by
  unfold product
  apply continuous_finsetProd
  intro j _
  simp only [sites,Function.comp_apply,row,distance,middle,site]
  fun_prop

theorem uniform (ep : 0 < ε) (k r m : ℕ) :
    ∀ᶠ h in 𝓝 (0:ℝ), ∀ w ∈ code k r m, ∀ x ∈ rows k r m h,
      Close (sites k r m h) w 1 1 ε x := by
  have near : ∀ᶠ h in 𝓝 (0:ℝ), ∀ w : code k r m, ∀ i : Fin m,
      |1-product (sites k r m h) (support w.val) (row (k*(r+1)) m h i)| < ε := by
    refine eventually_all.mpr fun w => eventually_all.mpr fun i => ?_
    have step : ContinuousAt (fun h =>
        |1-product (sites k r m h) (support w.val) (row (k*(r+1)) m h i)|) 0 :=
      (continuous_const.sub (smooth w.val i)).abs.continuousAt
    exact step.eventually (gt_mem_nhds (by simpa [unit_product w.property] using ep))
  filter_upwards [near] with h valid w wc x hx
  obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp hx
  have fit := valid ⟨w,wc⟩ i
  simp only [Close,map_one,one_pow,one_mul]
  apply fit.le.trans
  apply le_mul_of_one_le_right ep.le
  exact le_add_of_nonneg_right (Finset.prod_nonneg fun _ _ => sq_nonneg _)

end
end Max.Hypotheses.PolyMax.Scratch.Resolution.HeightApolloniusBinaryApprox

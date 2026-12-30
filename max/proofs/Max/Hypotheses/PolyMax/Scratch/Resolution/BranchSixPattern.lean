import Max.Hypotheses.PolyMax.Scratch.Resolution.BranchSixKernel

/-! # Five strict sign changes for a six-label array

Fix any height spacing h>0. The two adjustable strength parameters
place the two positive zeros of the leading polynomial at heights
sqrt(2)h and sqrt(6)h. Then a single small positive radial change
makes all six tests strict on the actual inverse powers.
-/

namespace Max.Hypotheses.PolyMax.Scratch.Resolution.BranchSixPattern

open BranchSixKernel Filter Topology

set_option autoImplicit false
noncomputable section

def B (h : ℝ) := 15 / (4*(1+2*h^2)*(1+6*h^2))

def A (h : ℝ) := B h * (2+8*h^2) / 3

def Pattern (f : ℝ → ℝ) (h : ℝ) :=
  f (-(3*h)) < 0 ∧ 0 < f (-(2*h)) ∧ f (-h) < 0 ∧
    0 < f h ∧ f (2*h) < 0 ∧ 0 < f (3*h)

def sample (h t z : ℝ) := 2*z*value (A h) (B h) z t

theorem identity (h z : ℝ) : lead (A h) (B h) z 0 =
    B h * (z^2-2*h^2)*(z^2-6*h^2) / r z 0^7 := by
  rw [constant,A]
  have eq : 15/4 = B h*(1+2*h^2)*(1+6*h^2) := by
    unfold B
    have h1 : 0 < 1+2*h^2 := by positivity
    have h2 : 0 < 1+6*h^2 := by positivity
    field_simp
  rw [eq]
  ring

theorem sign {h z c : ℝ} (test : 0 < c*z*(z^2-2*h^2)*(z^2-6*h^2)) :
    ∀ᶠ t in 𝓝[>] (0:ℝ), 0 < c*sample h t z := by
  have pos : 0 < B h := by unfold B; positivity
  have rp := positive z (by norm_num : (-1:ℝ)<0)
  have eq : c*2*z*lead (A h) (B h) z 0 =
      2*B h*(c*z*(z^2-2*h^2)*(z^2-6*h^2))/r z 0^7 := by rw [identity]; ring
  have hp : 0 < c*2*z*lead (A h) (B h) z 0 := by rw [eq]; positivity
  have ct := (continuousAt_const.mul (BranchSixKernel.continuous (A h) (B h) z)).eventually
    (lt_mem_nhds hp)
  filter_upwards [ct.filter_mono nhdsWithin_le_nhds,self_mem_nhdsWithin,
    (eventually_lt_nhds (by norm_num : (0:ℝ)<1)).filter_mono nhdsWithin_le_nhds] with t ht tp hi
  change 0<t at tp
  rw [sample,exact_value _ _ _ (by rwa [abs_of_pos tp])]
  change 0 < c*2*z*lead (A h) (B h) z t at ht
  linarith only [mul_pos (sq_pos_of_pos tp) ht]

theorem pattern {h : ℝ} (hp : 0<h) : ∀ᶠ t in 𝓝[>] (0:ℝ), Pattern (sample h t) h := by
  have first := sign (h := h) (z := h) (c := 1) (by
    convert show 0 < 5*h^5 by positivity using 1; ring)
  have next := sign (h := h) (z := 2*h) (c := -1) (by
    convert show 0 < 8*h^5 by positivity using 1; ring)
  have last := sign (h := h) (z := 3*h) (c := 1) (by
    convert show 0 < 63*h^5 by positivity using 1; ring)
  filter_upwards [first,next,last] with t a b c
  have odd (z : ℝ) : sample h t (-z) = -sample h t z := by
    simp [sample,value,K,r]
  simp only [one_mul,neg_one_mul,neg_pos] at a b c
  rw [Pattern,odd,odd,odd]
  exact ⟨neg_lt_zero.mpr c,neg_pos.mpr b,neg_lt_zero.mpr a,a,b,c⟩

end
end Max.Hypotheses.PolyMax.Scratch.Resolution.BranchSixPattern

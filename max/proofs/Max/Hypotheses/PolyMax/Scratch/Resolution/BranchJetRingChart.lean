import Max.Hypotheses.PolyMax.Scratch.Resolution.BranchJetRingPrice
import Max.Hypotheses.PolyMax.Scratch.Resolution.BranchJetSignal

/-! # The same chart works all the way to the balanced ring

At the fixed radius 192r=2⁻³⁴ the first-order amplitude pays the other
three initial errors, the leakage at axial width 2⁻¹⁵ and the whole
tail. This is a genuine witness for the real polynomial chart, with
no dependence on how close ε is to zero.
-/

namespace Max.Hypotheses.PolyMax.Scratch.Resolution.BranchJetRingChart

open BranchJetRing BranchJetRingPrice BranchJetMeasure BranchJetExpansion
open BranchJetFit BranchJetPick BranchJetPrimitive BranchJetPrice

set_option autoImplicit false
noncomputable section

variable {ε : ℝ}

def t : ℝ := 1/2^34
def r := t/192
def η : ℝ := (8*4096)⁻¹

theorem tp : 0 < t := by norm_num [t]
theorem rp : 0 < r := by unfold r; exact div_pos tp (by norm_num)
theorem tr : 192*r = t := mul_div_cancel₀ _ (by norm_num)

theorem higher (lo : 0 ≤ ε) (hi : ε ≤ 1/4) {j : ℕ} (pos : 1 ≤ j) :
    amp p (q ε) 0 1 j ≤ 12*64^j*4 := by
  have h := BranchJetSignal.bound off (q ε) pos
  rw [clearance,one_mul,BranchJetRing.scale hi] at h
  exact h.trans (mul_le_mul_of_nonneg_left (by linarith) (by positivity))

theorem large (lo : 0 ≤ ε) (hi : ε ≤ 1/4) (j : ℕ) (lt : j < 4) (ne : j ≠ 1) :
    16*4096 * amp p (q ε) 0 t j ≤ amp p (q ε) 0 t 1 := by
  rcases eq_or_ne j 0 with z | nz
  · rw [z,start (root ε).2,mul_zero]
    exact nonneg ..
  rw [identity p (q ε) 0 tp,identity p (q ε) 0 tp,BranchJetRingPrice.size lo hi]
  refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
    (higher lo hi (show 1 ≤ j by omega)) (pow_nonneg tp.le _)) (by norm_num :
      (0:ℝ) ≤ 16*4096)).trans ?_
  have cases : j = 2 ∨ j = 3 := by omega
  rcases cases with rfl|rfl <;> norm_num [t] <;> linarith

theorem top (lo : 0 ≤ ε) (hi : ε ≤ 1/4) (j : ℕ) (lt : j < 4) :
    amp p (q ε) 0 t j ≤ amp p (q ε) 0 t 1 := by
  by_cases eq : j = 1
  · rw [eq]
  exact (le_mul_of_one_le_left (nonneg ..) (by norm_num : (1:ℝ) ≤ 16*4096)).trans
    (large lo hi j lt eq)

theorem control (lo : 0 ≤ ε) (hi : ε ≤ 1/4) :
    Controls p (q ε) 0 r (amp p (q ε) 0 t 1) := by
  refine ⟨off,rp,nonneg ..,?_,?_⟩
  · norm_num [tr,t,clearance]
  rw [tr]
  exact initial off (top lo hi)

theorem cert (lo : 0 ≤ ε) (hi : ε ≤ 1/4) :
    Witness p (q ε) 0 r (amp p (q ε) 0 t 1) η 1 plane (form p (q ε) 0 r 1) (1/r) := by
  have pr := at_radius (BranchJetRingPrice.pair hi) rp
  rw [pow_one] at pr
  refine ⟨control lo hi,by norm_num [η],by norm_num [η],by decide,homogeneous ..,
    gradient off _ _ (by decide : 0 < 1),pr,?_⟩
  have cap : 1/r * amp p (q ε) 0 (192*r) 1 ≤ 4096 := by
    rw [tr,identity p (q ε) 0 tp,BranchJetRingPrice.size lo hi]
    norm_num [r,t]
    linarith
  have cost := BranchJetPay.paid (by norm_num : (0:ℝ) < 4096)
    (BranchJetResultant.Resolves.nonneg pr) (by norm_num [ratio,tr,t,clearance]) cap
    (by rw [tr]; exact large lo hi)
  rwa [tr] at cost

end
end Max.Hypotheses.PolyMax.Scratch.Resolution.BranchJetRingChart

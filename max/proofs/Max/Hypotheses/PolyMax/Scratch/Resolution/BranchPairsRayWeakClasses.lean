import Max.Hypotheses.PolyMax.Scratch.Resolution.BranchPairsRayWeakStrip

/-! # The opposite replay with charges grouped by sign

Put all positive pairs on the first axis and all negative pairs on
the second. The coordinate of the anchor isolates its own sign class.
Each pair contributes the same signed difference between evaluation
at the anchor and at its antipode. Since the class carries one fourth
of gap times unsigned slope, this signal is uniform in the label count.
These identities concern the limit before resolving repeated sites.
-/

namespace Max.Hypotheses.PolyMax.Scratch.Resolution.BranchPairsRayWeakClasses

open BranchPairsMoments BranchPairsData BranchPairsDirections BranchCircleInverse
open BranchPairsRayWeak BranchPairsRayWeakMove BranchPairsRayWeakLocal
open Finset
open PolyMax.Resolution.SplitScale (gap)
open BranchPairsSource (source)

set_option autoImplicit false
noncomputable section

variable {m : ℕ}

def group (i : Idx m) := decide (0 < source 0 i)
def coord (i : Idx m) : Fin 3 := if group i then 0 else 1
def input (i : Idx m) : ℝ := if group i then 1 else 0
def axis (i : Idx m) := stereo (input i)
abbrev ref (m : ℕ) := reference (input (m := m))

def scale (z : Joint (N m)) := gap z.1.1 z.2 * Conditioned.slope z.1.1 z.1.2 z.2

def block (i : Idx m) := ∑ j : Idx m, if group j = group i then source 0 j else 0

theorem unit (m : ℕ) : BranchPairsRayWeakLocal.Unit (ref m) := by
  intro j
  obtain ⟨i,k,rfl⟩ := labels j
  change dist 0 (p axis 0 (label i k)) = 1
  fin_cases k <;> simp [fst,snd,initial,axis,BranchPairsDirections.unit]

theorem active (m : ℕ) : 0 < scale (ref m) := by
  rw [scale,gap_eq (unit m),one_mul]
  apply Conditioned.slope_pos ⟨0,live _⟩
  exact fun i => dist_pos.mp (by rw [unit m i]; exact zero_lt_one)

theorem scale_eq (m : ℕ) : scale (ref m) = 2 * ∑ i : Idx m, |source 0 i| := by
  rw [scale,gap_eq (unit m),one_mul,Conditioned.slope]
  have h : BranchPairsRayWeakLocal.Unit (ref m) := unit m
  unfold BranchPairsRayWeakLocal.Unit at h
  simp only [h,one_pow,div_one]
  change ∑ i : Fin (N m), |q 0 0 i| = _
  rw [BranchPairsData.sum]
  simp [charge,initial,sum_add_distrib,two_mul]

theorem block_scale (mp : 0 < m) (i : Idx m) :
    4 * |block i| = scale (ref m) := by
  let ε : ℝ := if group i then 1 else -1
  have test (j : Idx m) :
      2*(if group j = group i then source 0 j else 0) - source 0 j =
        ε * |source 0 j| := by
    by_cases a : 0 < source 0 i <;> by_cases b : 0 < source 0 j
    · simp [group,ε,a,b,abs_of_pos b]; ring
    · simp [group,ε,a,b,abs_of_nonpos (le_of_not_gt b)]
    · simp [group,ε,a,b,abs_of_pos b]
    · simp [group,ε,a,b,abs_of_nonpos (le_of_not_gt b)]; ring
  have sum := sum_congr (s₁ := univ) rfl (fun j _ => test j)
  rw [sum_sub_distrib,← mul_sum,BranchPairsSource.total mp,sub_zero,← mul_sum] at sum
  have e : 2 * block i = ε * ∑ j : Idx m, |source 0 j| := sum
  have he : |ε| = 1 := by unfold ε; split <;> norm_num
  have mag := congrArg abs e
  rw [abs_mul,abs_of_pos (by norm_num : (0:ℝ)<2),abs_mul,he,one_mul,
    abs_of_nonneg (show 0 ≤ ∑ j : Idx m, |source 0 j| by positivity)] at mag
  rw [scale_eq]
  linarith only [mag]

theorem agree (i j : Idx m) (same : group j = group i) : axis j = axis i := by
  simp [axis,input,same]

theorem first (i : Idx m) : axis i (coord i) = 1 := by
  cases eq : group i <;> norm_num [axis,input,coord,eq,stereo]

theorem other (i j : Idx m) (ne : group j ≠ group i) : axis j (coord i) = 0 := by
  cases a : group i <;> cases b : group j <;> simp_all [axis,input,coord,stereo]

theorem flip (i : Idx m) : dist (axis i) (-axis i) = 2 := by
  rw [dist_eq_norm,sub_neg_eq_add,← two_smul ℝ,norm_smul,Real.norm_eq_abs,
    abs_of_pos (by norm_num : (0:ℝ)<2)]
  simp [axis,BranchPairsDirections.unit]

end
end Max.Hypotheses.PolyMax.Scratch.Resolution.BranchPairsRayWeakClasses

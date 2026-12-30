import Max.Hypotheses.PolyMax.Scratch.Resolution.BranchPairsLattice

/-! # The central oscillation controls the whole odd lattice

The reference polynomial has real roots at the even integers from
−2m to 2m. Its maximum absolute value on [0,2] is positive and is
attained in the interior. Shifting any interior point outwards by
steps of two alternates sign and only increases the absolute value.
This gives disjoint brackets with the full central margin.
-/

namespace Max.Hypotheses.PolyMax.Scratch.Resolution.BranchPairsPeak

open BranchPairsTarget Set Polynomial

set_option autoImplicit false
noncomputable section

variable {m : ℕ} {ε : ℝ}

def cap (m : ℕ) := sSup ((fun y => |odd m y|) '' Icc 0 2)

theorem axis (m : ℕ) : odd m 0 = 0 := by simp [odd]

theorem second (mp : 0 < m) : odd m 2 = 0 := by
  let i : BranchPairsLattice.Spot m := some (.inl ⟨0,mp⟩)
  rw [BranchPairsLattice.split]
  exact Finset.prod_eq_zero (Finset.mem_univ i)
    (by simp [i,BranchPairsLattice.site,BranchPairsLattice.index])

theorem central (mp : 0 < m) : 0 < cap m ∧
    (∃ ε ∈ Ioo (0:ℝ) 2, |odd m ε| = cap m) ∧
    ∀ y : ℝ, |y| ≤ 2 → |odd m y| ≤ cap m := by
  let f := fun y => |odd m y|
  have ct : ContinuousOn f (Icc 0 2) := by
    have c : Continuous (fun y : ℝ => eval (y^2) (target m)) :=
      by simp only [target,eval_prod,eval_sub,eval_X,eval_C]; fun_prop
    exact (continuous_id.mul c).abs.continuousOn
  have le (y : ℝ) (hy : y ∈ Icc (0:ℝ) 2) : f y ≤ cap m :=
    le_csSup (isCompact_Icc.image_of_continuousOn ct).bddAbove (mem_image_of_mem _ hy)
  have ne : odd m 1 ≠ 0 := by
    intro eq
    have h := BranchPairsTarget.cross mp
    simp only [test,Nat.cast_zero,mul_zero,zero_add,eq,zero_mul,lt_self_iff_false] at h
  have pos : 0 < cap m := (abs_pos.mpr ne).trans_le (le 1 (by constructor <;> norm_num))
  refine ⟨pos,?_,?_⟩
  · obtain ⟨y,hy,high⟩ := isCompact_Icc.exists_isMaxOn
      (nonempty_Icc.mpr (by norm_num : (0:ℝ) ≤ 2)) ct
    have eq : f y = cap m := le_antisymm (le y hy)
      (csSup_le (Nonempty.image _ ⟨y,hy⟩) (by rintro _ ⟨z,hz,rfl⟩; exact high hz))
    have yp : 0 < |odd m y| := pos.trans_eq eq.symm
    refine ⟨y,⟨hy.1.lt_of_ne ?_,hy.2.lt_of_ne ?_⟩,eq⟩
    · rintro rfl
      simp [axis] at yp
    rintro rfl
    simp [second mp] at yp
  intro y hy
  have h := le |y| ⟨abs_nonneg _,hy⟩
  change |odd m (|y|)| ≤ _ at h
  rcases le_total 0 y with p|n
  · rwa [abs_of_nonneg p] at h
  rwa [abs_of_nonpos n,mirror,abs_neg] at h

theorem shift (m : ℕ) (x : ℝ) :
    odd m (x+2)*(x-2*m) = odd m x*(x+2*m+2) := by
  induction m with
  | zero => simp [odd,target]; ring
  | succ m ih =>
    have step (z) : odd (m+1) z = odd m z*(z^2-(2*m+2)^2) := by
      simp [odd,target,Finset.prod_range_succ,cut,mul_assoc]
    rw [step,step,Nat.cast_succ]
    linear_combination (x-2*m-2)*(x+2*m+4) * ih

def node (ε : ℝ) (i : ℕ) := ε+2*i

theorem next (inside : ε ∈ Ioo (0:ℝ) 2) {i : ℕ} (hi : i < m) :
    odd m (node ε i)*odd m (node ε (i+1)) < 0 ∧
      |odd m (node ε i)| < |odd m (node ε (i+1))| := by
  have low : 0 < node ε i := by unfold node; linarith [inside.1, Nat.cast_nonneg (α := ℝ) i]
  have high : node ε i < 2*m := by
    have le : (i:ℝ)+1 ≤ m := by exact_mod_cast hi
    unfold node
    linarith [inside.2]
  have ne : odd m (node ε i) ≠ 0 := by
    rw [BranchPairsLattice.split,Finset.prod_ne_zero_iff]
    intro j _
    apply sub_ne_zero.mpr
    intro e
    unfold node BranchPairsLattice.site at e
    have d : (i:ℤ) < BranchPairsLattice.index j := by
      exact_mod_cast (show (i:ℝ) < BranchPairsLattice.index j by linarith [inside.1])
    have a : (i:ℝ)+1 ≤ BranchPairsLattice.index j := by exact_mod_cast d
    linarith [inside.2]
  have eq := shift m (node ε i)
  rw [show node ε i + 2 = node ε (i+1) by unfold node; push_cast; ring] at eq
  constructor
  · apply neg_of_mul_pos_left _ (sub_neg.mpr high).le
    rw [mul_assoc,eq,← mul_assoc]
    exact mul_pos (mul_self_pos.mpr ne) (by positivity)
  have hh := congrArg abs eq
  rw [abs_mul,abs_mul,abs_of_neg (sub_neg.mpr high),abs_of_pos (by positivity :
    0 < node ε i + 2*m+2)] at hh
  exact lt_of_mul_lt_mul_right (show |odd m (node ε i)| * -(node ε i-2*m) <
    |odd m (node ε (i+1))| * -(node ε i-2*m) by
      rw [hh]
      exact mul_lt_mul_of_pos_left (by linarith) (abs_pos.mpr ne)) (by linarith)

end
end Max.Hypotheses.PolyMax.Scratch.Resolution.BranchPairsPeak

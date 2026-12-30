import Max.Hypotheses.PolyMax.Scratch.SignSpread.FoldGain

/-! # An isolating radius from a measured derivative

Linear gain at K bits isolates the physical event to twice the
radius used for the barrier test. The radius is a universal multiple
of the nearest gap times 2⁻ᴷ. No genericity assumption enters.
-/
namespace Max.Hypotheses.PolyMax.Scratch.SignSpread.FoldWall

open Resolution.SplitScale FoldScale FoldControl EventModel EventZeros EventBarrier EventCount

set_option autoImplicit false
noncomputable section


variable {n K : ℕ} [NeZero n] {p : Fin n → Space} {q : Fin n → ℝ} {i : Fin n}
  {x y v : Space} {C : ℝ}

def radius (C : ℝ) (K : ℕ) := tol K / (16*C)

theorem positive (K : ℕ) : 0 < tol K := by unfold tol; positivity

theorem small (one : 1 ≤ C) (K : ℕ) :
    0 < radius C K ∧ 2*radius C K ≤ 1/2 ∧ radius C K ≤ 1/8 ∧
    C*(2*radius C K) ≤ tol K / 2 := by
  have t := positive K
  have cp : 0 < C := by linarith
  have up : tol K ≤ 1 := inv_le_one_of_one_le₀ (one_le_pow₀ (by norm_num))
  have a : radius C K ≤ 1/8 := (div_le_iff₀ (by positivity)).mpr (by linarith)
  refine ⟨div_pos t (by positivity),by linarith,a,?_⟩
  rw [radius,show C*(2*(tol K/(16*C)))=tol K/8 by field_simp; norm_num]
  linarith

theorem lift (off : ∀ j, x ≠ p j) (y : Space) : ∃ v, point p x v = y := by
  refine ⟨(gap p x)⁻¹ • (y-x),?_⟩
  rw [point,smul_inv_smul₀ (gap_pos off).ne',add_sub_cancel]

theorem isolate (one : 1 ≤ C) (cert : Control p q i x C) (live : q i ≠ 0)
    (z : Vanishing p q i x) (gain : FoldGain.Gain p q i x K) :
    Ball p q i x (gap p x * radius C K) := by
  obtain ⟨pos,half,eighth,fit⟩ := small one K
  have gp := gap_pos z.1
  have cp : 0 ≤ C := by linarith
  refine ⟨z,mul_pos gp pos,?_,?_⟩
  · intro j
    exact (mul_le_mul (nearest p x j) eighth pos.le dist_nonneg).trans_eq (by ring)
  intro y hy h
  obtain ⟨v,rfl⟩ := lift z.1 y
  rw [distance z.1,mul_left_comm] at hy
  have short := le_of_mul_le_mul_left hy gp
  have bound := FoldGain.restrict cert live z gain (short.trans half)
    ((mul_le_mul_of_nonneg_left short cp).trans fit) (FoldBox.zero h)
  rw [mul_zero] at bound
  have eq := norm_eq_zero.mp (le_antisymm
    (nonpos_of_mul_nonpos_right bound (positive K)) (norm_nonneg _))
  rw [eq,point,smul_zero,add_zero]

theorem wall (one : 1 ≤ C) (cert : Control p q i x C) (live : q i ≠ 0)
    (z : Vanishing p q i x) (gain : FoldGain.Gain p q i x K)
    {L : ℕ} (fit : 2*(tol L * FoldBox.wide C) < tol K * radius C K) :
    Resolved p q i L x := by
  refine ⟨_,isolate one cert live z gain,?_⟩
  intro y hy test
  obtain ⟨v,rfl⟩ := lift z.1 y
  rw [distance z.1] at hy
  have eq := mul_left_cancel₀ (gap_pos z.1).ne' hy
  obtain ⟨pos,half,_,room⟩ := small one K
  have short : ‖v‖ ≤ 2*radius C K := by linarith
  have hv := short.trans half
  have box := FoldBox.transfer one cert z.1 live hv (positive L).le test
  have far := FoldGain.restrict cert live z gain hv
    ((mul_le_mul_of_nonneg_left short (by linarith : 0 ≤ C)).trans room) box
  exact fit.not_ge (eq ▸ far)

end
end Max.Hypotheses.PolyMax.Scratch.SignSpread.FoldWall

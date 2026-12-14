import Mhd.Kyp.Hall.Locality.ModeRecoveryMix

/-!
# Recovery of strict homogeneous Hall modes

The sign change on coordinates 1 and 2 reverses the generator. Average
the offset with the negative of its conjugate under this sign change.
The resulting rectangular block automatically satisfies a uniform
Frobenius bound, giving both strict storage inequalities.
-/

namespace Mhd.Kyp.Hall.Model.Cycle
noncomputable section

open Matrix
attribute [local simp] Matrix.cons_val_two Matrix.cons_val_three

namespace Recovery

def block (u p w v : ℝ) : Matrix (Fin 4) (Fin 4) ℝ :=
  !![6/5,u,p,0; u,6/5,0,w; p,0,6/5,v; 0,w,v,6/5]

variable {s l u p w v : ℝ}

private def flip (x : Fin 4 → ℝ) : Fin 4 → ℝ := ![x 0,-x 1,-x 2,x 3]

private theorem reflect {U : Matrix (Fin 4) (Fin 4) ℝ} (hsym : U.IsSymm) (x : Fin 4 → ℝ) :
    modePerformance s l U x + modePerformance s l U (flip x) ≤
      2 * modePerformance s l (block (U 0 1) (U 0 2) (U 1 3) (U 2 3)) x := by
  have he : 2 * modePerformance s l (block (U 0 1) (U 0 2) (U 1 3) (U 2 3)) x =
      modePerformance s l U x + modePerformance s l U (flip x) +
      15/2 * ((U 1 2*x 1 + (U 2 2-6/5)*x 2)^2 + (U 0 3*x 0 + (U 3 3-6/5)*x 3)^2) := by
    simp [modePerformance,block,modeG,flip,mulVec,dotProduct,Fin.sum_univ_four,
      hsym.apply 0 1,hsym.apply 0 2,hsym.apply 0 3,hsym.apply 1 2,hsym.apply 1 3,hsym.apply 2 3]
    ring
  rw [he]
  exact le_add_of_nonneg_right (by positivity)

theorem block_symmetric (u p w v : ℝ) : (block u p w v).IsSymm := by
  ext i j
  fin_cases i <;> fin_cases j <;> rfl

/-- The four diagonal tests bound every retained entry by the
two entries charged at full strength in the penalty. -/
private theorem size (hs : 0 < s) (hu : s ≤ 1) (hl : 0 < l)
    (h : ∀ x, 0 ≤ modePerformance s l (block u p w v) x) :
    u^2+p^2+w^2+v^2 ≤ 4/9 := by
  have h₀ := h ![1,0,0,0]
  have h₁ := h ![0,1,0,0]
  have h₂ := h ![0,0,1,0]
  have h₃ := h ![0,0,0,1]
  norm_num [modePerformance,block,modeG,mulVec,dotProduct,Fin.sum_univ_four] at h₀ h₁ h₂ h₃
  have hp : 1/2 ≤ l*s^2*p := by
    linarith only [h₀,h₁,sq_nonneg p,sq_nonneg w]
  have hp' : l*s^2*p ≤ 7/10 := by linarith only [h₂,h₃,sq_nonneg v]
  have hls := mul_pos hl hs
  have hsp : 0 < s*p := pos_of_mul_pos_right
    (show 0 < l*s*(s*p) by linarith only [hp]) hls.le
  have hp₀ := pos_of_mul_pos_right hsp hs.le
  have hsp' := mul_le_of_le_one_left hp₀.le hu
  have hu' : 0 ≤ u ∧ u ≤ 7/10*p := by
    constructor
    · apply nonneg_of_mul_nonneg_right _ hls
      linarith only [h₁,sq_nonneg w]
    · apply le_trans _ (mul_le_mul_of_nonneg_left hsp' (show (0:ℝ) ≤ 7/10 by norm_num))
      apply (mul_le_mul_iff_right₀ hls).mp
      linarith only [h₀,hp',sq_nonneg p]
  have hv : 0 ≤ -v ∧ -v ≤ 7/10*p := by
    constructor
    · apply nonneg_of_mul_nonneg_right _ hls
      linarith only [h₂,hp,sq_nonneg v]
    · apply le_trans _ (mul_le_mul_of_nonneg_left hsp' (show (0:ℝ) ≤ 7/10 by norm_num))
      apply (mul_le_mul_iff_right₀ hls).mp
      linarith only [h₃,hp,sq_nonneg v]
  linarith only [h₀,h₁,hp',pow_le_pow_left₀ hu'.1 hu'.2 2,pow_le_pow_left₀ hv.1 hv.2 2,
    sq_nonneg w,sq_nonneg p]

private theorem bounds (h : u^2+p^2+w^2+v^2 ≤ 4/9) (x : Fin 4 → ℝ) (hx : x ≠ 0) :
    (1/2:ℝ) * (x ⬝ᵥ x) < x ⬝ᵥ (block u p w v *ᵥ x) ∧
    x ⬝ᵥ (block u p w v *ᵥ x) < 2 * (x ⬝ᵥ x) := by
  have hn : 0 < x ⬝ᵥ x := by
    obtain ⟨i,hi⟩ := Function.ne_iff.mp hx
    exact Finset.sum_pos' (fun j _ => mul_self_nonneg (x j))
      ⟨i,Finset.mem_univ i,mul_self_pos.mpr hi⟩
  let a := u*x 1 + p*x 2
  let b := w*x 1 + v*x 2
  have hc : a^2 + b^2 ≤ 4/9 * ((x 1)^2 + (x 2)^2) := by
    unfold a b
    linarith only [mul_le_mul_of_nonneg_right h (add_nonneg (sq_nonneg (x 1)) (sq_nonneg (x 2))),
      sq_nonneg (p*x 1-u*x 2),sq_nonneg (v*x 1-w*x 2)]
  have he : x ⬝ᵥ (block u p w v *ᵥ x) = 6/5 * (x ⬝ᵥ x) + 2 * (x 0*a+x 3*b) := by
    simp [a,b,block,mulVec,dotProduct,Fin.sum_univ_four]
    ring
  rw [he]
  rw [dotProduct,Fin.sum_univ_four] at hn ⊢
  constructor
  · linarith only [hn,hc,sq_nonneg (2/3*x 0+a),sq_nonneg (2/3*x 3+b)]
  · linarith only [hn,hc,sq_nonneg (2/3*x 0-a),sq_nonneg (2/3*x 3-b)]

theorem project {U : Matrix (Fin 4) (Fin 4) ℝ} (hsym : U.IsSymm)
    (h : ∀ x, 0 ≤ modePerformance s l U x) (x : Fin 4 → ℝ) :
    0 ≤ modePerformance s l (block (U 0 1) (U 0 2) (U 1 3) (U 2 3)) x :=
  nonneg_of_mul_nonneg_right ((add_nonneg (h x) (h (flip x))).trans (reflect hsym x))
    (show (0:ℝ) < 2 by norm_num)

end Recovery

/-- Symmetrization retains weak performance and forces the open
storage window, including at a limiting feasible rate. -/
theorem bounded_mode {s l : ℝ} (hs : 0 < s) (hu : s ≤ 1) (hl : 0 < l)
    {U : Matrix (Fin 4) (Fin 4) ℝ} (hsym : U.IsSymm)
    (h : ∀ x, 0 ≤ modePerformance s l U x) :
    ∃ V : Matrix (Fin 4) (Fin 4) ℝ, V.IsSymm ∧
      (∀ x : Fin 4 → ℝ, x ≠ 0 → (1/2:ℝ)*(x ⬝ᵥ x) < x ⬝ᵥ (V *ᵥ x) ∧
        x ⬝ᵥ (V *ᵥ x) < 2*(x ⬝ᵥ x)) ∧ ∀ x, 0 ≤ modePerformance s l V x := by
  have he := Recovery.project hsym h
  exact ⟨_,Recovery.block_symmetric _ _ _ _,
    Recovery.bounds (Recovery.size hs hu hl he),he⟩

/-- For a single frequency a weak symmetric realization, with no size
assumption, implies an admissible strict one at every larger rate. -/
theorem recover_mode {s l L : ℝ} (hs : 0 < s) (hu : s ≤ 1) (hl : 0 < l) (hL : l < L)
    {U : Matrix (Fin 4) (Fin 4) ℝ} (hsym : U.IsSymm)
    (h : ∀ x, 0 ≤ modePerformance s l U x) : ∃ V, ModeTrial s L V := by
  obtain ⟨W,hw,hstrict⟩ := Recovery.strict_of_weak hs hu hl hL hsym h
  have hw' (x) : 0 ≤ modePerformance s L W x := by
    by_cases hx : x = 0
    · simp [hx,modePerformance]
    exact (hstrict x hx).le
  have he := Recovery.project hw hw'
  refine ⟨_,Recovery.block_symmetric _ _ _ _,
    Recovery.bounds (Recovery.size hs hu (hl.trans hL) he),?_⟩
  intro x hx
  apply pos_of_mul_pos_right _ (show (0:ℝ) ≤ 2 by norm_num)
  exact lt_of_lt_of_le (add_pos_of_pos_of_nonneg (hstrict x hx) (hw' _)) (Recovery.reflect hw x)

end
end Mhd.Kyp.Hall.Model.Cycle

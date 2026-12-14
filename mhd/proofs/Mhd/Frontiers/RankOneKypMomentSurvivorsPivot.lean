import Mhd.Frontiers.RankOneKypMomentSplit

/-! Pivot transport preserves the mixed test only where required. -/

namespace Mhd.RankOneKypMomentRigidity.Moments

open Matrix
open scoped RealInnerProductSpace MatrixOrder Kronecker

noncomputable section

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable {s : Moments E} {L N : Pencil E} {β γ r t : ℝ}

private def average (s : Moments E) (L : Pencil E) : Pencil ℝ := Matrix.of fun i j => s.mean (L i j)

private theorem average_psd (hb : 0 < β) (hp : L 2 2 = β • s.one)
    (h : (tensor L L).PosSemidef) : (average s L).PosSemidef := by
  let f := fun i : Fin 3 => (i, (2 : Fin 3))
  have he : average s L = β⁻¹ • (tensor L L).submatrix f f := by
    ext i j
    simp only [average, mean, of_apply, Matrix.smul_apply, smul_eq_mul, submatrix_apply, tensor, f,
      hp, real_inner_smul_right, inv_mul_cancel_left₀ hb.ne']
  rw [he]
  exact (h.submatrix f).smul (by positivity)

private def raiseBy (s : Moments E) (L : Pencil E) (D : Pencil ℝ) :=
  Matrix.of fun i j => L i j + D i j • s.one

private theorem raise_tensor {D : Pencil ℝ} (hd : D.PosSemidef)
    (hl : (average s L).PosSemidef) (hn : (average s N).PosSemidef)
    (h : (tensor L N).PosSemidef) :
    (tensor (raiseBy s L D) (raiseBy s N D)).PosSemidef := by
  have he : tensor (raiseBy s L D) (raiseBy s N D) =
      tensor L N + average s L ⊗ₖ D + D ⊗ₖ average s N + D ⊗ₖ D := by
    ext i j
    simp only [raiseBy, tensor, average, mean, of_apply, Matrix.add_apply, kroneckerMap_apply,
      inner_add_left, inner_add_right, real_inner_smul_left, real_inner_smul_right,
      s.unit, real_inner_comm (N i.2 j.2) s.one]
    ring
  rw [he]
  exact ((h.add (hl.kronecker hd)).add (hd.kronecker hn)).add (hd.kronecker hd)

private theorem raise_weighted {D : Pencil ℝ} (hd : D.PosSemidef) (hb : 0 < β)
    (hp : L 2 2 = β • s.one) (h : (withY s L).PosSemidef) :
    (withY s (raiseBy s L D)).PosSemidef := by
  have hy := h.diag_nonneg (i := 2)
  change 0 ≤ ⟪s.Y,L 2 2⟫ at hy
  rw [hp, real_inner_smul_right] at hy
  have he : withY s (raiseBy s L D) = withY s L + (s.mean s.Y) • D := by
    ext i j
    simp only [withY, raiseBy, mean, of_apply, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul,
      inner_add_right, real_inner_smul_right, mul_comm]
  rw [he]
  exact h.add (hd.smul (nonneg_of_mul_nonneg_right hy hb))

private theorem raise_endpoint (hb : 0 < β) (hγ : β ≤ γ)
    (h₁₄ : (tensor (s.L14 β r) (s.L14 β r)).PosSemidef)
    (h₂₃ : (tensor (s.L23 β r t) (s.L23 β r t)).PosSemidef)
    (hl : (withY s (s.L14 β r)).PosSemidef)
    (hr : (withY s (s.L23 β r t)).PosSemidef) :
    (tensor (s.L14 γ r) (s.L14 γ r)).PosSemidef ∧
    (tensor (s.L23 γ r t) (s.L23 γ r t)).PosSemidef ∧
    (withY s (s.L14 γ r)).PosSemidef ∧ (withY s (s.L23 γ r t)).PosSemidef ∧
    ((tensor (s.L14 β r) (s.L23 β r t)).PosSemidef →
      (tensor (s.L14 γ r) (s.L23 γ r t)).PosSemidef) := by
  let D : Pencil ℝ := diagonal ![0,0,γ-β]
  have hd : D.PosSemidef := by
    apply PosSemidef.diagonal
    intro i
    fin_cases i <;> simp [cons_val_two, hγ]
  have h₁ : s.L14 γ r = raiseBy s (s.L14 β r) D := by
    ext i j : 1
    fin_cases i <;> fin_cases j <;>
      simp [L14, block, raiseBy, D, diagonal_apply, cons_val_two, sub_smul]
  have h₂ : s.L23 γ r t = raiseBy s (s.L23 β r t) D := by
    ext i j : 1
    fin_cases i <;> fin_cases j <;>
      simp [L23, block, raiseBy, D, diagonal_apply, cons_val_two, sub_smul]
  have hL := average_psd (s := s) (L := s.L14 β r) hb rfl h₁₄
  have hR := average_psd (s := s) (L := s.L23 β r t) hb rfl h₂₃
  rw [h₁, h₂]
  exact ⟨raise_tensor hd hL hL h₁₄, raise_tensor hd hR hR h₂₃,
    raise_weighted hd hb rfl hl, raise_weighted hd hb rfl hr, raise_tensor hd hL hR⟩

theorem Tests.raise_pivot (h : s.Tests β r t) (hb : 0 < β) (hγ : β ≤ γ)
    (hl : (withY s (s.L14 β r)).PosSemidef)
    (hr : (withY s (s.L23 β r t)).PosSemidef) :
    s.Tests γ r t ∧ (withY s (s.L14 γ r)).PosSemidef ∧
      (withY s (s.L23 γ r t)).PosSemidef := by
  obtain ⟨l,r,y,z,m⟩ := raise_endpoint hb hγ h.left h.right hl hr
  exact ⟨⟨l, m h.mixed, r⟩, y, z⟩

theorem Nine.raise_pivot (h : s.Nine β r t) (hb : 0 < β) (hγ : β ≤ γ) : s.Nine γ r t := by
  obtain ⟨lo,y,z⟩ := h.lower.raise_pivot hb hγ h.y14 h.y23
  obtain ⟨l,r',u,v,_⟩ := raise_endpoint hb hγ h.upper14 h.upper23 h.y14u h.y23u
  exact ⟨lo, l, r', y, z, u, v, h.first, h.second⟩

end
end Mhd.RankOneKypMomentRigidity.Moments

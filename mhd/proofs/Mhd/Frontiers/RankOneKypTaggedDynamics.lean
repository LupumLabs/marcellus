import Mhd.Frontiers.RankOneKypTaggedSingle

/-! The real two-column representation of the harmonic equation, including ν = 0. -/

namespace Mhd.RankOneKypTagged.Single

open Matrix RankOneKypTraceGap

noncomputable section

abbrev Rows := Matrix (Fin 3) (Fin 2) ℝ

/-- Assemble the original state and input rows in physical order. Each pair of
columns is read as the real and imaginary parts of one complex amplitude. -/
def states (X Y : Rows) : Matrix (Fin 4) (Fin 2) ℝ :=
  Matrix.of ![X 0, Y 0, Y 1, X 1]

def injected (X Y : Rows) : Matrix (Fin 4) (Fin 2) ℝ :=
  Matrix.of ![0, 0, X 2, Y 2]

def Dynamics (a b ν : ℝ) (X Y : Rows) : Prop :=
  ν • (states X Y * J) = skew a b * states X Y + injected X Y

def split (X Y : Rows) (T : Mat2) : Tag := ⟨X*T*Xᵀ, Y*T*Yᵀ⟩

theorem split_psd (X Y : Rows) {T : Mat2} (ht : T.PosSemidef) : (split X Y T).PSD := by
  simpa only [split, Tag.PSD, conjTranspose_eq_transpose_of_trivial] using
    And.intro (ht.mul_mul_conjTranspose_same X) (ht.mul_mul_conjTranspose_same Y)

theorem dynamics (a b ν : ℝ) (F : Mat2) :
    Dynamics a b ν (evenRows a b ν * F) (oddRows a b ν * F * J) := by
  unfold Dynamics
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp only [states, injected, skew, J, evenRows, oddRows, Matrix.smul_apply, Matrix.mul_apply,
      Matrix.add_apply, Fin.sum_univ_two, Fin.sum_univ_four, of_apply] <;>
    simp [cons_val_two, cons_val_three, Matrix.mul_apply, vecMul, dotProduct, Fin.sum_univ_two] <;>
    ring

variable {a b ν : ℝ} {X Y : Rows}

/-- Recover λ from x₂, so no division by ν or a²-ν² is necessary. -/
theorem dynamics_iff (ha : a ≠ 0) :
    Dynamics a b ν X Y ↔ ∃ F : Mat2, X = evenRows a b ν * F ∧ Y = oddRows a b ν * F * J := by
  refine ⟨fun h => ?_, ?_⟩
  · have e (i : Fin 4) (j : Fin 2) :=
      congrArg (fun M : Matrix (Fin 4) (Fin 2) ℝ => M i j) h
    have h₁ := e 0 0
    have h₂ := e 0 1
    have h₃ := e 1 0
    have h₄ := e 1 1
    have h₅ := e 2 0
    have h₆ := e 2 1
    have h₇ := e 3 0
    have h₈ := e 3 1
    simp only [states, injected, skew, J, Matrix.smul_apply, Matrix.mul_apply,
      Matrix.add_apply, Fin.sum_univ_two, Fin.sum_univ_four, of_apply]
      at h₁ h₂ h₃ h₄ h₅ h₆ h₇ h₈
    simp [cons_val_two, cons_val_three] at h₁ h₂ h₃ h₄ h₅ h₆ h₇ h₈
    have ex : X 0 0 = ν * Y 0 1 / a := by rw [eq_div_iff ha]; linarith only [h₃]
    have ex' : X 0 1 = -ν * Y 0 0 / a := by rw [eq_div_iff ha]; linarith only [h₄]
    have ey : Y 1 0 = a*Y 0 0 + ν*X 0 1 := by linarith only [h₁]
    have ey' : Y 1 1 = a*Y 0 1 - ν*X 0 0 := by linarith only [h₂]
    have eu : X 2 0 = -ν*Y 1 1-X 0 0-b*X 1 0 := by linarith only [h₅]
    have eu' : X 2 1 = ν*Y 1 0-X 0 1-b*X 1 1 := by linarith only [h₆]
    have ev : Y 2 0 = -ν*X 1 1+b*Y 1 0 := by linarith only [h₇]
    have ev' : Y 2 1 = ν*X 1 0+b*Y 1 1 := by linarith only [h₈]
    refine ⟨!![Y 0 1/a, -Y 0 0/a; X 1 0, X 1 1], ?_, ?_⟩ <;>
      ext i j <;> fin_cases i <;> fin_cases j <;>
      simp only [Matrix.mul_apply, Fin.sum_univ_two] <;>
      simp [evenRows, oddRows, J, cons_val_two, ex, ex', ey, ey', eu, eu', ev, ev'] <;>
      field_simp <;> ring
  · rintro ⟨F, rfl, rfl⟩
    exact dynamics _ _ _ _

theorem split_balanced (ha : a ≠ 0) (h : Dynamics a b ν X Y) (T : Mat2) :
    (split X Y (1-T) + split X Y T).Balanced a b := by
  obtain ⟨F, rfl, rfl⟩ := (dynamics_iff ha).mp h
  have hs : ∀ U : Rows, U*(1-T)*Uᵀ + U*T*Uᵀ = U*Uᵀ := by
    intro U
    rw [← Matrix.add_mul, ← Matrix.mul_add, sub_add_cancel, Matrix.mul_one]
  constructor <;>
    simp only [Tag.dx, Tag.dz, Tag.dw, Tag.dy, Tag.add_A, Tag.add_B, split, hs, Matrix.mul_apply,
      transpose_apply, Fin.sum_univ_two] <;>
    simp [evenRows, oddRows, J, cons_val_two] <;> ring

end
end Mhd.RankOneKypTagged.Single

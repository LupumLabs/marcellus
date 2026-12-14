import Mhd.Frontiers.RankOneKypTaggedModes

/-! Joint testing of all complex amplitudes and real contractions at one frequency. -/

namespace Mhd.RankOneKypTagged.Single

open Matrix
open scoped MatrixOrder

noncomputable section

/-- The two columns of F are the real and imaginary parts of (λ,h).
Multiplication by i on the odd rows is right multiplication by J. -/
def J : Mat2 := !![0, 1; -1, 0]

def rotate (T : Mat2) : Mat2 := J * T * Jᵀ

def evenRows (a b ν : ℝ) : Matrix (Fin 3) (Fin 2) ℝ :=
  !![ν, 0; 0, 1; -ν*(a^2-ν^2+1), -b]

def oddRows (a b ν : ℝ) : Matrix (Fin 3) (Fin 2) ℝ :=
  !![a, 0; a^2-ν^2, 0; b*(a^2-ν^2), ν]

def weight (α r : ℝ) : Mat3 := diagonal ![-1/r, (7/5)/r, α*r]

def evenForm (a b ν α r : ℝ) : Mat2 :=
  (evenRows a b ν)ᵀ * weight α r * evenRows a b ν

def oddForm (a b ν α r : ℝ) : Mat2 :=
  (oddRows a b ν)ᵀ * weight α r * oddRows a b ν

def pair (M F T : Mat2) := trace (M * (F * T * Fᵀ))

/-- The split cost, with the odd-row allocation expressed in amplitude coordinates. -/
def cost (a b ν α ρ : ℝ) (F T : Mat2) :=
  pair (evenForm a b ν α 1) F (1-T) + pair (evenForm a b ν α ρ) F T +
    pair (oddForm a b ν α 1) F (1-rotate T) + pair (oddForm a b ν α ρ) F (rotate T)

/-- Pullback of the allocated pair of three-dimensional covariances. -/
def tag (a b ν : ℝ) (F T : Mat2) : Tag :=
  let X := evenRows a b ν * F
  let Y := oddRows a b ν * F * J
  ⟨X*T*Xᵀ, Y*T*Yᵀ⟩

private theorem rotate_compl (T : Mat2) : rotate (1-T) = 1-rotate T := by
  have h : J * Jᵀ = 1 := by
    ext i j
    fin_cases i <;> fin_cases j <;> norm_num [J, Matrix.mul_apply, Fin.sum_univ_two, one_apply]
  simp only [rotate, Matrix.mul_sub, Matrix.mul_one, Matrix.sub_mul, h]

private theorem state_input (A B : Mat3) (α r : ℝ) :
    (Tag.mk A B).supply α r = trace (weight α r * A) + trace (weight α r * B) := by
  simp [Tag.supply, Tag.state, Tag.input, weight, trace, diagonal_mul, Fin.sum_univ_three,
    cons_val_two]
  ring

private theorem tag_supply (a b ν α r : ℝ) (F T : Mat2) :
    (tag a b ν F T).supply α r =
      pair (evenForm a b ν α r) F T + pair (oddForm a b ν α r) F (rotate T) := by
  dsimp only [tag]
  rw [state_input]
  simp only [pair, evenForm, oddForm, rotate, transpose_mul, Matrix.mul_assoc]
  conv_rhs =>
    lhs
    rw [trace_mul_comm]
  conv_rhs =>
    rhs
    rw [trace_mul_comm]
  simp only [Matrix.mul_assoc]

theorem cost_eq_objective (a b ν α ρ : ℝ) (F T : Mat2) :
    cost a b ν α ρ F T = objective (tag a b ν F (1-T)) (tag a b ν F T) α ρ := by
  rw [objective, tag_supply, tag_supply, rotate_compl, cost]
  ring

private theorem pairing_bound {M W : Mat2} {ε : ℝ} (F : Mat2)
    (hm : (M - ε • 1).PosSemidef) (hw : W.PosSemidef) :
    ε * pair 1 F W ≤ pair M F W := by
  have h : (F*W*Fᵀ).PosSemidef := by
    simpa only [conjTranspose_eq_transpose_of_trivial] using hw.mul_mul_conjTranspose_same F
  have hg : 0 ≤ trace ((M - ε • 1) * (F*W*Fᵀ)) := by
    obtain ⟨R, hR⟩ := CStarAlgebra.nonneg_iff_eq_star_mul_self.mp hm.nonneg
    rw [hR, trace_mul_cycle, trace_mul_cycle]
    exact (h.mul_mul_conjTranspose_same R).trace_nonneg
  simp only [Matrix.sub_mul, Matrix.smul_mul, trace_sub, trace_smul, smul_eq_mul] at hg
  exact sub_nonneg.mp hg

private theorem rotate_contraction {T : Mat2} (ht : Contraction T) : Contraction (rotate T) := by
  have h (A : Mat2) (ha : A.PosSemidef) : (rotate A).PosSemidef := by
    simpa only [rotate, conjTranspose_eq_transpose_of_trivial] using ha.mul_mul_conjTranspose_same J
  exact ⟨h T ht.1, by rw [← rotate_compl]; exact h _ ht.2⟩

/-- No choice of eigenbasis is required. The quadrature rotation sends T to
tr(T)I - T, so the two marginal allocations admit a common PSD refinement. -/
private theorem commute_rotate {T : Mat2} (ht : Contraction T) : Commute T (rotate T) := by
  have hs := isHermitian_iff_isSymm.mp ht.1.isHermitian
  have he : rotate T = T.trace • 1 - T := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [rotate, J, trace, Matrix.mul_apply, one_apply, vecMul, dotProduct,
        Fin.sum_univ_two, hs.apply 0 1]
  rw [he]
  exact ((Commute.one_right T).smul_right _).sub_right (.refl _)

private theorem four_bounds (A B C D F T : Mat2) (ε : ℝ) (ht : Contraction T)
    (hac : (A + C - ε • 1).PosSemidef) (had : (A + D - ε • 1).PosSemidef)
    (hbc : (B + C - ε • 1).PosSemidef) (hbd : (B + D - ε • 1).PosSemidef) :
    ε * pair 1 F 1 ≤ pair A F (1-T) + pair B F T +
      pair C F (1-rotate T) + pair D F (rotate T) := by
  have hs := rotate_contraction ht
  have h := commute_rotate ht
  have k := (Commute.one_left (rotate T)).sub_left h
  have h₁ := pairing_bound F hac
    (((Commute.one_right (1-T)).sub_right k).mul_nonneg ht.2.nonneg hs.2.nonneg).posSemidef
  have h₂ := pairing_bound F had (k.mul_nonneg ht.2.nonneg hs.1.nonneg).posSemidef
  have h₃ := pairing_bound F hbc
    (((Commute.one_right T).sub_right h).mul_nonneg ht.1.nonneg hs.2.nonneg).posSemidef
  have h₄ := pairing_bound F hbd (h.mul_nonneg ht.1.nonneg hs.1.nonneg).posSemidef
  simp only [pair, Matrix.mul_sub, Matrix.sub_mul, Matrix.add_mul, Matrix.one_mul, Matrix.mul_one,
    trace_sub, trace_add] at h₁ h₂ h₃ h₄ ⊢
  linarith only [h₁, h₂, h₃, h₄]

/-- Uniform lower bound for every complex amplitude and every real PSD split. -/
theorem cost_lower {a b ν α ρ ε : ℝ} (F : Mat2) {T : Mat2} (ht : Contraction T)
    (h : ∀ r l : ℝ, (r = 1 ∨ r = ρ) → (l = 1 ∨ l = ρ) →
      (evenForm a b ν α r + oddForm a b ν α l - ε • 1).PosSemidef) :
    ε * trace (F * Fᵀ) ≤ cost a b ν α ρ F T := by
  simpa only [cost, pair, Matrix.one_mul, Matrix.mul_one] using
    four_bounds _ _ _ _ F T ε ht (h 1 1 (.inl rfl) (.inl rfl)) (h 1 ρ (.inl rfl) (.inr rfl))
      (h ρ 1 (.inr rfl) (.inl rfl)) (h ρ ρ (.inr rfl) (.inr rfl))

/-- The three scalar entries of the amplitude form with even tag r and odd tag l. -/
def top (a b ν α r l : ℝ) :=
  let d := a^2 - ν^2
  ((7/5)*d^2-a^2)/l - ν^2/r + α*(r*ν^2*(d+1)^2 + l*b^2*d^2)

def bottom (b ν α r l : ℝ) := (7/5)/r + α*(r*b^2 + l*ν^2)
def off (a b ν α r l : ℝ) :=
  let d := a^2 - ν^2
  α*b*ν*(r*(d+1)+l*d)

def determinant (a b ν α r l ε : ℝ) :=
  (top a b ν α r l - ε) * (bottom b ν α r l - ε) - (off a b ν α r l)^2

theorem form_eq (a b ν α r l ε : ℝ) :
    evenForm a b ν α r + oddForm a b ν α l - ε • 1 =
      !![top a b ν α r l - ε, off a b ν α r l; off a b ν α r l, bottom b ν α r l - ε] := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp only [evenForm, oddForm, Matrix.sub_apply, Matrix.add_apply, Matrix.mul_apply,
      Fin.sum_univ_three, transpose_apply] <;>
    simp [weight, evenRows, oddRows, top, bottom, off, one_apply, cons_val_two] <;> ring

theorem form_psd {a b ν α r l ε : ℝ} (hb : 0 < bottom b ν α r l - ε)
    (hd : 0 ≤ determinant a b ν α r l ε) :
    (evenForm a b ν α r + oddForm a b ν α l - ε • 1).PosSemidef := by
  rw [form_eq]
  apply PosSemidef.of_dotProduct_mulVec_nonneg
  · apply isHermitian_iff_isSymm.mpr
    ext i j
    fin_cases i <;> fin_cases j <;> rfl
  intro v
  simp [star_trivial, dotProduct, mulVec, Fin.sum_univ_two]
  apply nonneg_of_mul_nonneg_right _ hb
  unfold determinant at hd
  linarith only [mul_nonneg hd (sq_nonneg (v 0)),
    sq_nonneg (off a b ν α r l * v 0 + (bottom b ν α r l - ε) * v 1)]

end
end Mhd.RankOneKypTagged.Single

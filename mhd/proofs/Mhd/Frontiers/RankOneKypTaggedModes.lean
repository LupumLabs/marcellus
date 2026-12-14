import Mhd.Frontiers.RankOneKypTagged

/-! Balanced harmonics and shared allocation across two frequencies. -/

namespace Mhd.RankOneKypTagged

open Matrix RankOneKypRecoveryArcs

noncomputable section

abbrev Vec3 := Fin 3 → ℝ
abbrev Mat2 := Matrix (Fin 2) (Fin 2) ℝ

/-- Real and imaginary columns in their respective parity coordinates. -/
structure Mode where
  even : Vec3
  odd : Vec3

def harmonic (a b ν l h : ℝ) : Mode :=
  let d := a^2 - ν^2
  ⟨![ν*l, h, -ν*(d+1)*l-b*h], ![a*l, d*l, ν*h+b*d*l]⟩

def Mode.cov (m : Mode) : Tag :=
  ⟨vecMulVec m.even m.even, vecMulVec m.odd m.odd⟩

theorem harmonic_balanced (a b ν l h : ℝ) :
    (harmonic a b ν l h).cov.Balanced a b := by
  constructor <;> simp [Tag.dx, Tag.dz, Tag.dw, Tag.dy, Mode.cov, harmonic,
    cons_val_two] <;> ring

def Contraction (T : Mat2) := T.PosSemidef ∧ (1 - T).PosSemidef

/-- Each parity may mix columns across the two modes. -/
def columns (v w : Vec3) : Matrix (Fin 3) (Fin 2) ℝ := Matrix.of fun i => ![v i, w i]

def allocate (m n : Mode) (E O : Mat2) : Tag :=
  let X := columns m.even n.even
  let Y := columns m.odd n.odd
  ⟨X * E * Xᵀ, Y * O * Yᵀ⟩

theorem allocate_psd (m n : Mode) {E O : Mat2} (he : E.PosSemidef) (ho : O.PosSemidef) :
    (allocate m n E O).PSD := by
  simpa only [Tag.PSD, allocate, conjTranspose_eq_transpose_of_trivial] using
    And.intro (he.mul_mul_conjTranspose_same (columns m.even n.even))
      (ho.mul_mul_conjTranspose_same (columns m.odd n.odd))

private theorem complement_add (v w : Vec3) (T : Mat2) :
    columns v w * (1-T) * (columns v w)ᵀ + columns v w * T * (columns v w)ᵀ =
      vecMulVec v v + vecMulVec w w := by
  rw [← Matrix.add_mul, ← Matrix.mul_add, sub_add_cancel, Matrix.mul_one]
  ext i j
  simp [Matrix.mul_apply, columns, Fin.sum_univ_two, vecMulVec_apply]

theorem allocate_add (m n : Mode) (E O : Mat2) :
    allocate m n (1-E) (1-O) + allocate m n E O = m.cov + n.cov := by
  change Tag.mk _ _ = Tag.mk _ _
  exact congrArg₂ Tag.mk (complement_add _ _ E) (complement_add _ _ O)

/-- No rank, distinct-frequency or positive-frequency hypothesis is needed. -/
theorem allocate_excludes {m n : Mode} {a b W ρ : ℝ} {E O : Mat2}
    (hm : m.cov.Balanced a b) (hn : n.cov.Balanced a b)
    (he : Contraction E) (ho : Contraction O)
    (hc : objective (allocate m n (1-E) (1-O)) (allocate m n E O) (16*W^2/15) ρ < 0) :
    ¬ ∃ U, TerminalFeasible U a b W ρ := by
  apply excludes_terminal (allocate_psd _ _ he.2 ho.2) (allocate_psd _ _ he.1 ho.1) _ hc
  rw [allocate_add]
  exact hm.add hn

/-- Rank-one allocation in a parity plane. -/
def line (x y : ℝ) : Mat2 := (1/13 : ℝ) • vecMulVec ![x, y] ![x, y]

theorem line_projector {x y : ℝ} (h : x^2 + y^2 = 13) :
    Contraction (line x y) ∧ line x y * line x y = line x y := by
  have hp (a b : ℝ) : (line a b).PosSemidef := by
    simpa [line, star_trivial] using
      (posSemidef_vecMulVec_self_star (![a, b] : Fin 2 → ℝ)).smul
        (show 0 ≤ (1/13 : ℝ) by norm_num)
  have hc : 1 - line x y = line (-y) x := by
    ext i j
    fin_cases i <;> fin_cases j <;> norm_num [line, one_apply, vecMulVec_apply] <;> linarith
  refine ⟨⟨hp _ _, hc.symm ▸ hp _ _⟩, ?_⟩
  rw [line, Matrix.smul_mul, Matrix.mul_smul, vecMulVec_mul_vecMulVec]
  have hd : (![(x : ℝ), y] ⬝ᵥ ![x, y]) = 13 := by
    simpa [dotProduct, Fin.sum_univ_two, sq] using h
  rw [hd, vecMulVec_smul, smul_smul, smul_smul]
  norm_num

/-- In mode order these are the allocations along (3,0,-2,0) and (0,2,0,-3). -/
def even13 := line 3 (-2)
def odd13 := line 2 (-3)

theorem even13_projector : Contraction even13 ∧ even13 * even13 = even13 :=
  line_projector (by norm_num)
theorem odd13_projector : Contraction odd13 ∧ odd13 * odd13 = odd13 :=
  line_projector (by norm_num)

def first13 (m n : Mode) := allocate m n (1-even13) (1-odd13)
def second13 (m n : Mode) := allocate m n even13 odd13

theorem split13_add (m n : Mode) : first13 m n + second13 m n = m.cov + n.cov :=
  allocate_add _ _ _ _

private theorem line_diag (v w : Vec3) (x y : ℝ) (i : Fin 3) :
    (columns v w * line x y * (columns v w)ᵀ) i i = (x*v i + y*w i)^2 / 13 := by
  simp [Matrix.mul_apply, Fin.sum_univ_two, columns, line]
  ring

theorem second13_diag (m n : Mode) (i : Fin 3) :
    (second13 m n).A i i = (3*m.even i - 2*n.even i)^2 / 13 ∧
    (second13 m n).B i i = (2*m.odd i - 3*n.odd i)^2 / 13 := by
  simp [second13, allocate, even13, odd13, line_diag, sub_eq_add_neg]

/-- At fixed price, α(1+δ) = 2α(1) / ((1+δ)(2-5δ)). -/
def fixedAlpha (α δ : ℝ) := 2*α / ((1+δ)*(2-5*δ))

def sigma (u v : Tag) (α : ℝ) := 3/2 * α * (u+v).input + α * v.input - v.state
def kappa (u v : Tag) (α : ℝ) := 5 * (α * (u+v).input + v.state)

/-- The full interval sign reduces to an affine numerator when the combined
covariance is an exact contact at the equal-speed price. -/
theorem fixedPrice_identity {u v : Tag} {α δ : ℝ}
    (hc : (u+v).supply α 1 = 0) (hl : 0 ≤ δ) (hh : δ < 2/5) :
    objective u v (fixedAlpha α δ) (1+δ) =
      δ * (2*sigma u v α + kappa u v α*δ) / ((1+δ)*(2-5*δ)) := by
  have hp : 0 < 2 - 5*δ := by linarith
  have hδ : 0 < 1+δ := by positivity
  have hs : u.state + v.state + α*(u+v).input = 0 := by
    simp [Tag.supply, Tag.state] at hc ⊢
    linarith
  simp only [objective, Tag.supply, div_one, mul_one, fixedAlpha, sigma, kappa]
  rw [show u.state = -(v.state + α*(u+v).input) by linarith only [hs]]
  simp only [Tag.input, Tag.add_A, Tag.add_B, Matrix.add_apply]
  rw [eq_div_iff (mul_pos hδ hp).ne']
  have ha := div_mul_cancel₀ (2*α) (mul_pos hδ hp).ne'
  have hb := div_mul_cancel₀ v.state hδ.ne'
  linear_combination (u.A 2 2 + u.B 2 2 + (1+δ)*(v.A 2 2 + v.B 2 2))*ha + (2-5*δ)*hb

theorem fixedPrice_neg {u v : Tag} {α δ : ℝ}
    (hc : (u+v).supply α 1 = 0) (hk : 0 ≤ kappa u v α)
    (hs : 2*sigma u v α + kappa u v α/50 < 0) (hl : 0 < δ) (hh : δ ≤ 1/50) :
    objective u v (fixedAlpha α δ) (1+δ) < 0 := by
  rw [fixedPrice_identity hc hl.le (by linarith)]
  apply div_neg_of_neg_of_pos (mul_neg_of_pos_of_neg hl _) (mul_pos (by positivity) (by linarith))
  linarith only [hs, mul_le_mul_of_nonneg_left hh hk]

end
end Mhd.RankOneKypTagged

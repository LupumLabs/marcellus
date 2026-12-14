import Mhd.Frontiers.RankOneKypTaggedDynamics

/-! A rational instance separating every single harmonic from a coupled pair. -/

namespace Mhd.RankOneKypTagged.Controls

open Matrix Single RankOneKypRecoveryArcs

noncomputable section

def a : ℝ := 56/75
def b : ℝ := 21/29
def W : ℝ := 19/10
def ρ : ℝ := 101/100
def α := 16*W^2/15

def low := harmonic a b (12/25) 1 (-51/100)
def high := harmonic a b (61/50) (3/5) (24/125)
def u := first13 low high
def v := second13 low high

theorem coupled_balanced : (u+v).Balanced a b := by
  rw [u, v, split13_add]
  exact (harmonic_balanced _ _ _ _ _).add (harmonic_balanced _ _ _ _ _)

/-- Imposing separate stationarity on each tag would reject this split. -/
theorem neither_balanced : ¬ u.Balanced a b ∧ ¬ v.Balanced a b := by
  have hv : v.dx a ≠ 0 := by
    norm_num [v, Tag.dx, second13, allocate, even13, odd13, line, columns, low, high, harmonic,
      a, b, Matrix.mul_apply, Fin.sum_univ_two]
  have ht := coupled_balanced.x
  refine ⟨fun h => hv ?_, fun h => hv h.x⟩
  have hu := h.x
  simp [Tag.dx] at ht hu ⊢
  linarith

theorem coupled_value :
    objective u v α ρ = -2368269426585814111 / 545915972900390625000 := by
  have hs : objective u v α ρ = (low.cov + high.cov).supply α 1 -
      v.supply α 1 + v.supply α ρ := by
    rw [← split13_add]
    simp [objective, u, v, Tag.supply, Tag.state, Tag.input]
    ring
  rw [hs]
  simp only [Tag.supply, Tag.state, Tag.input, Tag.add_A, Tag.add_B, Matrix.add_apply, v,
    (second13_diag low high 0).1, (second13_diag low high 0).2,
    (second13_diag low high 1).1, (second13_diag low high 1).2,
    (second13_diag low high 2).1, (second13_diag low high 2).2]
  norm_num [Mode.cov, low, high, harmonic, a, b, W, ρ, α, cons_val_two]

theorem no_common_storage : ¬ ∃ U, TerminalFeasible U a b W ρ := by
  apply excludes_terminal (u := u) (v := v)
    (allocate_psd _ _ even13_projector.1.2 odd13_projector.1.2)
    (allocate_psd _ _ even13_projector.1.1 odd13_projector.1.1) coupled_balanced
  change objective u v α ρ < 0
  rw [coupled_value]
  norm_num

/-- Each shifted quartic is a square plus a positive quadratic in s = ν². -/
private theorem square_bound (s c k j x y z : ℝ) (hc : 0 ≤ c) (hx : 0 < x)
    (hd : y^2 ≤ 4*x*z) :
    0 ≤ c*(s^2+k*s+j)^2 + x*s^2 + y*s + z := by
  have h : 0 ≤ x*s^2 + y*s + z := by
    apply nonneg_of_mul_nonneg_right _ hx
    linarith only [hd, sq_nonneg (2*x*s+y)]
  linarith only [h, mul_nonneg hc (sq_nonneg (s^2+k*s+j))]

private theorem quartic (ν r l : ℝ) (hr : r = 1 ∨ r = ρ) (hl : l = 1 ∨ l = ρ) :
    0 ≤ determinant a b ν α r l (1/10000) := by
  rcases hr with rfl | rfl <;> rcases hl with rfl | rfl <;>
    dsimp [determinant, top, bottom, off, a, b, W, ρ, α]
  · convert square_bound (ν^2) (2085136/140625) (-375613648583/218592720000) (17/50)
      (4138310442769/126150000000000)
      (-83078225261310157/3108168457031250000)
      (5838038421824277277/447576257812500000000)
      (by norm_num) (by norm_num) (by norm_num) using 1
    ring
  · convert square_bound (ν^2) (52649684/3515625) (-9504112542127/5519466180000) (339/1000)
      (496693456188407/47779312500000000)
      (-7709360272419061979/279735161132812500000)
      (354394278744982761413/11189406445312500000000)
      (by norm_num) (by norm_num) (by norm_num) using 1
    ring
  · convert square_bound (ν^2) (52649684/3515625) (-38016453006883/22077864720000) (169/500)
      (1341476507257785521/11467035000000000000)
      (-4413458752009340067473539/85607351361474609375000000)
      (487414595324887124749/25114001132812500000000)
      (by norm_num) (by norm_num) (by norm_num) using 1
    ring
  · convert square_bound (ν^2) (1329404521/87890625) (-961902229254827/557466084180000)
      (169/500) (9211057574841461/141918750000000000)
      (-579277528083188786943971/428036756807373046875000000)
      (1772207632870730890715881/63412852860351562500000000)
      (by norm_num) (by norm_num) (by norm_num) using 1
    ring

/-- The margin is in amplitude parameter norm, with both real and imaginary parts free. -/
theorem single_lower (ν : ℝ) (F : Mat2) {T : Mat2} (ht : Contraction T) :
    (1/10000 : ℝ) * trace (F*Fᵀ) ≤ cost a b ν α ρ F T := by
  apply cost_lower _ ht
  intro r l hr hl
  apply form_psd _ (quartic ν r l hr hl)
  rcases hr with rfl | rfl <;> rcases hl with rfl | rfl <;>
    norm_num [bottom, b, W, α, ρ] <;> linarith only [sq_nonneg ν]

theorem single_pos (ν : ℝ) {F T : Mat2} (hf : F ≠ 0) (ht : Contraction T) :
    0 < objective (tag a b ν F (1-T)) (tag a b ν F T) α ρ := by
  rw [← cost_eq_objective]
  have hp : 0 < trace (F*Fᴴ) :=
    lt_of_le_of_ne (posSemidef_self_mul_conjTranspose F).trace_nonneg
      (Ne.symm (mt trace_mul_conjTranspose_self_eq_zero_iff.mp hf))
  rw [conjTranspose_eq_transpose_of_trivial] at hp
  exact (mul_pos (by norm_num) hp).trans_le (single_lower ν F ht)

/-- Strict separation on actual solutions of the harmonic equation. Any independent
sum pays a positive price as soon as one of its amplitudes is nonzero. -/
theorem single_dynamics_pos {ν : ℝ} {X Y : Rows} {T : Mat2}
    (hd : Dynamics a b ν X Y) (hne : X ≠ 0 ∨ Y ≠ 0) (ht : Contraction T) :
    0 < objective (split X Y (1-T)) (split X Y T) α ρ := by
  obtain ⟨F, rfl, rfl⟩ := (dynamics_iff (by norm_num [a])).mp hd
  have hf : F ≠ 0 := by
    rintro rfl
    simp at hne
  exact single_pos ν hf ht

/-- A fixed-price counterexample to replacing joint allocation by independent
single-harmonic tests, even with unrestricted quadrature contractions. -/
theorem separation :
    (∀ (ν : ℝ) (X Y : Rows) (T : Mat2), Dynamics a b ν X Y → (X ≠ 0 ∨ Y ≠ 0) →
      Contraction T → 0 < objective (split X Y (1-T)) (split X Y T) α ρ) ∧
    u.PSD ∧ v.PSD ∧ (u+v).Balanced a b ∧ objective u v α ρ < 0 ∧
    ¬ ∃ U, TerminalFeasible U a b W ρ := by
  refine ⟨fun _ _ _ _ => single_dynamics_pos,
    allocate_psd _ _ even13_projector.1.2 odd13_projector.1.2,
    allocate_psd _ _ even13_projector.1.1 odd13_projector.1.1,
    coupled_balanced, ?_, no_common_storage⟩
  rw [coupled_value]
  norm_num

end
end Mhd.RankOneKypTagged.Controls

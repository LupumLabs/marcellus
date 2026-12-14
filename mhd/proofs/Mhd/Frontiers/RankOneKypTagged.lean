import Mhd.Frontiers.RankOneKypSparseLift

/-! Four PSD parity blocks with a single balance constraint on their sum. -/

namespace Mhd.RankOneKypTagged

open Matrix RankOneKypSparseLift RankOneKypRecoveryArcs
open scoped MatrixOrder

noncomputable section

abbrev Mat3 := Matrix (Fin 3) (Fin 3) ℝ

/-- The even block uses (x₁,x₄,u₁), the odd block (x₂,x₃,u₂). -/
structure Tag where
  A : Mat3
  B : Mat3

namespace Tag

instance : Add Tag := ⟨fun u v => ⟨u.A + v.A, u.B + v.B⟩⟩

@[simp] theorem add_A (u v : Tag) : (u + v).A = u.A + v.A := rfl
@[simp] theorem add_B (u v : Tag) : (u + v).B = u.B + v.B := rfl

def PSD (u : Tag) : Prop := u.A.PosSemidef ∧ u.B.PosSemidef

def state (u : Tag) : ℝ := -u.A 0 0 + 7/5*u.A 1 1 - u.B 0 0 + 7/5*u.B 1 1
def input (u : Tag) : ℝ := u.A 2 2 + u.B 2 2
def supply (u : Tag) (α r : ℝ) : ℝ := u.state / r + α*r*u.input

def dx (u : Tag) (a : ℝ) := a*u.B 0 0 - u.B 0 1 - a*u.A 0 0
def dz (u : Tag) (a b : ℝ) := a*u.B 0 1 - u.B 1 1 + u.A 0 0 + b*u.A 0 1 + u.A 0 2
def dw (u : Tag) (a b : ℝ) := -b*u.B 0 1 + u.B 0 2 - a*u.A 0 1
def dy (u : Tag) (b : ℝ) := -b*u.B 1 1 + u.B 1 2 + u.A 0 1 + b*u.A 1 1 + u.A 1 2

structure Balanced (u : Tag) (a b : ℝ) : Prop where
  x : u.dx a = 0
  z : u.dz a b = 0
  w : u.dw a b = 0
  y : u.dy b = 0

/-- Pair the balance defect with the four entries of WQ. -/
def drift (u : Tag) (a b : ℝ) (s : ScaledStorage) : ℝ :=
  4 * (s.X*u.dx a + s.Z*u.dz a b + s.V*u.dw a b + s.T*u.dy b)

variable {u v : Tag} {a b : ℝ}

theorem Balanced.add (h : u.Balanced a b) (k : v.Balanced a b) :
    (u + v).Balanced a b := by
  obtain ⟨hx, hz, hw, hy⟩ := h
  obtain ⟨kx, kz, kw, ky⟩ := k
  constructor <;> simp [dx, dz, dw, dy] at * <;> linarith

theorem drift_add (u v : Tag) (a b : ℝ) (s : ScaledStorage) :
    (u + v).drift a b s = u.drift a b s + v.drift a b s := by
  simp [drift, dx, dz, dw, dy]
  ring

theorem Balanced.drift_eq_zero (h : u.Balanced a b) (s : ScaledStorage) :
    u.drift a b s = 0 := by simp [drift, h.x, h.z, h.w, h.y]

end Tag

/-- The unnormalized objective. Strict negativity already rules out the zero tuple. -/
def objective (u v : Tag) (α ρ : ℝ) := u.supply α 1 + v.supply α ρ

private theorem trace_mul_nonneg {X Y : Mat3} (hX : X.PosSemidef) (hY : Y.PosSemidef) :
    0 ≤ trace (X * Y) := by
  obtain ⟨T, rfl⟩ := CStarAlgebra.nonneg_iff_eq_star_mul_self.mp hX.nonneg
  rw [trace_mul_cycle, trace_mul_cycle]
  exact (hY.mul_mul_conjTranspose_same T).trace_nonneg

/-- Undo the input scaling in the sparse affine lift before pairing the tag. -/
private def scale (r : ℝ) : Mat3 := diagonal ![1, 1, 8*r/15]

private theorem pair_block {m : Block} {q : ℝ} {A : Mat3}
    (hm : (m.matrix q).PosSemidef) (hA : A.PosSemidef) (r : ℝ) :
    0 ≤ m.d₁*A 0 0 + 2*m.off*A 0 1 + m.d₂*A 1 1 +
      4*r*(m.u*A 0 2 + m.v*A 1 2) + (16*q/15)*r^2*A 2 2 := by
  have h := trace_mul_nonneg hm (hA.mul_mul_conjTranspose_same (scale r))
  have hs := isHermitian_iff_isSymm.mp hA.isHermitian
  simp only [scale, conjTranspose_eq_transpose_of_trivial, diagonal_transpose, trace, diag_apply,
    Matrix.mul_apply, Fin.sum_univ_three] at h
  simp [Block.matrix, cons_val_two,
    hs.apply 0 1, hs.apply 0 2, hs.apply 1 2] at h
  linarith only [h]

variable {u v : Tag} {a b W ρ r q : ℝ} {s : ScaledStorage}

/-- At a single speed the storage term can have either sign. The normalization
by r leaves the coefficient of every retained entry independent of the speed. -/
theorem supply_add_drift_nonneg (h : s.lifted a b r q) (hr : 0 < r) (hu : u.PSD) :
    0 ≤ u.supply (16*q/15) r + u.drift a b s := by
  have hA := pair_block h.1 hu.1 r
  have hB := pair_block h.2 hu.2 r
  apply nonneg_of_mul_nonneg_right _ hr
  dsimp [Tag.supply, Tag.state, Tag.input, Tag.drift, Tag.dx, Tag.dz, Tag.dw, Tag.dy,
    ScaledStorage.block14, ScaledStorage.block23] at hA hB ⊢
  rw [mul_comm r, add_mul, add_mul, div_mul_cancel₀ _ hr.ne']
  linarith only [hA, hB]

theorem objective_add_drift_nonneg (h : Feasible s a b ρ q) (hu : u.PSD) (hv : v.PSD) :
    0 ≤ objective u v (16*q/15) ρ + (u + v).drift a b s := by
  have hr := zero_lt_one.trans_le h.lower
  rw [objective, Tag.drift_add]
  linarith only [supply_add_drift_nonneg h.first zero_lt_one hu,
    supply_add_drift_nonneg h.second hr hv]

theorem objective_nonneg (h : Feasible s a b ρ q) (hu : u.PSD) (hv : v.PSD)
    (hb : (u + v).Balanced a b) : 0 ≤ objective u v (16*q/15) ρ := by
  simpa only [hb.drift_eq_zero, add_zero] using objective_add_drift_nonneg h hu hv

/-- A strict separator excludes every original common storage, including
singular residuals. Neither endpoint tag has to balance on its own. -/
theorem excludes_terminal (hu : u.PSD) (hv : v.PSD) (hb : (u + v).Balanced a b)
    (hc : objective u v (16*W^2/15) ρ < 0) :
    ¬ ∃ U, TerminalFeasible U a b W ρ := by
  rintro ⟨U, h⟩
  exact hc.not_ge (objective_nonneg (lift_terminal h) hu hv hb)

end
end Mhd.RankOneKypTagged

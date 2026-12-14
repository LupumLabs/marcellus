import Mhd.Frontiers.RankOneKypMomentSplitDual
import Mhd.Frontiers.RankOneKypMomentSurvivors

/-! Positive quadrature for the split residual on normalized Gram data. -/

namespace Mhd.RankOneKypMomentRigidity.Moments

open Matrix
open scoped RealInnerProductSpace MatrixOrder

noncomputable section

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

namespace Quadrature

abbrev Index := Fin 7 × Bool

/-- Seven antipodal pairs, with equal weights. -/
def avg (f : Index → ℝ) := (∑ i : Fin 7, (f (i, true) + f (i, false))) / 14

theorem avg_mono {f g : Index → ℝ} (h : ∀ i, f i ≤ g i) : avg f ≤ avg g :=
  div_le_div_of_nonneg_right (Finset.sum_le_sum fun i _ => add_le_add (h _) (h _)) (by norm_num)

theorem avg_const (a : ℝ) : avg (fun _ => a) = a := by
  simp [avg]
  ring

theorem avg_add (f g : Index → ℝ) :
    avg (fun i => f i + g i) = avg f + avg g := by
  unfold avg
  simp_rw [add_add_add_comm (f _) (g _) (f _) (g _), Finset.sum_add_distrib]
  ring

theorem avg_sub (f g : Index → ℝ) :
    avg (fun i => f i - g i) = avg f - avg g := by
  unfold avg
  simp_rw [sub_add_sub_comm, Finset.sum_sub_distrib]
  ring

theorem avg_mul (c : ℝ) (f : Index → ℝ) :
    avg (fun i => c * f i) = c * avg f := by
  simp only [avg, ← mul_add, ← Finset.mul_sum, mul_div_assoc]

theorem avg_div (f : Index → ℝ) (c : ℝ) :
    avg (fun i => f i / c) = avg f / c := by
  simp only [avg, ← add_div, ← Finset.sum_div]
  ring

theorem avg_neg (f : Index → ℝ) : avg (fun i => -f i) = -avg f := by
  simpa using avg_mul (-1) f

private def perturb (a : ℝ) (v : Fin 7 → ℝ) (i : Index) : ℝ :=
  if i.2 then a + Real.sqrt 7 * v i.1 else a - Real.sqrt 7 * v i.1

private theorem avg_perturb (a b : ℝ) (v w : Fin 7 → ℝ) :
    avg (fun i => ⟪perturb a v i, perturb b w i⟫) = a*b + ∑ i, v i*w i := by
  have he (i : Fin 7) :
      ⟪perturb a v (i,true), perturb b w (i,true)⟫ +
      ⟪perturb a v (i,false), perturb b w (i,false)⟫ = 2*a*b + 14*(v i*w i) := by
    simp [perturb]
    linear_combination 2*v i*w i * Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 7)
  simp only [avg, he, Finset.sum_add_distrib, ← Finset.mul_sum]
  simp
  ring

def row (s : Moments E) : Option (Fin 7) → E
  | none => s.one
  | some i => ![s.X, s.Y, s.Z, s.P, s.B, s.H, s.K] i

private def center (s : Moments E) (i : Option (Fin 7)) :=
  row s i - s.mean (row s i) • s.one

private theorem center_inner (s : Moments E) (i j : Option (Fin 7)) :
    ⟪center s i, center s j⟫ =
      ⟪row s i, row s j⟫ - s.mean (row s i) * s.mean (row s j) := by
  simp only [center, mean, inner_sub_left, inner_sub_right, real_inner_smul_left,
    real_inner_smul_right, s.unit, real_inner_comm s.one (row s j)]
  ring

private theorem center_factor (s : Moments E) :
    ∃ v : Option (Fin 7) → Fin 7 → ℝ, v none = 0 ∧
      ∀ i j, ⟪center s i, center s j⟫ = ∑ k, v i k * v j k := by
  have h := posSemidef_gram ℝ (fun i : Fin 7 => center s (some i))
  obtain ⟨B, hb⟩ := CStarAlgebra.nonneg_iff_eq_star_mul_self.mp h.nonneg
  have hz : center s none = 0 := by simp only [center, row, mean, s.unit, one_smul, sub_self]
  refine ⟨fun i => Option.elim i 0 (fun j k => B k j), rfl, ?_⟩
  rintro (_ | i) (_ | j) <;> simp [hz]
  simpa [Matrix.mul_apply] using congrArg (fun M => M i j) hb

def Matches (s : Moments E) (x : Index → Point ℝ) : Prop :=
  ∀ i j, avg (fun k => ⟪row (pointMass (x k)) i, row (pointMass (x k)) j⟫) =
    ⟪row s i, row s j⟫

/-- Exact first and second moments, with no constraint on the individual samples. -/
theorem exists_points (s : Moments E) : ∃ x : Index → Point ℝ, Matches s x := by
  obtain ⟨v, hv, h⟩ := center_factor s
  let f (k : Index) (i : Fin 7) := perturb (s.mean (row s (some i))) (v (some i)) k
  let p (k : Index) : Point ℝ := ⟨f k 0, f k 1, f k 2, f k 3, f k 4, f k 5, f k 6⟩
  have hp (k : Index) (i : Option (Fin 7)) :
      row (pointMass (p k)) i = perturb (s.mean (row s i)) (v i) k := by
    cases i with
    | none => simp only [row, pointMass, mean, s.unit, perturb, hv, Pi.zero_apply, mul_zero,
        add_zero, sub_zero, ite_self]
    | some i => fin_cases i <;> rfl
  refine ⟨p, fun i j => ?_⟩
  simp only [hp, avg_perturb, ← h, center_inner]
  ring

private theorem one_row (s : Moments E) : s.one = row s none := rfl
private theorem X_row (s : Moments E) : s.X = row s (some 0) := rfl
private theorem Y_row (s : Moments E) : s.Y = row s (some 1) := rfl
private theorem Z_row (s : Moments E) : s.Z = row s (some 2) := rfl
private theorem P_row (s : Moments E) : s.P = row s (some 3) := rfl
private theorem B_row (s : Moments E) : s.B = row s (some 4) := rfl
private theorem H_row (s : Moments E) : s.H = row s (some 5) := rfl
private theorem K_row (s : Moments E) : s.K = row s (some 6) := rfl

variable {s : Moments E} {x : Index → Point ℝ}

theorem Matches.error (h : Matches s x) (p : Point ℝ) :
    avg (fun k => Survivors.error (Survivors.shift (pointMass (x k)) p)) =
      Survivors.error (Survivors.shift s p) := by
  unfold Matches at h
  simp only [Survivors.error, Survivors.shift, inner_sub_left, inner_sub_right,
    real_inner_smul_left, real_inner_smul_right, one_row, X_row, Y_row, Z_row,
    P_row, B_row, H_row, K_row, avg_add, avg_sub, avg_mul, h]

theorem Matches.residual (h : Matches s x) (w : SplitSeed) (β ρ t : ℝ) :
    avg (fun k => (pointMass (x k)).residual w β ρ t) = s.residual w β ρ t := by
  unfold Matches at h
  simp only [Moments.residual, psi, splitSchur, splitY, splitMixed, g₁, g₂, Split.Sym.pair,
    Split.schur, Split.compressedY, Split.plane, compress, L14, L23, block, of_apply,
    cons_val_zero, cons_val_one, cons_val_two, head_cons, tail_cons, inner_add_left,
    inner_add_right, inner_sub_left, inner_sub_right, inner_neg_left, inner_neg_right,
    real_inner_smul_left, real_inner_smul_right, one_row, X_row, Y_row, Z_row,
    P_row, B_row, H_row, K_row, avg_add, avg_sub, avg_mul, avg_div, avg_neg, h]

end Quadrature

open Quadrature

/-- Transfer a global quadratic lower bound to any normalized Gram realization.
The hypothesis must cover all scalar points since the quadrature points need
not obey any of the pencil constraints. -/
theorem lift_lower (s : Moments E) (w : SplitSeed) (p : Point ℝ) (β ρ t L : ℝ)
    (h : ∀ x : Point ℝ, Survivors.error (Survivors.shift (pointMass x) p) / 8 + L ≤
      (pointMass x).residual w β ρ t) :
    Survivors.error (Survivors.shift s p) / 8 + L ≤ s.residual w β ρ t := by
  obtain ⟨x, hm⟩ := exists_points s
  simpa only [avg_add, avg_div, avg_const, hm.error, hm.residual] using
    avg_mono (fun k => h (x k))

end
end Mhd.RankOneKypMomentRigidity.Moments

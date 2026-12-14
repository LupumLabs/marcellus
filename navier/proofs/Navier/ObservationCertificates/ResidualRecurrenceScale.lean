import Navier.ObservationCertificates.ResidualRecurrenceBlock
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.Data.Rat.Floor

/-! Entry admission and existence of the middle solve over an ordered field. In particular
both the explicit scale and the potentials can be chosen rational for rational input. -/

namespace Navier.ObservationCertificates.ResidualRecurrence

open Matrix
open scoped BigOperators

namespace Size

variable {ι F : Type*} [Fintype ι] [Field F] [LinearOrder F] [IsStrictOrderedRing F]

def total (v : ι → F) : F := ∑ i, |v i|

def matrixTotal (M : Matrix ι ι F) : F := ∑ i, total (M i)

theorem total_nonneg (v : ι → F) : 0 ≤ total v := Finset.sum_nonneg fun _ _ => abs_nonneg _

theorem matrixTotal_nonneg (M : Matrix ι ι F) : 0 ≤ matrixTotal M :=
  Finset.sum_nonneg fun i _ => total_nonneg (M i)

theorem coord_le (v : ι → F) (i : ι) : |v i| ≤ total v :=
  Finset.single_le_sum (fun j _ => abs_nonneg (v j)) (Finset.mem_univ i)

theorem row_le (M : Matrix ι ι F) (i : ι) : total (M i) ≤ matrixTotal M :=
  Finset.single_le_sum (fun j _ => total_nonneg (M j)) (Finset.mem_univ i)

theorem dot_le (u v : ι → F) : |u ⬝ᵥ v| ≤ total u * total v := by
  calc
    _ ≤ ∑ i, |u i * v i| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ i, |u i| * total v := Finset.sum_le_sum fun i _ => by
      rw [abs_mul]
      exact mul_le_mul_of_nonneg_left (coord_le v i) (abs_nonneg _)
    _ = _ := (Finset.sum_mul ..).symm

theorem sub_le (u v : ι → F) : total (u-v) ≤ total u + total v := by
  rw [total, total, total, ← Finset.sum_add_distrib]
  exact Finset.sum_le_sum fun i _ => by simpa only [Pi.sub_apply] using abs_sub (u i) (v i)

theorem total_smul (c : F) (v : ι → F) : total (c • v) = |c| * total v := by
  simp only [total, Pi.smul_apply, smul_eq_mul, abs_mul, Finset.mul_sum]

omit [IsStrictOrderedRing F] in
theorem total_neg (v : ι → F) : total (-v) = total v := by simp [total]

theorem vecMul_le (u : ι → F) (M : Matrix ι ι F) : total (u ᵥ* M) ≤ total u * matrixTotal M := by
  calc
    _ ≤ ∑ j, ∑ i, |u i| * |M i j| := by
      refine Finset.sum_le_sum fun j _ => ?_
      change |∑ i, u i * M i j| ≤ _
      simpa only [abs_mul] using Finset.abs_sum_le_sum_abs (fun i => u i * M i j) Finset.univ
    _ = ∑ i, |u i| * total (M i) := by rw [Finset.sum_comm]; simp only [total, Finset.mul_sum]
    _ ≤ ∑ i, |u i| * matrixTotal M := Finset.sum_le_sum fun i _ =>
      mul_le_mul_of_nonneg_left (row_le M i) (abs_nonneg _)
    _ = _ := (Finset.sum_mul ..).symm

theorem mulVec_le (M : Matrix ι ι F) (v : ι → F) : total (M *ᵥ v) ≤ matrixTotal M * total v := by
  rw [matrixTotal, Finset.sum_mul]
  exact Finset.sum_le_sum fun i _ => dot_le (M i) v

variable [DecidableEq ι]

theorem vecMul_N_le (B : Block ι F) (u : ι → F) (nonneg : 0 ≤ B.ε) (small : B.ε ≤ 1) :
    total (u ᵥ* B.N) ≤ total u * (1 + matrixTotal B.M) := by
  rw [Block.N, vecMul_sub, vecMul_one, Block.Z, vecMul_smul]
  calc
    _ ≤ total u + total (B.ε • (u ᵥ* B.M)) := sub_le _ _
    _ = total u + B.ε * total (u ᵥ* B.M) := by rw [total_smul, abs_of_nonneg nonneg]
    _ ≤ total u + total (u ᵥ* B.M) := by gcongr; apply mul_le_of_le_one_left (total_nonneg _) small
    _ ≤ total u + total u * matrixTotal B.M := by gcongr; exact vecMul_le _ _
    _ = _ := by ring

/-- A bound on the report's unscaled blocks follows from the input alone. A larger
majorant, such as the sum of upward-rounded absolute input entries, is also admitted. -/
theorem block_entries (B : Block ι F) (H : F)
    (input : 2 + matrixTotal B.M + total B.x + total B.y ≤ H)
    (nonneg : 0 ≤ B.ε) (small : B.ε ≤ 1) : ∀ i j, |B.T i j| ≤ B.ε * H^3 := by
  have m0 := matrixTotal_nonneg B.M
  have x0 := total_nonneg B.x
  have y0 := total_nonneg B.y
  have H1 : 1 ≤ H := by linarith
  have H0 : 0 ≤ H := by linarith
  have mx : 1 + matrixTotal B.M ≤ H := by linarith
  have xa : total B.x ≤ H := by linarith
  have ya : total B.y ≤ H := by linarith
  have Hcube : H ≤ H^3 := by calc
    H = 1 * 1 * H := by ring
    _ ≤ H * H * H := by gcongr
    _ = _ := by ring
  have beta : total B.beta ≤ total B.x * (1 + matrixTotal B.M) := vecMul_N_le B _ nonneg small
  have p : total B.p ≤ H^3 := by
    rw [Block.p, total_neg]
    calc
      _ ≤ total B.beta * (1 + matrixTotal B.M) := vecMul_N_le B _ nonneg small
      _ ≤ (total B.x * (1 + matrixTotal B.M)) * (1 + matrixTotal B.M) := by gcongr
      _ ≤ H * H * H := by gcongr
      _ = _ := by ring
  have alpha : |B.alpha| ≤ H^3 := by
    rw [Block.alpha, dotProduct_add, dotProduct_mulVec, abs_mul, abs_of_nonneg nonneg]
    calc
      _ ≤ 1 * (|B.x ⬝ᵥ B.y| + |B.beta ⬝ᵥ B.y|) := by
        exact mul_le_mul small (abs_add_le _ _) (abs_nonneg _) zero_le_one
      _ ≤ total B.x * total B.y + total B.beta * total B.y := by
        rw [one_mul]
        exact add_le_add (dot_le _ _) (dot_le _ _)
      _ ≤ total B.x * total B.y + (total B.x * (1 + matrixTotal B.M)) * total B.y := by gcongr
      _ = total B.x * (2 + matrixTotal B.M) * total B.y := by ring
      _ ≤ H * H * H := by gcongr; linarith
      _ = _ := by ring
  have scaled (z : F) (hz : |z| ≤ H^3) : |B.ε*z| ≤ B.ε*H^3 := by
    rw [abs_mul, abs_of_nonneg nonneg]
    exact mul_le_mul_of_nonneg_left hz nonneg
  rintro (i | i | i) (j | j | j)
  all_goals first
    | exact scaled _ ((coord_le B.p _).trans p)
    | exact scaled _ alpha
    | exact scaled _ ((coord_le (B.M _) _).trans ((row_le B.M _).trans ((by linarith : matrixTotal B.M ≤ H).trans Hcube)))
    | exact scaled _ ((coord_le B.y _).trans (ya.trans Hcube))
    | exact (abs_zero.trans_le (mul_nonneg nonneg (pow_nonneg H0 _)))

/-- Smallness of the middle action supplies an exact solve over the base field itself. -/
theorem exists_solve (B : Block ι F) (nonneg : 0 ≤ B.ε) (gain : B.ε * matrixTotal B.M < 1) :
    ∃ g, B.Solves g := by
  have trivial (v : ι → F) (zero : B.N *ᵥ v = 0) : v = 0 := by
    have fixed : v = B.ε • (B.M *ᵥ v) := by
      rwa [Block.N, sub_mulVec, one_mulVec, sub_eq_zero, Block.Z, smul_mulVec] at zero
    have budget : total v ≤ (B.ε * matrixTotal B.M) * total v := by
      calc
        total v = total (B.ε • (B.M *ᵥ v)) := congrArg total fixed
        _ = B.ε * total (B.M *ᵥ v) := by rw [total_smul, abs_of_nonneg nonneg]
        _ ≤ B.ε * (matrixTotal B.M * total v) := mul_le_mul_of_nonneg_left (mulVec_le _ _) nonneg
        _ = _ := by ring
    have vanishes : total v ≤ 0 := by
      by_contra! h
      exact (not_lt_of_ge budget) ((mul_lt_mul_of_pos_right gain h).trans_eq (one_mul _))
    funext i
    exact abs_nonpos_iff.mp ((coord_le v i).trans vanishes)
  have inject : Function.Injective B.N.mulVec := by
    intro a b eq
    exact sub_eq_zero.mp (trivial (a-b) (by rw [mulVec_sub, eq, sub_self]))
  exact (mulVec_surjective_iff_isUnit.mpr (mulVec_injective_iff_isUnit.mp inject)) (B.ε • B.y)

/-- The report's input height, using signed rational ceilings individually. -/
def height (M : Matrix ι ι ℚ) (x y : ι → ℚ) : ℤ :=
  2 + (∑ i, ∑ j, ⌈|M i j|⌉) + (∑ i, ⌈|x i|⌉) + ∑ i, ⌈|y i|⌉

omit [DecidableEq ι] in
theorem height_majorizes (M : Matrix ι ι ℚ) (x y : ι → ℚ) :
    2 + matrixTotal M + total x + total y ≤ (height M x y : ℚ) := by
  simp only [height, matrixTotal, total, Int.cast_add, Int.cast_ofNat, Int.cast_sum]
  gcongr <;> apply Int.le_ceil

/-- The chosen scale is the uniform mass of a doubled block divided by the cube of its input height. -/
def scaledBlock (M : Matrix ι ι F) (x y : ι → F) (H : F) : Block ι F :=
  ⟨M, x, y, (((Fintype.card (Coord ι) : F)⁻¹ / 2) / H^3)⟩

theorem scale_admitted (M : Matrix ι ι F) (x y : ι → F) (H : F)
    (input : 2 + matrixTotal M + total x + total y ≤ H) :
    let B := scaledBlock M x y H
    0 < B.ε ∧ (∀ i j, |B.T i j| ≤ (Fintype.card (Coord ι) : F)⁻¹ / 2) ∧ ∃ g, B.Solves g := by
  let B := scaledBlock M x y H
  let mass : F := (Fintype.card (Coord ι) : F)⁻¹ / 2
  have card : 1 ≤ (Fintype.card (Coord ι) : F) := by
    exact_mod_cast (Fintype.card_pos : 0 < Fintype.card (Coord ι))
  have masspos : 0 < mass := half_pos (inv_pos.mpr (zero_lt_one.trans_le card))
  have massle : mass ≤ 1/2 := by
    exact div_le_div_of_nonneg_right ((inv_le_one₀ (zero_lt_one.trans_le card)).mpr card) (by positivity)
  have hM := matrixTotal_nonneg M
  have hx := total_nonneg x
  have hy := total_nonneg y
  have H1 : 1 ≤ H := by linarith
  have cube : 1 ≤ H^3 := one_le_pow₀ H1
  have ep : 0 < B.ε := div_pos masspos (zero_lt_one.trans_le cube)
  have small : B.ε ≤ 1 := (div_le_self masspos.le cube).trans (by linarith)
  have cancel : B.ε * H^3 = mass := div_mul_cancel₀ _ (zero_lt_one.trans_le cube).ne'
  have Hcube : H ≤ H^3 := by calc
    H = 1 * 1 * H := by ring
    _ ≤ H * H * H := by gcongr
    _ = _ := by ring
  have gain : B.ε * matrixTotal B.M < 1 := by
    calc
      _ ≤ B.ε * H^3 := mul_le_mul_of_nonneg_left ((by linarith : matrixTotal M ≤ H).trans Hcube) ep.le
      _ = mass := cancel
      _ < _ := by linarith
  refine ⟨ep, fun i j => (block_entries B H input ep.le small i j).trans_eq cancel,
    exists_solve B ep.le gain⟩

/-- For every rational matrix input the literal scale, full block entries and exact rational
middle solve meet the reduction premises. -/
theorem rational_scale_admitted (M : Matrix ι ι ℚ) (x y : ι → ℚ) :
    let B := scaledBlock M x y (height M x y : ℚ)
    0 < B.ε ∧ (∀ i j, |B.T i j| ≤ (Fintype.card (Coord ι) : ℚ)⁻¹ / 2) ∧
      ∃ g : ι → ℚ, B.Solves g :=
  scale_admitted M x y _ (height_majorizes M x y)

end Size

end Navier.ObservationCertificates.ResidualRecurrence

/-- info: 'Navier.ObservationCertificates.ResidualRecurrence.Size.rational_scale_admitted'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.ObservationCertificates.ResidualRecurrence.Size.rational_scale_admitted

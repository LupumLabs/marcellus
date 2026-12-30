import Max.Hypotheses.PolyMax.Witness.Test

/-! # Exact interpretation of the rational tests -/

namespace Max.Hypotheses.PolyMax.Witness

open Lift

set_option autoImplicit false
noncomputable section

variable {σ ι : Type*}

def Box.real (B : Box σ ℚ) : Box σ ℝ where
  center := fun i => (B.center i : ℝ)
  radius := B.radius
  left := fun i j => (B.left i j : ℝ)

theorem apart_real (A B : Box σ ℚ) : Apart A.real B.real ↔ Apart A B := by
  simp only [Apart, Box.real]
  apply exists_congr
  intro i
  norm_cast

variable [Fintype ι] [DecidableEq ι]

private theorem cast_probe [Fintype σ] [DecidableEq σ] (x : σ → ℚ) (r : ℚ) (a : σ × Bool)
    (i : σ) : (probe (fun j => (x j : ℝ)) (r : ℝ) a i) = (probe x r a i : ℚ) := by
  simp only [probe, Pi.add_apply, Pi.single_apply]
  split_ifs <;> simp

omit [DecidableEq ι] in
private theorem cast_correction (p : ι → Fin 3 → ℚ) (q : ι → ℚ) (B : Box (Coord ι) ℚ)
    (i : Coord ι) :
    applyRows B.real.left (system (fun j k => (p j k : ℝ)) (fun j => (q j : ℝ)) B.real.center) i =
      (applyRows B.left (system p q B.center) i : ℚ) := by
  simp only [applyRows, Box.real, Rat.cast_sum, Rat.cast_mul]
  apply Finset.sum_congr rfl
  rintro (j | k) _ <;> simp [system]

private theorem cast_defect (p : ι → Fin 3 → ℚ) (q : ι → ℚ) (B : Box (Coord ι) ℚ)
    (a b c d : Coord ι × Bool) (i : Coord ι) :
    defect (fun j k => (p j k : ℝ)) (fun j => (q j : ℝ)) B.real.left
      (probe B.real.center B.real.radius a) (probe B.real.center B.real.radius b)
      (probe B.real.center B.real.radius c) (probe 0 1 d) i =
    (defect p q B.left (probe B.center B.radius a) (probe B.center B.radius b)
      (probe B.center B.radius c) (probe 0 1 d) i : ℚ) := by
  have dir (j : Coord ι) :
      probe (0 : Coord ι → ℝ) 1 d j = (probe (0 : Coord ι → ℚ) 1 d j : ℚ) := by
    simpa using! cast_probe (0 : Coord ι → ℚ) 1 d j
  simp only [defect, applyRows, Box.real, Pi.sub_apply, dir, Rat.cast_sub, Rat.cast_sum, Rat.cast_mul]
  congr 1
  apply Finset.sum_congr rfl
  rintro (j | k) _ <;> simp [polar, cast_probe, dir]

theorem passes_real (p : ι → Fin 3 → ℚ) (q : ι → ℚ) (B : Box (Coord ι) ℚ) :
    Passes (fun i j => (p i j : ℝ)) (fun i => (q i : ℝ)) B.real ↔ Passes p q B := by
  simp only [Passes, cast_correction, cast_defect]
  simp only [Box.real]
  norm_cast

end
end Max.Hypotheses.PolyMax.Witness

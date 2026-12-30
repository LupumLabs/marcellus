import Max.Hypotheses.PolyMax.Scratch.Diagonal.RayPruneReservoirTail
import Max.Hypotheses.PolyMax.Resolution.SplitScale

/-! # A common approximation to the original and shortened physical fields

The slope term is retained exactly at each center. The comparison
therefore controls the signed field difference at all observations
in the specified neighborhood with no factor for either the number of
sources or the largest rescaling of any one retained charge.
-/
namespace Max.Hypotheses.PolyMax.Scratch.Diagonal.RayPruneReservoirField

open Electrostatics Conditioned Resolution.SplitScale
open RayPruneReservoirMoments RayPruneReservoirPoly RayPruneReservoirTail Finset

set_option autoImplicit false
noncomputable section

variable {n N : ℕ} {p : Fin n → Space} {q Q : Fin n → ℝ}
  {x y a : Space} {g η : ℝ}

def approx (x y a : Space) (q : ℝ) (N : ℕ) :=
  (q / dist x a ^ 3 * InvCube.truncation (N+1) (defect x y a)) • (y-a)

def model (p : Fin n → Space) (q : Fin n → ℝ) (x y : Space) (N : ℕ) :=
  ∑ i, approx x y (p i) (q i) N

theorem coordinate (off : ∀ i, x ≠ p i) (q : Fin n → ℝ) (y : Space)
    (N : ℕ) (j : Fin 3) :
    model p q x y N j = moment p q x (poly (y-x) j N) := by
  change EuclideanSpace.proj j (model p q x y N) = _
  rw [model,map_sum,moment]
  exact Finset.sum_congr rfl fun i _ => (physical (off i) y (q i) j N).symm

theorem fixed (off : ∀ i, x ≠ p i) (ok : Same p q Q x (2*N+2)) (y : Space) :
    model p Q x y N = model p q x y N := by
  apply PiLp.ext
  intro j
  rw [coordinate off,coordinate off]
  exact ok.2 _ (degree ..)

theorem one (gp : 0 < g) (near : g ≤ dist x a) (small : η ≤ 1)
    (close : 4 * dist x y ≤ η*g) (q : ℝ) (N : ℕ) :
    ‖(q / dist y a ^ 3) • (y-a) - approx x y a q N‖ ≤
      16 * η^(N+1) * g * (|q| / dist x a ^ 3) := by
  have rp := gp.trans_le near
  have yp := (radii gp near small close).2.1
  have id : q / dist y a ^ 3 = q / dist x a ^ 3 * InvCube.value (defect x y a) := by
    rw [defect,InvCube.value_scaled (by positivity),Real.sqrt_sq dist_nonneg,
      Real.sqrt_sq dist_nonneg]
    field_simp
  rw [id,approx,← sub_smul,← mul_sub,norm_smul,Real.norm_eq_abs,abs_mul,abs_div,
    abs_of_pos (pow_pos rp _),← dist_eq_norm,mul_assoc,mul_comm _ (|q| / _)]
  exact mul_le_mul_of_nonneg_left (scalar gp near small close N) (by positivity)

variable [NeZero n]

theorem error (off : ∀ i, x ≠ p i) (small : η ≤ 1)
    (close : 4 * dist x y ≤ η * gap p x) (q : Fin n → ℝ) (N : ℕ) :
    ‖field p q y - model p q x y N‖ ≤ 16 * η^(N+1) * gap p x * slope p q x := by
  rw [field,model,← sum_sub_distrib,Conditioned.slope,mul_sum]
  exact (norm_sum_le ..).trans (sum_le_sum fun i _ =>
    one (gap_pos off) (nearest p x i) small close (q i) N)

theorem changed (off : ∀ i, x ≠ p i) (ok : Same p q Q x (2*N+2)) (small : η ≤ 1)
    (close : 4 * dist x y ≤ η * gap p x) :
    ‖field p Q y - field p q y‖ ≤ 32 * η^(N+1) * gap p x * slope p q x := by
  have a := error off small close Q N
  rw [fixed off ok,ok.1] at a
  have b := error off small close q N
  apply (norm_sub_le_norm_sub_add_norm_sub _ (model p q x y N) _).trans
  rw [norm_sub_rev (model _ _ _ _ _)]
  linarith only [a,b]

end
end Max.Hypotheses.PolyMax.Scratch.Diagonal.RayPruneReservoirField

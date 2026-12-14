import Navier.ChronologicalCorrelation.Correlation
import Navier.ChronologicalCorrelation.ReachedTie
import Navier.ChronologicalCorrelation.Separation
import Navier.ChronologicalCorrelation.Triangular

namespace Navier.ChronologicalCorrelation

open Matrix

set_option autoImplicit false
set_option warningAsError true

def flatReachedSource (N : ℕ) (i : Fin (N + 1)) : ℝ := ReachedTie.source N i.val

/-- The strict signed separator uses the source derived from the exact nearest-even words. -/
theorem reached_n64_box_exclusion {C0 C1 defect : Fin 65 → ℝ}
    (initial : InConstantBox C0 (1 / 4096)) (completed : InConstantBox C1 (1 / 4096))
    (remainder : InConstantBox defect (1 / 4096)) :
    flatReachedSource 64 ≠ C1 - n64EvolutionReal *ᵥ C0 + defect := by
  refine n64_box_exclusion_real ?_ ?_ initial completed remainder
  · change (ReachedTie.source 64 20 : ℝ) = -1 / 512
    exact_mod_cast (show ReachedTie.source 64 20 = -1 / 512 by decide +kernel)
  · change (ReachedTie.source 64 21 : ℝ) = 7 / 8192
    rw [show ReachedTie.source 64 21 = 7 / 8192 by decide +kernel]
    norm_num

/-- Every selected width forces an order-`h` local increment or defect budget on the first edge. -/
theorem reached_first_increment_lower_bound {k : ℕ} (hk : 3 ≤ k) {coupling : ℝ}
    (coupling_nonnegative : 0 ≤ coupling) (coupling_le : coupling ≤ 2)
    {left i j right : Fin (ReachedTie.width k + 1)} (selected : i.val = ReachedTie.face k)
    (left_adj : left.val + 1 = i.val) (middle_adj : i.val + 1 = j.val)
    (right_adj : j.val + 1 = right.val)
    {C0 C1 defect : Fin (ReachedTie.width k + 1) → ℝ} {J0 J1 S : ℝ}
    (initial_left : |C0 i - C0 left| ≤ J0) (initial_middle : |C0 j - C0 i| ≤ J0)
    (initial_right : |C0 right - C0 j| ≤ J0) (completed : |C1 j - C1 i| ≤ J1)
    (remainder : InConstantBox defect S)
    (edge : flatReachedSource (ReachedTie.width k) =
      C1 - flatFirstEvolution (ReachedTie.width k) coupling *ᵥ C0 + defect) :
    (23 / 128 : ℝ) * (ReachedTie.spacing (ReachedTie.width k) : ℝ) ≤ J0 + J1 + 2 * S := by
  have upper := flat_local_increment_bound coupling_nonnegative coupling_le left_adj middle_adj
    right_adj initial_left initial_middle initial_right completed remainder edge
  have next : j.val = ReachedTie.face k + 1 := by rw [← selected, middle_adj]
  have lower := (le_div_iff₀ (ReachedTie.spacing_pos (ReachedTie.width_pos k))).mp
    (ReachedTie.normalized_source_jump_lower_bound hk)
  refine le_trans ?_ upper
  simp only [flatReachedSource, selected, next]
  simpa only [Rat.cast_mul, Rat.cast_div, Rat.cast_ofNat, Rat.cast_abs, Rat.cast_sub] using
    (Rat.cast_le (K := ℝ)).mpr lower

end Navier.ChronologicalCorrelation

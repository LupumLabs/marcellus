import Max.Arithmetic.DyadicJetCorner
import Mathlib.RingTheory.Coprime.Lemmas

/-!. Sharp third determinantal divisor of the reversed last-projector
block at odd orders ≥ 5. Each entry still includes the common binary content. -/

namespace Max.Arithmetic.DyadicJetEndpoint

open DyadicExchange

set_option autoImplicit false

private lemma column_step (m i j k x y z : ℕ) :
    9 * minor m i j k x y (z+1) - 16 * minor m i j k x y z =
      det3 (entry m (i+x)) (entry m (i+y)) (9 * entry m (i+z+1) - 16 * entry m (i+z))
        (entry m (j+x)) (entry m (j+y)) (9 * entry m (j+z+1) - 16 * entry m (j+z))
        (entry m (k+x)) (entry m (k+y)) (9 * entry m (k+z+1) - 16 * entry m (k+z)) := by
  simp only [minor, det3, Nat.add_assoc]
  ring

/-- Advance the last column from the repeated-column zero minor. The
factor 16 pays four bits per step, while the target grows by only three.
This works even when the two selected columns are far apart. -/
private lemma by_distance (m i j k x y z : ℕ) (hm : 4 ≤ m) (he : m % 2 = 0)
    (hy : 1 ≤ y) (hz : y ≤ z) :
    (2 : ℤ) ^ (3 * (Nat.digits 2 m).sum + 3 * (i+j+k+x+y+z) + 1 + padicValNat 2 m) ∣
      minor m i j k x y z := by
  induction z, hz using Nat.le_induction with
  | base =>
    rw [show minor m i j k x y y = 0 by unfold minor det3; ring]
    exact dvd_zero _
  | succ z hz ih =>
    have hc : IsCoprime (2 : ℤ) 9 := ⟨-4, 1, by decide⟩
    apply hc.pow_left.dvd_of_dvd_mul_left
    have hp := mul_dvd_mul (dvd_refl ((2 : ℤ) ^ 4)) ih
    rw [← pow_add, show (2 : ℤ) ^ 4 = 16 by decide] at hp
    refine (dvd_sub_left ((pow_dvd_pow _ (by omega)).trans hp)).mp ?_
    rw [column_step, det3]
    have diff (r : ℕ) := difference_dvd m (r+z) hm he (by omega)
    refine dvd_sub (dvd_sub (dvd_sub (dvd_add (dvd_add ?_ ?_) ?_) ?_) ?_) ?_
    · exact three_factors (entry_dvd ..) (entry_dvd ..) (diff k) (by omega)
    · exact three_factors (entry_dvd ..) (diff j) (entry_dvd ..) (by omega)
    · exact three_factors (diff i) (entry_dvd ..) (entry_dvd ..) (by omega)
    · exact three_factors (diff i) (entry_dvd ..) (entry_dvd ..) (by omega)
    · exact three_factors (entry_dvd ..) (entry_dvd ..) (diff k) (by omega)
    · exact three_factors (entry_dvd ..) (diff j) (entry_dvd ..) (by omega)

/-- The first three rows and columns attain the minimum. All other
increasing triples have total reverse distance at least seven. -/
theorem third_minor_dvd (m i j k x y z : ℕ) (hm : 4 ≤ m) (he : m % 2 = 0)
    (hij : i < j) (hjk : j < k) (hxy : x < y) (hyz : y < z) :
    (2 : ℤ) ^ (3 * (Nat.digits 2 m).sum + 22 + padicValNat 2 m) ∣ minor m i j k x y z := by
  by_cases ht : 7 ≤ i+j+k+x+y+z
  · exact (pow_dvd_pow _ (by omega)).trans (by_distance m i j k x y z hm he (by omega) hyz.le)
  rw [show i = 0 by omega, show j = 1 by omega, show k = 2 by omega,
    show x = 0 by omega, show y = 1 by omega, show z = 2 by omega,
    pow_dvd_iff_le_emultiplicity, ← depth_eq, corner_depth m hm he]

end Max.Arithmetic.DyadicJetEndpoint

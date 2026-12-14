import Mhd.Certificates.Arithmetic.Enclosure
import Mhd.Kyp.Hall.Locality.SampledScalar
import Mathlib.Analysis.Real.Pi.Bounds

/-! Enclose a half angle by starting near zero and doubling twenty times. -/

namespace Mhd.Kyp.Hall.Model.Cycle.Physical.Affine.Shortcut
open Real Sampled Mhd.Certificates Mhd.Kyp.Hall.Locality.CosineExchange

private def start (m j : ℕ) : Band :=
  let x := (Band.mk 314159265358979323846 314159265358979323847 (10^20)).mul
    (.pt j (m * 2^20))
  ((Band.pt 1).add ((x.mul x).mul (.pt (-1) 2))).add ⟨-1,1,2^76⟩

private theorem start_holds {m : ℕ} (i : Fin (m/2)) :
    (start m (i.val+1)).Holds (cos (angle m i / 2 / 2^20)) := by
  have hm : 0 < m := by have := i.isLt; omega
  have hpi : (Band.mk 314159265358979323846 314159265358979323847 (10^20)).Holds π := by
    refine ⟨by norm_num,⟨?_,?_⟩⟩ <;> norm_num <;> linarith only [pi_gt_d20,pi_lt_d20]
  let x := angle m i / 2 / 2^20
  have he : x = π * ((↑(↑(i.val+1) : ℤ) : ℝ) / ↑(m * 2^20 : ℕ)) := by
    unfold x angle
    push_cast
    ring
  have hx := hpi.mul (Band.point (i.val+1 : ℕ) (m*2^20) (by positivity))
  rw [← he] at hx
  have hu : |x| ≤ 2 / 2^20 := by
    rw [abs_of_nonneg (by unfold x; exact div_nonneg (half_pos (angle_mem i).1).le (by positivity))]
    exact div_le_div_of_nonneg_right (by linarith only [(angle_mem i).2,pi_lt_four]) (by positivity)
  have hb := cos_bound (hu.trans (by norm_num))
  have hs := (pow_le_pow_left₀ (abs_nonneg x) hu 4)
  have hc : (Band.mk (-1) 1 (2^76)).Holds (cos x - (1 + x^2*(-1/2))) := by
    rw [abs_le] at hb
    refine ⟨by norm_num,⟨?_,?_⟩⟩ <;> norm_num <;> linarith only [hs,hb.1,hb.2]
  have hh : (Band.pt (-1) 2).Holds (-1/2) := by
    simpa using Band.point (-1) 2 (by decide)
  have h := (Band.one.add (hx.sq.mul hh)).add hc
  rwa [add_sub_cancel] at h

private def double (a : Band) : Band :=
  (((Band.pt 2).mul (a.mul a)).add (.pt (-1))).outward (2^96)

private theorem double_holds {a : Band} {x : ℝ} (h : a.Holds (cos x)) :
    (double a).Holds (cos (2*x)) := by
  have h₁ : (Band.pt 2).Holds 2 := by simpa using Band.point 2 1 (by decide)
  have h₂ : (Band.pt (-1)).Holds (-1) := by simpa using Band.point (-1) 1 (by decide)
  rw [cos_two_mul,sub_eq_add_neg]
  exact ((h₁.mul h.sq).add h₂).outward (by decide)

def halfCos (m j : ℕ) : Band := double^[20] (start m j)

theorem halfCos_holds {m : ℕ} (i : Fin (m/2)) :
    (halfCos m (i.val+1)).Holds (cos (angle m i / 2)) := by
  have aux {a : Band} {x : ℝ} (h : a.Holds (cos x)) (k : ℕ) :
      (double^[k] a).Holds (cos (2^k*x)) := by
    induction k with
    | zero => simpa
    | succ k ih => rw [Function.iterate_succ_apply',pow_succ',mul_assoc]; exact double_holds ih
  have h := aux (start_holds i) 20
  rwa [mul_div_cancel₀ _ (by norm_num : (2:ℝ)^20 ≠ 0)] at h

def sample (m j : ℕ) : Band :=
  let c := halfCos m j
  ((Band.pt 1).add (c.mul c).neg).outward (10^11)

theorem sample_holds {m : ℕ} (i : Fin (m/2)) :
    (sample m (i.val+1)).Holds (gap (m := m) i) := by
  have he : gap (m := m) i = 1 - cos (angle m i / 2)^2 := by
    rw [gap,node,show cos (angle m i) = 2 * cos (angle m i / 2)^2 - 1 by
      rw [← cos_two_mul,mul_div_cancel₀ _ (two_ne_zero : (2:ℝ) ≠ 0)]]
    ring
  rw [he]
  exact (Band.one.sub (halfCos_holds i).sq).outward (by decide)

end Mhd.Kyp.Hall.Model.Cycle.Physical.Affine.Shortcut

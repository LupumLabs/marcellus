import Max.Hypotheses.PolyMax.Scratch.Resolution.HeightAdaptiveRingMoment
import Max.Hypotheses.PolyMax.Scratch.Resolution.HeightAdaptiveInterior

/-! # A regular ring defeating all ambient outputs at a fixed cutoff

For any cutoff D, the positive mass parameter can be chosen before
the output direction, the first-2n norm bound, the order d ≤ D, and
the polynomial multiplier. Evaluation at e₂ costs at most the tail
payment for every such term. This is an obstruction to the specified
ambient interpolation criterion. The ring remains regular at zero.
-/

namespace Max.Hypotheses.PolyMax.Scratch.Resolution.HeightAdaptiveRingCap

open Electrostatics MvPolynomial BranchJetRing BranchJetRingChart
open HeightAdaptiveProjected HeightAdaptiveOmit HeightAdaptiveIdeal
open HeightAdaptiveMap
open scoped RealInnerProductSpace

set_option autoImplicit false
noncomputable section

variable {D d : ℕ} {b : Space} {M ε : ℝ}

def threshold (D : ℕ) := (1/2:ℝ)^D * (speed p 0 r)^D * t^3

theorem ratio : 0 < speed p 0 r ∧ speed p 0 r ≤ 1 :=
  by norm_num [speed,tr,t,clearance]

theorem positive (D : ℕ) : 0 < threshold D := by
  have := ratio.1
  have := tp
  unfold threshold
  positivity

theorem upper (D : ℕ) : threshold D ≤ 1/4 := by
  have a := pow_le_one₀ (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num) (n := D)
  have b := pow_le_one₀ ratio.1.le ratio.2 (n := D)
  apply (mul_le_of_le_one_left (by have := tp; positivity)
    (mul_le_one₀ a (pow_nonneg ratio.1.le _) b) : threshold D ≤ t^3).trans
  norm_num [t]

theorem cost (h : Bound p (q ε) 0 b r M) (small : d ≤ D) :
    threshold D * |b 2| ≤ price p 0 r M d := by
  have lo := ratio.1.le
  have mp := h.nonneg
  have lower := HeightAdaptiveRingMoment.scale h
  rw [tr] at lower
  have factor : 1 ≤ Real.sqrt (8*(↑(4:ℕ):ℝ)) := by
    rw [Real.le_sqrt (by norm_num) (by norm_num)]
    norm_num
  have norm := lower.trans (le_mul_of_one_le_left mp factor)
  have left := pow_le_pow_of_le_one (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num) small
  have right := pow_le_pow_of_le_one lo ratio.2 (show d+1-2*4 ≤ D by omega)
  rw [threshold,mul_assoc _ (t^3)]
  exact (mul_le_mul (mul_le_mul left right (by positivity) (by positivity))
    norm (by have := tp; positivity) (by positivity)).trans_eq (by rw [price]; ring)

theorem weak (small : |ε| ≤ threshold D) (b : Space) :
    |⟪b,field p (q ε) (0+r • e)⟫| ≤ threshold D * |b 2| := by
  have pos := rp
  have floor : 1 ≤ R r := by
    rw [R,Real.le_sqrt (by norm_num) (by positivity)]
    nlinarith [sq_nonneg r]
  have bound : |2*ε*r/R r^3| ≤ threshold D := by
    rw [abs_div,abs_mul,abs_mul,abs_of_pos (by norm_num : (0:ℝ) < 2),abs_of_pos pos,
      abs_pow,abs_of_pos (BranchJetRing.positive r)]
    apply (div_le_self (by positivity) (one_le_pow₀ floor)).trans
    exact (show 2*|ε| * r = |ε| * (2*r) by ring).trans_le
      ((mul_le_of_le_one_right (abs_nonneg _) (by norm_num [r,t])).trans small)
  rw [zero_add,axial,real_inner_smul_right,real_inner_comm e b,coord,abs_mul]
  exact mul_le_mul_of_nonneg_right bound (abs_nonneg _)

theorem term (small : |ε| ≤ threshold D) (a : Term p (q ε) 0 r) (cap : a.degree ≤ D) :
    |eval e (a.poly standard)| ≤ a.fee := by
  rw [Term.poly,map_mul,abs_mul]
  exact mul_le_mul (HeightAdaptiveInterior.value unit_e a.multiplier)
    (HeightAdaptiveInterior.test a.valid unit_e
      ((weak small _).trans (cost a.valid cap))) (abs_nonneg _)
    ((abs_nonneg _).trans (HeightAdaptiveInterior.value unit_e _))

end
end Max.Hypotheses.PolyMax.Scratch.Resolution.HeightAdaptiveRingCap

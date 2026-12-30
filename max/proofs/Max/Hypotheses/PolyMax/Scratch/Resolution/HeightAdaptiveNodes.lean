import Max.Hypotheses.PolyMax.Scratch.Resolution.BranchFlatCost
import Max.Hypotheses.Electrostatics.PolarProducts
import Mathlib.Analysis.Complex.ExponentialBounds

/-! # An evenly spaced sample with an exponential isolation cost

This sample tests the strength of the local moment and height inequalities.
Each denominator of the direct Lagrange interpolant is at least 2^(−8d).
The normalizing factor 4^(−d) will also bound the secant operators in
the harmonic polynomial example. No finite-source representation is used.
-/

namespace Max.Hypotheses.PolyMax.Scratch.Resolution.HeightAdaptiveNodes

open Electrostatics.SpherePolynomial.RepresentedKernel.PolarGap Finset
open BranchFlatCost BranchFlatMoment

set_option autoImplicit false
noncomputable section

variable {d i : ℕ}

def node (d i : ℕ) : ℝ := i/(4*(d:ℝ))

def rest (d i : ℕ) := (range (d+1)).erase i

def slope (d i : ℕ) := (4:ℝ)⁻¹ ^ d * ∏ j ∈ rest d i, (node d i - node d j)

theorem small (hd : 0 < d) (hi : i ≤ d) : node d i ∈ Set.Icc (0:ℝ) (1/4) := by
  refine ⟨by unfold node; positivity,?_⟩
  rw [node,div_le_iff₀ (by positivity : (0:ℝ) < 4*d)]
  linarith only [show (i:ℝ) ≤ d by exact_mod_cast hi]

theorem unique (hd : 0 < d) : Function.Injective (node d) := by
  intro a b eq
  exact_mod_cast div_left_inj' (by positivity : (4:ℝ)*d ≠ 0) |>.mp eq

theorem card (hi : i ≤ d) : (rest d i).card = d := by
  rw [rest,card_erase_of_mem (mem_range_succ_iff.mpr hi),card_range,Nat.succ_sub_one]

theorem upper (hd : 0 < d) (hi : i ≤ d) : |slope d i| ≤ 1/4 := by
  have bd : ∏ j ∈ rest d i, |node d i - node d j| ≤ 1 := by
    refine prod_le_one (fun _ _ => abs_nonneg _) fun j hj => ?_
    obtain ⟨a,b⟩ := small hd hi
    obtain ⟨u,v⟩ := small hd (mem_range_succ_iff.mp (mem_erase.mp hj).2)
    rw [abs_le]
    constructor <;> linarith
  rw [slope,abs_mul,abs_prod,abs_of_pos (by positivity : 0 < (4:ℝ)⁻¹ ^ d)]
  refine (mul_le_of_le_one_right (by positivity) bd).trans ?_
  simpa only [pow_one,one_div] using
    pow_le_pow_of_le_one (by norm_num : (0:ℝ) ≤ 4⁻¹) (by norm_num) hd

theorem lower (hd : 0 < d) (hi : i ≤ d) : 1 ≤ (2:ℝ)^(10*d)*|slope d i| := by
  have hp : (0:ℝ) < d := by positivity
  let D := ∏ j ∈ rest d i, |node d i - node d j|
  have den : (d.factorial : ℝ)^2 ≤ (d.choose i : ℝ)^2 * (4*(d:ℝ)^2)^d * D := by
    refine spaced_product (x := node d) (by positivity) ?_ i hi
    intro a b ab bd
    rw [Nat.cast_sub ab.le,node,node,← sub_div]
    rw [show 4*(d:ℝ)^2 * ((b-a:ℝ)/(4*d)) = d*(b-a:ℝ) by field_simp]
    have u : (a:ℝ) ≤ b := by exact_mod_cast ab.le
    have v : (b:ℝ) ≤ d := by exact_mod_cast bd
    nlinarith [show (0:ℝ) ≤ a by positivity]
  have hf : (0:ℝ) < d.factorial := by positivity
  have fact : (d:ℝ)^d ≤ 3^d * d.factorial := by
    apply (div_le_iff₀ hf).mp
    apply (Real.pow_div_factorial_le_exp _ hp.le d).trans
    simpa only [← Real.exp_nat_mul,mul_one] using
      pow_le_pow_left₀ (Real.exp_pos 1).le Real.exp_one_lt_three.le d
  have choose : (d.choose i : ℝ) ≤ 2^d := by exact_mod_cast Nat.choose_le_two_pow d i
  have nonneg : 0 ≤ D := prod_nonneg fun _ _ => abs_nonneg _
  have low : 1 ≤ (144:ℝ)^d * D := by
    refine (mul_le_mul_iff_right₀ (sq_pos_of_pos hf)).mp ?_
    rw [mul_one]
    refine den.trans ?_
    rw [mul_pow,pow_right_comm (d:ℝ) 2]
    calc
      _ ≤ (2^d)^2 * (4^d * (3^d * (d.factorial:ℝ))^2) * D := by gcongr
      _ = _ := by
        rw [mul_pow,pow_right_comm (2:ℝ) d,pow_right_comm (3:ℝ) d,
          show (144:ℝ) = 2^2*4*3^2 by norm_num,mul_pow,mul_pow]
        ring
  rw [slope,abs_mul,abs_prod,abs_of_pos (by positivity : 0 < (4:ℝ)⁻¹ ^ d),
    ← mul_assoc,pow_mul,← mul_pow]
  exact low.trans (mul_le_mul_of_nonneg_right
    (pow_le_pow_left₀ (by norm_num) (by norm_num) _) nonneg)

end
end Max.Hypotheses.PolyMax.Scratch.Resolution.HeightAdaptiveNodes

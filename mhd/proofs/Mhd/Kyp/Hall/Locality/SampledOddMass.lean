import Mhd.Kyp.Hall.Locality.SampledComplementGrid

/-!
# Full signed mass on odd grids

The first and third half-angle sums give both the total variation
and its first moment in the squared frequency.
-/

namespace Mhd.Kyp.Hall.Model.Cycle.Sampled
noncomputable section

open Real Finset Mhd.Kyp.Hall.Locality.CosineExchange
open Mhd.Certificates.Polynomial.SignedMoments

private theorem telescope (n : ℕ) (x : ℝ) :
    sin x * (1 + ∑ j ∈ range n, 2*cos (2*((j:ℝ)+1)*x)) = sin ((2*n+1)*x) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [sum_range_succ,← add_assoc,mul_add,ih,Nat.cast_succ]
    have e := sin_add (2*((n:ℝ)+1)*x) x
    have f := sin_sub (2*((n:ℝ)+1)*x) x
    rw [show 2*((n:ℝ)+1)*x+x = (2*(n+1)+1)*x by ring] at e
    rw [show 2*((n:ℝ)+1)*x-x = (2*n+1)*x by ring] at f
    linarith only [e,f]

private theorem odd_sum (n : ℕ) (k : ℝ) (x : ℝ) (hx : x = π/(2*(2*n+1)))
    (hs : sin (k*x) ≠ 0) :
    (∑ i : Fin ((2*n+1)/2), 2*cos (k*(angle (2*n+1) i/2))) =
      sin (k*(π/2))/sin (k*x) - 1 := by
  rw [eq_sub_iff_add_eq,eq_div_iff hs,mul_comm,add_comm]
  have e (i : Fin ((2*n+1)/2)) : k*(angle (2*n+1) i/2) = 2*((i.val:ℝ)+1)*(k*x) := by
    rw [angle,hx]
    push_cast
    field_simp
  simp_rw [e]
  rw [Fin.sum_univ_eq_sum_range (fun j => 2*cos (2*((j:ℝ)+1)*(k*x))),
    show (2*n+1)/2 = n by omega,telescope]
  congr 1
  rw [hx]
  field_simp

theorem topWeight_odd_masses (n : ℕ) :
    let m := 2*n+1
    let x := π/(2*m)
    mass (topWeight m) = 1/sin x - 1 ∧
    4*(∑ i, |topWeight m i| * gap (m := m) i) = 1/sin x + 1/sin (3*x) := by
  let x := π/(2*(2*n+1))
  have hx : 0 < x := by unfold x; positivity
  have hu : x ≤ π/2 := by
    unfold x
    exact div_le_div_of_nonneg_left pi_pos.le (by norm_num) (by linarith [(Nat.cast_nonneg (α := ℝ) n)])
  have hs : sin x ≠ 0 := (sin_pos_of_pos_of_lt_pi hx (by linarith)).ne'
  have ht : sin (3*x) ≠ 0 := by
    by_cases h : n = 0
    · simp [x,h,show 3*(π/2) = π+π/2 by ring,sin_add]
    apply (sin_pos_of_pos_of_lt_pi (by positivity) _).ne'
    rw [show 3*x = 3*π/(2*(2*n+1)) by unfold x; ring, div_lt_iff₀ (by positivity)]
    have hn : 1 ≤ (n:ℝ) := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr h
    nlinarith [pi_pos]
  have h₁ := odd_sum n 1 x rfl (by simpa using hs)
  have h₃ := odd_sum n 3 x rfl ht
  simp only [one_mul,sin_pi_div_two] at h₁
  rw [show 3*(π/2) = π+π/2 by ring,sin_add,cos_pi,sin_pi,cos_pi_div_two,sin_pi_div_two] at h₃
  have hw (i : Fin ((2*n+1)/2)) :
      |topWeight (2*n+1) i| = 2*cos (angle (2*n+1) i/2) := by
    obtain ⟨ha,hb⟩ := angle_mem i
    have hc := cos_nonneg_of_neg_pi_div_two_le_of_le
      (show -(π/2) ≤ angle (2*n+1) i/2 by linarith) (by linarith)
    rw [topWeight_odd,abs_mul,abs_mul,abs_neg_one_pow,abs_of_nonneg hc,abs_of_pos (by norm_num : (0:ℝ)<2),mul_one]
  dsimp only
  push_cast
  constructor
  · simpa only [mass,hw] using h₁
  have he : 4*(∑ i, |topWeight (2*n+1) i| * gap (m := 2*n+1) i) =
      (∑ i, 2*cos (angle (2*n+1) i/2)) - ∑ i, 2*cos (3*(angle (2*n+1) i/2)) := by
    rw [mul_sum,← sum_sub_distrib]
    refine sum_congr rfl fun i _ => ?_
    rw [hw,gap,node,cos_three_mul]
    have e := cos_two_mul (angle (2*n+1) i/2)
    rw [two_mul,add_halves] at e
    rw [e]
    ring
  rw [he,h₁,h₃]
  change _ = 1/sin x + 1/sin (3*x)
  ring

end
end Mhd.Kyp.Hall.Model.Cycle.Sampled

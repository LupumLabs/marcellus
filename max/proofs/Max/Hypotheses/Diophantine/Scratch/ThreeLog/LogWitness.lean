import Max.Arithmetic.CubeProjectionAndThreeLogSchedule
import Mathlib.Topology.Order.MonotoneConvergence

/-! # A real logarithm from successive square roots

For positive x, take the infimum of 2^n times the excess of the nth
iterated square root over one. The numbers decrease and are bounded below
by the tangent estimate for the reciprocal. Their convergence forces
the roots to tend to one. This gives the product law by passage to the
limit, without any exponential function. Consequently the logarithm
interface has a witness and is unique on its specified domain.
-/

namespace Max.Hypotheses.Diophantine.Scratch.ThreeLog.LogWitness

open Max.Arithmetic.CubeProjectionAndThreeLogSchedule
open Filter Topology

set_option autoImplicit false
noncomputable section

def root (x : ℝ) : ℕ → ℝ
  | 0 => x
  | n + 1 => √(root x n)

def upper (x : ℝ) (n : ℕ) : ℝ := 2 ^ n * (root x n - 1)

def value (x : ℝ) : ℝ := ⨅ n, upper x n

variable {x y : ℝ}

theorem pos (hx : 0 < x) (n : ℕ) : 0 < root x n := by
  induction n with
  | zero => exact hx
  | succ n ih => exact Real.sqrt_pos.mpr ih

theorem mul (hx : 0 < x) (y : ℝ) (n : ℕ) :
    root (x * y) n = root x n * root y n := by
  induction n with
  | zero => rfl
  | succ n ih => rw [root, root, root, ih, Real.sqrt_mul (pos hx n).le]

theorem inv (x : ℝ) (n : ℕ) : root x⁻¹ n = (root x n)⁻¹ := by
  induction n with
  | zero => rfl
  | succ n ih => rw [root, root, ih, Real.sqrt_inv]

theorem decreasing (hx : 0 < x) : Antitone (upper x) := by
  apply antitone_nat_of_succ_le
  intro n
  rw [upper, upper, root, pow_succ, mul_assoc]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  nlinarith [Real.sq_sqrt (pos hx n).le, sq_nonneg (√(root x n) - 1)]

theorem bounded (hx : 0 < x) : BddBelow (Set.range (upper x)) := by
  refine ⟨-upper x⁻¹ 0, ?_⟩
  rintro _ ⟨n,rfl⟩
  refine (neg_le_neg (decreasing (inv_pos.mpr hx) (Nat.zero_le n))).trans ?_
  rw [upper, upper, inv, ← mul_neg]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  have hp := pos hx n
  field_simp
  nlinarith [sq_nonneg (root x n - 1)]

theorem limit (hx : 0 < x) : Tendsto (upper x) atTop (𝓝 (value x)) :=
  tendsto_atTop_ciInf (decreasing hx) (bounded hx)

theorem roots (hx : 0 < x) : Tendsto (root x) atTop (𝓝 1) := by
  have h : Tendsto (fun n : ℕ => (2 : ℝ) ^ n) atTop atTop :=
    tendsto_atTop_mono (fun n => by exact_mod_cast (Nat.lt_two_pow_self (n := n)).le)
      tendsto_natCast_atTop_atTop
  have e (n : ℕ) : upper x n / 2 ^ n = root x n - 1 := by
    unfold upper
    field_simp
  have lim := ((limit hx).div_atTop h).add (tendsto_const_nhds (x := (1 : ℝ)))
  simpa only [e, sub_add_cancel, zero_add] using lim

theorem product (hx : 0 < x) (hy : 0 < y) : value (x * y) = value x + value y := by
  apply tendsto_nhds_unique (limit (mul_pos hx hy))
  have e : upper (x * y) = fun n => upper x n * root y n + upper y n := by
    ext n
    simp only [upper, mul hx]
    ring
  rw [e]
  simpa only [mul_one] using ((limit hx).mul (roots hy)).add (limit hy)

/-- No logarithm hypothesis is needed to instantiate any of the height estimates. -/
def spec : RealLogSpec where
  L := value
  map_mul := product
  le_sub_one := by
    intro x hx
    exact (ciInf_le (bounded hx) 0).trans_eq (by simp [upper,root])

theorem dominated (S : RealLogSpec) (hx : 0 < x) : S.L x ≤ value x := by
  apply le_ciInf
  intro n
  have e : S.L x = 2 ^ n * S.L (root x n) := by
    induction n with
    | zero => simp [root]
    | succ n ih =>
      have h := S.map_pow (pos hx (n + 1)) 2
      rw [root, Real.sq_sqrt (pos hx n).le] at h
      rw [ih, h, pow_succ, root]
      push_cast
      ring
  rw [e]
  exact mul_le_mul_of_nonneg_left (S.le_sub_one (pos hx n)) (by positivity)

theorem unique (S : RealLogSpec) (hx : 0 < x) : S.L x = spec.L x := by
  apply le_antisymm (dominated S hx)
  have h : S.L x⁻¹ ≤ spec.L x⁻¹ := dominated S (inv_pos.mpr hx)
  rwa [S.map_inv hx, spec.map_inv hx, neg_le_neg_iff] at h

end
end Max.Hypotheses.Diophantine.Scratch.ThreeLog.LogWitness

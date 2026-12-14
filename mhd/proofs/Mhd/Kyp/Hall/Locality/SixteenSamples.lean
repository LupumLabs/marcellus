import Mhd.Certificates.Polynomial.SignedMoments
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum

/-! Exact quadratic and cubic minimax errors at the four distinct
nonconstant cosine samples of the parity cycle of length eight. -/

namespace Mhd.Kyp.Hall.Locality.Sixteen
noncomputable section

open Mhd.Certificates.Polynomial.SignedMoments
attribute [local simp] Matrix.cons_val_two Matrix.cons_val_three

def r : ℝ := Real.sqrt 2 / 2

theorem r_sq : r^2 = 1/2 := by
  unfold r
  rw [div_pow,Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
  norm_num

theorem r_bounds : 7/10 < r ∧ r < 3/4 := by
  have hn : 0 ≤ r := by unfold r; positivity
  constructor <;> nlinarith only [hn,r_sq]

def nodes : Fin 4 → ℝ := ![r,0,-r,-1]

theorem nodes_cos (j : Fin 4) :
    nodes j = Real.cos (2 * Real.pi * (j.val + 1) / 8) := by
  have h : Real.cos (Real.pi - Real.pi / 4) = -r := by
    rw [Real.cos_pi_sub,Real.cos_pi_div_four]
    rfl
  fin_cases j
  · exact Real.cos_pi_div_four.symm.trans (congrArg Real.cos (by norm_num; ring))
  · exact Real.cos_pi_div_two.symm.trans (congrArg Real.cos (by norm_num; ring))
  · exact h.symm.trans (congrArg Real.cos (by norm_num; ring))
  · exact Real.cos_pi.symm.trans (congrArg Real.cos (by norm_num; ring))

def quadraticDual : Fin 4 → ℝ := ![8*r-4,2-4*r,0,3-4*r]

private def quadratic : Coeff 2 :=
  ![(-3-8*r)/23,(10-4*r)/23,(16+12*r)/23]

private theorem r_cube : r^3 = r/2 := by
  rw [pow_succ,r_sq]
  ring

theorem quadratic_moments : Moments 2 nodes quadraticDual := by
  intro k
  fin_cases k <;> norm_num [quadraticDual,nodes,Fin.sum_univ_four] <;>
    linarith only [r_sq,r_cube]

theorem quadratic_mass : mass quadraticDual = 8*r-3 := by
  norm_num [mass,quadraticDual,Fin.sum_univ_four]
  rw [abs_of_pos (by linarith only [r_bounds.1] : 0 < 8*r-4),
    abs_of_neg (by linarith only [r_bounds.1] : 2-4*r < 0),
    abs_of_pos (by linarith only [r_bounds.2] : 0 < 3-4*r)]
  ring

private theorem quadratic_primal : Primal nodes quadratic ((3+8*r)/23) := by
  constructor
  · rw [value,Fin.sum_univ_three]
    norm_num [quadratic]
    ring
  intro j
  rw [abs_le,value,Fin.sum_univ_three]
  fin_cases j <;> norm_num [nodes,quadratic]
  all_goals constructor <;> linarith only [r_sq,r_cube,r_bounds.1,r_bounds.2]

theorem quadratic_optimum (ε : ℝ) :
    (∃ a : Coeff 2, Primal nodes a ε) ↔ (3+8*r)/23 ≤ ε := by
  apply quadratic_moments.optimum quadratic_primal _ ε
  rw [quadratic_mass]
  linarith only [r_sq]

private def cubicDual : Fin 4 → ℝ := ![2,-2,2,-1]

private def cubic : Coeff 3 := ![-1/7,-4/7,4/7,8/7]

private theorem cubic_moments : Moments 3 nodes cubicDual := by
  intro k
  fin_cases k <;> norm_num [cubicDual,nodes,Fin.sum_univ_four] <;>
    linarith only [r_sq,r_cube]

private theorem cubic_primal : Primal nodes cubic (1/7) := by
  constructor
  · rw [value,Fin.sum_univ_four]
    norm_num [cubic]
  intro j
  rw [abs_le,value,Fin.sum_univ_four]
  fin_cases j <;> norm_num [nodes,cubic]
  all_goals constructor <;> linarith only [r_sq,r_cube]

theorem cubic_optimum (ε : ℝ) :
    (∃ a : Coeff 3, Primal nodes a ε) ↔ 1/7 ≤ ε := by
  apply cubic_moments.optimum cubic_primal _ ε
  norm_num [mass,cubicDual,Fin.sum_univ_four]

/-- Three is the least possible degree for a strict error below 1/6. -/
theorem least_degree :
    (∃ a : Coeff 3, value a 1 = 1 ∧ ∀ j, |value a (nodes j)| < 1/6) ∧
    ∀ d : ℕ, (∃ a : Coeff d, value a 1 = 1 ∧ ∀ j, |value a (nodes j)| < 1/6) → 3 ≤ d := by
  refine ⟨⟨cubic, cubic_primal.1, fun j => lt_of_le_of_lt (cubic_primal.2 j) (by norm_num)⟩, ?_⟩
  rintro d ⟨a,ha,hb⟩
  by_contra hd
  have h := (quadratic_moments.weaken (show d ≤ 2 by omega)).strict_bound ha hb
  rw [quadratic_mass] at h
  linarith only [h,r_bounds.2]

/-- The real even symbol has offsets zero, two and four. The coefficient
of each cosine is shared equally between the opposite shifts. -/
def scalarSymbol (θ : ℝ) : ℝ :=
  24/35 * (3 + 3*Real.cos (2*θ) + Real.cos (4*θ))

private theorem scalar_residual (θ : ℝ) :
    1 - 5/3 * Real.sin θ ^ 2 * scalarSymbol θ =
      value cubic (Real.cos (2*θ)) := by
  have h : Real.sin θ ^ 2 = (1 - Real.cos (2*θ))/2 := by
    rw [Real.cos_two_mul]
    linarith only [Real.sin_sq_add_cos_sq θ]
  rw [h,scalarSymbol,show 4*θ = 2*(2*θ) by ring,Real.cos_two_mul (2*θ),value,Fin.sum_univ_four]
  norm_num [cubic]
  ring

private theorem live_cos (k : Fin 16) (hk : k ≠ 0) (hn : k ≠ 8) :
    ∃ j, Real.cos (2*(Real.pi*k.val/8)) = nodes j := by
  have classes : ∀ i : Fin 16, i ≠ 0 → i ≠ 8 → ∃ j : Fin 4,
      i.val = j.val+1 ∨ i.val+j.val+1 = 8 ∨ i.val = j.val+9 ∨ i.val+j.val+1 = 16 := by
    decide
  obtain ⟨j,hj⟩ := classes k hk hn
  refine ⟨j,?_⟩
  rw [nodes_cos]
  let t := 2 * Real.pi * (j.val + 1) / 8
  change Real.cos _ = Real.cos t
  rcases hj with h|h|h|h
  · apply congrArg Real.cos
    unfold t
    rw [h,Nat.cast_add,Nat.cast_one]
    ring
  · have h' : (k.val : ℝ) + j.val + 1 = 8 := by exact_mod_cast h
    rw [show 2*(Real.pi*k.val/8) = 2*Real.pi-t by
      unfold t
      linarith only [congrArg (Real.pi * ·) h'], Real.cos_two_pi_sub]
  · rw [show 2*(Real.pi*k.val/8) = t + 2*Real.pi by
      unfold t
      rw [h,Nat.cast_add]
      norm_num
      ring, Real.cos_add_two_pi]
  · have h' : (k.val : ℝ) + j.val + 1 = 16 := by exact_mod_cast h
    rw [show 2*(Real.pi*k.val/8) = (2*Real.pi-t) + 2*Real.pi by
      unfold t
      linarith only [congrArg (Real.pi * ·) h'], Real.cos_add_two_pi, Real.cos_two_pi_sub]

/-- The scalar radius-four witness clears both strict endpoints on
every live frequency of the sixteen-site cycle. -/
theorem scalar_witness (k : Fin 16) (hk : k ≠ 0) (hn : k ≠ 8) :
    let θ := Real.pi*k.val/8
    18/35 ≤ Real.sin θ ^ 2 * scalarSymbol θ ∧
      Real.sin θ ^ 2 * scalarSymbol θ ≤ 24/35 := by
  obtain ⟨j,hj⟩ := live_cos k hk hn
  have h := cubic_primal.2 j
  rw [← hj, ← scalar_residual, abs_le] at h
  dsimp only
  constructor <;> linarith only [h.1,h.2]

/-- The velocity exchange lies between one and nine fifths of the
input energy. Normalization at the midpoint would give error at most
two sevenths. The three nonzero dual weights rule this out. -/
theorem exchange_exclusion (a b d : ℝ)
    (ha : 1 ≤ a ∧ a ≤ 9/5) (hb : 1 ≤ b ∧ b ≤ 9/5) (hd : 1 ≤ d ∧ d ≤ 9/5)
    (hw : (8*r-4)*a + (2-4*r)*b + (3-4*r)*d = 0) : False := by
  let v : Fin 4 → ℝ := ![a,b,1,d]
  have hv : ∀ j, 1 ≤ v j ∧ v j ≤ 9/5 := by
    intro j
    fin_cases j
    · exact ha
    · exact hb
    · norm_num [v]
    · exact hd
  let y (j : Fin 4) := 1 - 5/7 * v j
  have hsum : ∑ j, quadraticDual j * y j = 1 := by
    norm_num [Fin.sum_univ_four,quadraticDual,y,v]
    linarith only [hw]
  have hbound (j : Fin 4) : |y j| ≤ 2/7 := by
    unfold y
    rw [abs_le]
    constructor <;> linarith only [(hv j).1,(hv j).2]
  have h := sample_bound hsum hbound
  rw [quadratic_mass] at h
  linarith only [h,r_bounds.2]

end
end Mhd.Kyp.Hall.Locality.Sixteen

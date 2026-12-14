import Mhd.Kyp.Hall.Locality.FrequencyScale
import Mhd.Kyp.Hall.Locality.ModalDefs
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Uniform storage window for the modal trial

The magnetic coupling and the second internal coupling are matched so
that the last two residual diagonals agree. The frequency correction in
the other two entries cancels both low-order off-diagonal errors.
-/

namespace Mhd.Kyp.Hall.Model.Cycle.Modal
noncomputable section

open Matrix
attribute [local simp] Matrix.cons_val_two Matrix.cons_val_three

def p (t : ℝ) := 7/10 - 21*t^2/20 - 189*t^4/80 - 315*t^5/32 - 9261*t^6/20
def w (t : ℝ) := 7/10 - 63*t^2/10 + 1071*t^4/80 - 315*t^5/32 - 86373*t^6/160
def u (t : ℝ) := 7/20 - 51*t^2/40 + 171*t^4/160 - 315*t^5/64 - 1323*t^6/20
def v (s t : ℝ) := -s * p t / 2

/-- The offset scaled by the rate times the squared frequency. -/
def offset (s : ℝ) : Matrix (Fin 4) (Fin 4) ℝ :=
  let t := param s
  !![0,s*u t,p t,0; s*u t,0,0,w t; p t,0,0,v s t; 0,w t,v s t,0]

def storage (s T : ℝ) : Matrix (Fin 4) (Fin 4) ℝ :=
  (6/5:ℝ) • (1 : Matrix (Fin 4) (Fin 4) ℝ) + T⁻¹ • offset s

theorem storage_apply (s T : ℝ) (x : Fin 4 → ℝ) :
    storage s T *ᵥ x = (6/5:ℝ) • x + T⁻¹ • (offset s *ᵥ x) := by
  rw [storage,add_mulVec,smul_mulVec,one_mulVec,smul_mulVec]

theorem symmetric (s T : ℝ) : (storage s T).IsSymm := by
  have he : (offset s)ᵀ = offset s := by
    ext i j
    fin_cases i <;> fin_cases j <;> rfl
  rw [Matrix.IsSymm,storage,transpose_add,transpose_smul,transpose_smul,transpose_one,he]

private theorem cross_bound {q b : ℝ} (h : |q| ≤ b) (x y : ℝ) :
    |x*(q*y) + y*(q*x)| ≤ b*(x*x + y*y) := by
  obtain ⟨lo,hi⟩ := abs_le.mp h
  have h₁ := sub_nonneg.mpr hi
  have h₂ := neg_le_iff_add_nonneg.mp lo
  apply abs_le.mpr
  constructor
  · linarith only [mul_nonneg h₁ (sq_nonneg (x-y)),mul_nonneg h₂ (sq_nonneg (x+y))]
  · linarith only [mul_nonneg h₁ (sq_nonneg (x+y)),mul_nonneg h₂ (sq_nonneg (x-y))]

private theorem offset_bound {s : ℝ} (hs : 0 < s) (hu : s ≤ 1) (x : Fin 4 → ℝ) :
    |x ⬝ᵥ (offset s *ᵥ x)| ≤ 21/20 * (x ⬝ᵥ x) := by
  let t := param s
  obtain ⟨ht,ht'⟩ := param_bounds hs hu
  have h (k : ℕ) := mul_le_mul_of_nonneg_left ht' (pow_nonneg ht.le k)
  have hn : 0 ≤ t^6 := pow_nonneg ht.le 6
  have hp : |p t| ≤ 7/10 := by
    unfold p
    rw [abs_le]
    constructor <;> linarith only [ht',h 1,h 2,h 3,h 4,h 5,hn]
  have hw : |w t| ≤ 7/10 := by
    unfold w
    rw [abs_le]
    constructor <;> linarith only [ht',h 1,h 2,h 3,h 4,h 5,hn]
  have ha : |s*u t| ≤ 7/20 := by
    have h₀ : |u t| ≤ 7/20 := by
      unfold u
      rw [abs_le]
      constructor <;> linarith only [ht',h 1,h 2,h 3,h 4,h 5,hn]
    rw [abs_mul,abs_of_pos hs]
    exact (mul_le_of_le_one_left (abs_nonneg _) hu).trans h₀
  have hb : |v s t| ≤ 7/20 := by
    rw [v,abs_div,abs_mul,abs_neg,abs_of_pos hs,abs_of_pos (show (0:ℝ) < 2 by norm_num)]
    linarith only [mul_le_mul hu hp (abs_nonneg _) zero_le_one]
  have he : x ⬝ᵥ (offset s *ᵥ x) =
      (x 0*(s*u t*x 1) + x 1*(s*u t*x 0)) + (x 2*(v s t*x 3) + x 3*(v s t*x 2)) +
      ((x 0*(p t*x 2) + x 2*(p t*x 0)) + (x 1*(w t*x 3) + x 3*(w t*x 1))) := by
    simp [t,offset,mulVec,dotProduct,Fin.sum_univ_four]
    ring
  rw [he]
  refine (abs_add_le _ _).trans ((add_le_add
    ((abs_add_le _ _).trans (add_le_add (cross_bound ha _ _) (cross_bound hb _ _)))
    ((abs_add_le _ _).trans (add_le_add (cross_bound hp _ _) (cross_bound hw _ _)))).trans ?_)
  rw [dotProduct,Fin.sum_univ_four]
  exact le_of_eq (by ring)

theorem bounds {s T : ℝ} (hs : 0 < s) (hu : s ≤ 1) (ht : 2 ≤ T)
    (x : Fin 4 → ℝ) (hx : x ≠ 0) :
    (1/2:ℝ) * (x ⬝ᵥ x) < x ⬝ᵥ (storage s T *ᵥ x) ∧
      x ⬝ᵥ (storage s T *ᵥ x) < 2 * (x ⬝ᵥ x) := by
  have hn : 0 < x ⬝ᵥ x := by
    obtain ⟨i,hi⟩ := Function.ne_iff.mp hx
    exact Finset.sum_pos' (fun j _ => mul_self_nonneg (x j))
      ⟨i,Finset.mem_univ i,mul_self_pos.mpr hi⟩
  have ht' : 0 < T := by linarith
  obtain ⟨lo,hi⟩ := abs_le.mp (offset_bound hs hu x)
  rw [storage_apply,dotProduct_add,dotProduct_smul,dotProduct_smul,smul_eq_mul,smul_eq_mul,
    inv_mul_eq_div,← sub_lt_iff_lt_add',lt_div_iff₀ ht',← lt_sub_iff_add_lt',div_lt_iff₀ ht']
  constructor <;> linarith only [hn,lo,hi,mul_le_mul_of_nonneg_right ht hn.le]

end
end Mhd.Kyp.Hall.Model.Cycle.Modal

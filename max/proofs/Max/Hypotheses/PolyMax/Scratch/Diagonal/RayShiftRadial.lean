import Max.Hypotheses.PolyMax.Scratch.Diagonal.RayShiftGrid

/-! # A rational radial coordinate that retains pairwise differences

Average D/(D+E+t) over distances E to the fixed anchor. Every
summand is increasing. For a pair the larger of the two distances
itself occurs as one summand, giving a lower bound independent of
all smaller gaps and all larger radii elsewhere in the array.
-/

namespace Max.Hypotheses.PolyMax.Scratch.Diagonal.RayShiftRadial

open Finset
set_option autoImplicit false
noncomputable section

variable {n : ℕ} {a b s t : ℝ} {d : Fin n → ℝ} {i j : Fin n}

def part (d s t : ℝ) := d/(d+s+t)

def code (d : Fin n → ℝ) (t : ℝ) (i : Fin n) :=
  (∑ k, part (d i) (d k) t)/(n:ℝ)

theorem bound (a0 : 0 ≤ a) (s0 : 0 ≤ s) (tp : 0 < t) :
    0 ≤ part a s t ∧ part a s t ≤ 1 := by
  rw [part]
  exact ⟨by positivity,(div_le_one (by positivity)).mpr (by linarith)⟩

theorem change (a0 : 0 ≤ a) (s0 : 0 ≤ s) (tp : 0 < t) (le : a ≤ b) :
    0 ≤ part b s t - part a s t ∧
      (part b s t - part a s t) * (b+t) ≤ b-a := by
  have b0 := a0.trans le
  have eq : part b s t - part a s t = (b-a)*(s+t)/((a+s+t)*(b+s+t)) := by
    unfold part
    field_simp
    ring
  rw [eq]
  have diff := sub_nonneg.mpr le
  refine ⟨by positivity,?_⟩
  rw [div_mul_eq_mul_div,div_le_iff₀ (by positivity),mul_assoc]
  exact mul_le_mul_of_nonneg_left
    (mul_le_mul (by linarith) (by linarith) (by positivity) (by positivity)) diff

theorem detect (a0 : 0 ≤ a) (tp : 0 < t) (le : a ≤ b) :
    b-a ≤ 4 * (b+t) * (part b b t - part a b t) := by
  have b0 := a0.trans le
  have eq : part b b t - part a b t = (b-a)*(b+t)/((a+b+t)*(b+b+t)) := by
    unfold part
    field_simp
    ring
  rw [eq,← mul_div_assoc,le_div_iff₀ (by positivity)]
  have hi := mul_le_mul (show a+b+t ≤ 2*(b+t) by linarith)
    (show b+b+t ≤ 2*(b+t) by linarith) (by positivity) (by positivity)
  exact (mul_le_mul_of_nonneg_left hi (sub_nonneg.mpr le)).trans_eq (by ring)

variable [NeZero n]

theorem range (nonneg : ∀ k, 0 ≤ d k) (tp : 0 < t) (i : Fin n) :
    0 ≤ code d t i ∧ code d t i ≤ 1 := by
  have np : (0:ℝ) < n := by exact_mod_cast NeZero.pos n
  rw [code]
  refine ⟨div_nonneg (sum_nonneg fun k _ => (bound (nonneg i) (nonneg k) tp).1) np.le,
    (div_le_one np).mpr ?_⟩
  simpa using sum_le_sum (s := univ) (fun k _ => (bound (nonneg i) (nonneg k) tp).2)

theorem ordered (nonneg : ∀ k, 0 ≤ d k) (tp : 0 < t) (le : d i ≤ d j) :
    0 ≤ code d t j - code d t i ∧
    (code d t j - code d t i) * (d j + t) ≤ d j-d i ∧
    d j-d i ≤ 4 * (d j+t) * n * (code d t j - code d t i) := by
  have np : (0:ℝ) < n := by exact_mod_cast NeZero.pos n
  have step (k) := change (nonneg i) (nonneg k) tp le
  rw [code,code,← sub_div,← sum_sub_distrib]
  refine ⟨div_nonneg (sum_nonneg fun k _ => (step k).1) np.le,?_,?_⟩
  · rw [div_mul_eq_mul_div,div_le_iff₀ np,sum_mul]
    simpa [mul_comm,mul_sub,sub_mul] using sum_le_sum (s := univ) (fun k _ => (step k).2)
  rw [mul_assoc (4 * _),mul_div_cancel₀ _ np.ne']
  have pos := nonneg j
  exact (detect (nonneg i) tp le).trans (mul_le_mul_of_nonneg_left
    (single_le_sum (fun k _ => (step k).1) (mem_univ j)) (by positivity))

theorem both (nonneg : ∀ k, 0 ≤ d k) (tp : 0 < t) (i j : Fin n) :
    |code d t i - code d t j| * (max (d i) (d j) + t) ≤ |d i-d j| ∧
    |d i-d j| ≤ 4 * (max (d i) (d j)+t) * n * |code d t i - code d t j| := by
  wlog h : d j ≤ d i generalizing i j
  · rw [abs_sub_comm,abs_sub_comm (d i),max_comm]
    exact this _ _ (le_of_not_ge h)
  obtain ⟨lo,a,b⟩ := ordered nonneg tp h
  rw [abs_of_nonneg lo,abs_of_nonneg (sub_nonneg.mpr h),max_eq_left h]
  exact ⟨a,b⟩

end
end Max.Hypotheses.PolyMax.Scratch.Diagonal.RayShiftRadial

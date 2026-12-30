import Max.Hypotheses.PolyMax.Scratch.Diagonal.RayShiftHorner

/-! # One bounded rational shift works on a whole quartic family

A quartic can have at most four grid values below the interpolation
threshold. This includes identically zero quartics with the weak
coefficient bound required here. The common grid has room for four
comparison tests for every ordered source pair.
-/

namespace Max.Hypotheses.PolyMax.Scratch.Diagonal.RayShiftGrid

open RayShiftHorner Finset
set_option autoImplicit false
noncomputable section
open scoped Classical

def width (n : ℕ) := 16*n^2+1
def scale (n : ℕ) := 256 * (width n : ℝ)
def price (n : ℕ) := (4 * scale n)^4

variable {n : ℕ}

def point (j : Fin (width n)) := (j.val : ℝ) / scale n

def Good (j : Fin (width n)) (f : List ℝ) :=
  ∀ c ∈ f, |c| ≤ price n * |eval f (point j)|

theorem large (n : ℕ) : 1 ≤ scale n := by
  have hi : (1:ℝ) ≤ width n := by exact_mod_cast (show 1 ≤ width n by unfold width; omega)
  unfold scale
  linarith

theorem small (j : Fin (width n)) : 0 ≤ point j ∧ point j ≤ 1/256 := by
  have hp := zero_lt_one.trans_le (large n)
  rw [point]
  refine ⟨by positivity,(div_le_iff₀ hp).mpr ?_⟩
  have lt : (j.val:ℝ) < width n := by exact_mod_cast j.isLt
  rw [scale]
  linarith

theorem separate (i j : Fin (width n)) (ne : i ≠ j) :
    1 ≤ scale n * |point i - point j| := by
  have hp := zero_lt_one.trans_le (large n)
  rw [point,point,← sub_div,abs_div,abs_of_pos hp,mul_div_cancel₀ _ hp.ne']
  rcases lt_or_gt_of_ne ne with a|a
  · have ge : (i.val:ℝ)+1 ≤ j.val := by exact_mod_cast (show i.val+1 ≤ j.val from a)
    exact le_trans (by linarith) (neg_le_abs _)
  have ge : (j.val:ℝ)+1 ≤ i.val := by exact_mod_cast (show j.val+1 ≤ i.val from a)
  exact le_trans (by linarith) (le_abs_self _)

def bad (n : ℕ) (f : List ℝ) := univ.filter (fun j : Fin (width n) => ¬Good j f)

theorem few (n : ℕ) (f : List ℝ) (len : f.length = 5) : (bad n f).card ≤ 4 := by
  by_contra! many
  obtain ⟨i,hi,top⟩ := exists_max_image (bad n f) (fun i => |eval f (point i)|)
    (card_pos.mp (by omega))
  have control := interpolate (large n) (fun j => by
    rw [abs_of_nonneg (small j).1]
    exact (small j).2.trans (by norm_num)) (@separate n)
    (by omega : f.length ≤ (bad n f).card) top
  rw [len] at control
  exact (mem_filter.mp hi).2 control

theorem simultaneous {ι : Type} [Fintype ι] (budget : Fintype.card ι ≤ 4*n^2)
    (P : ι → List ℝ) (len : ∀ i, (P i).length = 5) :
    ∃ j : Fin (width n), ∀ i, Good j (P i) := by
  have cap : (univ.biUnion fun i => bad n (P i)).card < width n := by
    apply lt_of_le_of_lt card_biUnion_le
    apply lt_of_le_of_lt (sum_le_sum fun i _ => few n (P i) (len i))
    rw [sum_const,card_univ,smul_eq_mul,width]
    omega
  have live : (univ.biUnion fun i => bad n (P i)).card <
      (univ : Finset (Fin (width n))).card := by simpa using cap
  obtain ⟨j,_,out⟩ := exists_mem_notMem_of_card_lt_card live
  refine ⟨j,fun i => ?_⟩
  by_contra badj
  exact out (mem_biUnion.mpr ⟨i,mem_univ _,mem_filter.mpr ⟨mem_univ _,badj⟩⟩)

end
end Max.Hypotheses.PolyMax.Scratch.Diagonal.RayShiftGrid

import Max.Hypotheses.PolyMax.Scratch.Diagonal.RaySeries

/-! # A lower bound for signed moments by eliminating other bases

For each excluded base w multiply by (u−w)/(1+|w|). Each such
operation consumes one higher moment while preserving the maximum
size of all remaining moments. The bound applies to actual signed
mixtures, including repeated bases and arbitrary cancellations.
-/

namespace Max.Hypotheses.PolyMax.Scratch.Diagonal.RaySeriesFilter

open Finset
set_option autoImplicit false
noncomputable section

variable {ι κ : Type} [Fintype ι] {u c : ι → ℝ} {w : κ → ℝ}
  {J : Finset κ} {n k : ℕ} {B : ℝ}

def part (u w : ℝ) := (u-w)/(1+|w|)

def mask (J : Finset κ) (w : κ → ℝ) (z : ℝ) :=
  ∏ j ∈ J, part z (w j)

def read (u c : ι → ℝ) (k : ℕ) :=
  ∑ i, c i * u i ^ (k+1)

def test (u c : ι → ℝ) (J : Finset κ) (w : κ → ℝ) (k : ℕ) :=
  ∑ i, c i * u i ^ (k+1) * mask J w (u i)

theorem insert_eq [DecidableEq κ] {j : κ} (out : j ∉ J) :
    test u c (insert j J) w k =
      (test u c J w (k+1) - w j * test u c J w k)/(1+|w j|) := by
  rw [test,test,test,mul_sum,← sum_sub_distrib,sum_div]
  refine sum_congr rfl fun i _ => ?_
  rw [mask,prod_insert out,part,mask]
  ring

theorem combine {a b w : ℝ} (ha : |a| ≤ B) (hb : |b| ≤ B) :
    |(a-w*b)/(1+|w|)| ≤ B := by
  rw [abs_div,abs_of_pos (by positivity : 0 < 1+|w|),div_le_iff₀ (by positivity)]
  apply (abs_sub ..).trans
  rw [abs_mul]
  exact (add_le_add ha (mul_le_mul_of_nonneg_left hb (abs_nonneg _))).trans_eq (by ring)

theorem cap (low : ∀ k < n, |read u c k| ≤ B) (room : k+J.card < n) :
    |test u c J w k| ≤ B := by
  classical
  induction J using Finset.induction_on generalizing k with
  | empty => simpa [test,mask,read] using low k (by simpa using room)
  | @insert j J out ih =>
    rw [card_insert_of_notMem out] at room
    rw [insert_eq out]
    exact combine (ih (by omega)) (ih (by omega))

theorem hide {v : ℝ} (hit : ∃ j ∈ J, v = w j) : mask J w v = 0 := by
  obtain ⟨j,mem,rfl⟩ := hit
  exact prod_eq_zero mem (by simp [part])

theorem retain (low : ∀ k < n, |read u c k| ≤ B) (room : J.card < n)
    {S : Finset ι} (cover : ∀ i ∉ S, ∃ j ∈ J, u i = w j) :
    |∑ i ∈ S, c i * u i * mask J w (u i)| ≤ B := by
  have h := cap (w := w) (k := 0) low (by simpa using room)
  rw [test] at h
  simp only [zero_add,pow_one] at h
  refine le_trans (le_of_eq (congrArg abs ?_)) h
  exact sum_subset (subset_univ S) (fun i _ hi => by rw [hide (cover i hi),mul_zero])

theorem isolate (low : ∀ k < n, |read u c k| ≤ B) (room : J.card < n)
    (i : ι) (cover : ∀ j, j ≠ i → ∃ l ∈ J, u j = w l) :
    |c i| * |u i| * |mask J w (u i)| ≤ B := by
  classical
  have h := retain low room (w := w) (S := {i}) (fun j hj => cover j (by simpa using hj))
  simpa only [sum_singleton,abs_mul] using h

end
end Max.Hypotheses.PolyMax.Scratch.Diagonal.RaySeriesFilter

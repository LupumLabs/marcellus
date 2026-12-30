import Max.Hypotheses.PolyMax.Scratch.Diagonal.RayCrossover

/-! # Suppressing all but one homogeneous order

A finite list of modes of orders dᵢ−s has upper envelopes Aᵢ r^dᵢ / r^s.
The actual vector at each order may vary freely with angle. Subtract
the Euler rate of the largest envelope. Terms of that same order cancel
exactly and every other term pays the tail of one pairwise crossover.
The constant is linear in the number of terms and their degree range.
Zero envelopes and repeated orders are allowed.
-/

namespace Max.Hypotheses.PolyMax.Scratch.Diagonal.RayPowers

open RayCrossover Finset

set_option autoImplicit false
noncomputable section

variable {ι : Type} {r M e : ℝ} {D s : ℕ} {d : ι → ℕ} {A : ι → ℝ}
  {i j : ι} {v : ι → Space} {X Y : Space}

def amount (d : ι → ℕ) (A : ι → ℝ) (s : ℕ) (r : ℝ) (i : ι) :=
  A i * r ^ d i / r ^ s

def cross (d : ι → ℕ) (A : ι → ℝ) (i j : ι) :=
  cut (d j - d i) (A i) (A j)

theorem positive (d : ι → ℕ) (a : ∀ i, 0 ≤ A i) (s : ℕ) (rp : 0 < r) (i : ι) :
    0 ≤ amount d A s r i := by
  have := a i
  unfold amount
  positivity

theorem compare (a : ∀ i, 0 ≤ A i) (rp : 0 < r) (s : ℕ)
    (lt : d i < d j) (h : tail r (cross d A i j) ≤ e) :
    min (amount d A s r i) (amount d A s r j) ≤
      e * max (amount d A s r i) (amount d A s r j) := by
  have pos : 1 ≤ d j - d i := by omega
  refine RayCrossover.compare pos rp (positive d a s rp i)
    (positive d a s rp j) (cut_nonneg _ (a i) (a j)) ?_ h
  intro nz
  have ap : 0 < A j := (a j).lt_of_ne (fun z => nz (by simp [amount,← z]))
  rw [power pos (a i) ap,amount,amount,div_mul_eq_mul_div,div_mul_eq_mul_div,
    mul_assoc (A i),← pow_add,show d i + (d j - d i) = d j by omega]
  field_simp

theorem smaller (a : ∀ i, 0 ≤ A i) (rp : 0 < r)
    (all : ∀ i j, d i < d j → tail r (cross d A i j) ≤ e)
    (low : amount d A s r i ≤ amount d A s r j) (ne : d i ≠ d j) :
    amount d A s r i ≤ e * amount d A s r j := by
  conv_rhs => rw [← max_eq_right low]
  conv_lhs => rw [← min_eq_left low]
  rcases lt_or_gt_of_ne ne with h|h
  · exact compare a rp s h (all _ _ h)
  rw [min_comm,max_comm]
  exact compare a rp s h (all _ _ h)

theorem single (a : ∀ i, 0 ≤ A i) (rp : 0 < r) (ep : 0 ≤ e)
    (all : ∀ i j, d i < d j → tail r (cross d A i j) ≤ e) (cap : ∀ i, d i ≤ D)
    (hv : ‖v i‖ ≤ amount d A s r i)
    (low : amount d A s r i ≤ amount d A s r j) (hi : amount d A s r j ≤ M) :
    ‖((d i : ℝ) - s) • v i - ((d j : ℝ) - s) • v i‖ ≤ D * (e * M) := by
  have mp := (norm_nonneg _).trans (hv.trans (low.trans hi))
  by_cases h : d i = d j
  · rw [h,sub_self,norm_zero]
    positivity
  have sub := smaller a rp all low h
  rw [← sub_smul,sub_sub_sub_cancel_right,norm_smul,Real.norm_eq_abs]
  refine mul_le_mul ?_ (hv.trans (sub.trans (mul_le_mul_of_nonneg_left hi ep)))
    (norm_nonneg _) (by positivity)
  exact abs_sub_le_iff.mpr ⟨(sub_le_self _ (by positivity)).trans
    (by exact_mod_cast cap i),(sub_le_self _ (by positivity)).trans (by exact_mod_cast cap j)⟩

variable [Fintype ι] [Nonempty ι]

def radial (d : ι → ℕ) (s : ℕ) (v : ι → Space) := ∑ i, ((d i : ℝ) - s) • v i

theorem reduce (a : ∀ i, 0 ≤ A i) (rp : 0 < r) (ep : 0 ≤ e)
    (all : ∀ i j, d i < d j → tail r (cross d A i j) ≤ e) (cap : ∀ i, d i ≤ D)
    (hv : ∀ i, ‖v i‖ ≤ amount d A s r i) (bounds : ∀ i, amount d A s r i ≤ M)
    (eq : X = ∑ i, v i) :
    ∃ k : ℝ, ‖radial d s v - k • X‖ ≤ Fintype.card ι * D * (e * M) := by
  obtain ⟨j,_,big⟩ := exists_max_image univ (amount d A s r) univ_nonempty
  refine ⟨(d j : ℝ) - s,?_⟩
  rw [eq,radial,smul_sum,← sum_sub_distrib]
  apply (norm_sum_le ..).trans
  apply (sum_le_sum fun i hi =>
    single a rp ep all cap (hv i) (big i hi) (bounds j)).trans_eq
  rw [sum_const,card_univ,nsmul_eq_mul,mul_assoc]

theorem residual {C : ℝ} (a : ∀ i, 0 ≤ A i) (rp : 0 < r) (ep : 0 ≤ e)
    (all : ∀ i j, d i < d j → tail r (cross d A i j) ≤ e) (cap : ∀ i, d i ≤ D)
    (hv : ∀ i, ‖v i‖ ≤ amount d A s r i) (bounds : ∀ i, amount d A s r i ≤ M)
    (eq : X = ∑ i, v i) (small : ‖Y - radial d s v‖ ≤ C * (e * M)) :
    ∃ k : ℝ, ‖Y - k • X‖ ≤ (C + Fintype.card ι * D) * (e * M) := by
  obtain ⟨k,h⟩ := reduce a rp ep all cap hv bounds eq
  exact ⟨k,(norm_sub_le_norm_sub_add_norm_sub ..).trans
    ((add_le_add small h).trans_eq (add_mul ..).symm)⟩

end
end Max.Hypotheses.PolyMax.Scratch.Diagonal.RayPowers

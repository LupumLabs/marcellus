import Max.Hypotheses.PolyMax.Scratch.Diagonal.JointGlobalRadius

/-! # A common scale for all the inverse-cube expansions

For each site take its mean distance to the other sites under the
same weights, then add the root-mean-square radius. This upper
estimate overshoots the true distance by at most four gaps.
-/
namespace Max.Hypotheses.PolyMax.Scratch.Diagonal.JointGlobalScale

open Electrostatics Resolution.SplitScale JointGlobalRadius Finset
set_option autoImplicit false
noncomputable section

variable {n : ℕ} {p : Fin n → Space} {x : Space}

def offset (p : Fin n → Space) (x : Space) (i : Fin n) :=
  ∑ j, mass p x j * dist (p j) (p i)

def height (p : Fin n → Space) (x : Space) (i : Fin n) :=
  total p x * rad p x + offset p x i

def upper (p : Fin n → Space) (x : Space) (i : Fin n) := height p x i / total p x

variable [NeZero n]

theorem mean (off : ∀ i, x ≠ p i) :
    (∑ i, mass p x i * dist x (p i)) ≤ total p x * rad p x := by
  have rp := pos off
  have each (i) (_ : i ∈ univ) : 2*rad p x * (mass p x i * dist x (p i)) ≤
      mass p x i * rad p x ^ 2 + mass p x i * dist x (p i)^2 := by
    linarith only [mul_nonneg (mass_pos off i).le (sq_nonneg (rad p x - dist x (p i)))]
  have pay := sum_le_sum each
  rw [← mul_sum,sum_add_distrib,← sum_mul] at pay
  change _ ≤ total p x * rad p x ^ 2 + moment p x at pay
  rw [← square off] at pay
  apply le_of_mul_le_mul_left _ rp
  linarith only [pay]

theorem bounds (off : ∀ i, x ≠ p i) (i : Fin n) :
    dist x (p i) ≤ upper p x i ∧ upper p x i ≤ dist x (p i) + 4*gap p x := by
  have tp := total_pos off
  have le := mean off
  rw [upper,height,le_div_iff₀ tp,div_le_iff₀ tp]
  constructor
  · have each (j) (_ : j ∈ univ) : mass p x j * dist x (p i) ≤
        mass p x j * dist x (p j) + mass p x j * dist (p j) (p i) :=
      (mul_le_mul_of_nonneg_left (dist_triangle x (p j) (p i)) (mass_pos off j).le).trans_eq
        (mul_add ..)
    rw [mul_comm]
    exact (show total p x * dist x (p i) ≤ _ by
      have h := sum_le_sum each
      rw [← sum_mul,sum_add_distrib] at h
      exact h.trans (add_le_add_left le _))
  have each (j) (_ : j ∈ univ) : mass p x j * dist (p j) (p i) ≤
      mass p x j * dist x (p j) + mass p x j * dist x (p i) :=
    (mul_le_mul_of_nonneg_left (dist_triangle_left (p j) (p i) x)
      (mass_pos off j).le).trans_eq (mul_add ..)
  have h := sum_le_sum each
  rw [sum_add_distrib,← sum_mul] at h
  change offset p x i ≤ _ + total p x * dist x (p i) at h
  linarith only [h,le,mul_le_mul_of_nonneg_left (JointGlobalRadius.compare off).2 tp.le]

theorem upper_pos (off : ∀ i, x ≠ p i) (i : Fin n) : 0 < upper p x i :=
  (dist_pos.mpr (off i)).trans_le (bounds off i).1

theorem height_pos (off : ∀ i, x ≠ p i) (i : Fin n) : 0 < height p x i :=
  (zero_mul (total p x)) ▸ (lt_div_iff₀ (total_pos off)).mp (upper_pos off i)

theorem defect (off : ∀ i, x ≠ p i) (i : Fin n) :
    let u := 1 - dist x (p i)^2 / upper p x i ^ 2
    0 ≤ u ∧ u ≤ 24/25 ∧ u ≤ 8 * gap p x / dist x (p i) := by
  have dp := dist_pos.mpr (off i)
  have up := upper_pos off i
  obtain ⟨lo,hi⟩ := bounds off i
  have gp := gap_pos off
  have rel : upper p x i ≤ 5 * dist x (p i) := by linarith only [hi,nearest p x i]
  dsimp only
  refine ⟨sub_nonneg.mpr ((div_le_one (by positivity)).mpr (pow_le_pow_left₀ dp.le lo _)),?_,?_⟩
  · rw [sub_le_comm,le_div_iff₀ (by positivity)]
    linarith only [pow_le_pow_left₀ up.le rel 2]
  rw [sub_le_comm,le_div_iff₀ (by positivity),sub_mul,one_mul,sub_le_comm]
  have diff := mul_le_mul
    (show upper p x i - dist x (p i) ≤ 4 * gap p x by linarith)
    (show upper p x i + dist x (p i) ≤ 2 * upper p x i by linarith)
    (by positivity) (by positivity)
  rw [div_mul_eq_mul_div,le_div_iff₀ dp]
  rw [mul_comm,← sq_sub_sq] at diff
  linarith only [mul_le_mul_of_nonneg_right diff dp.le,
    mul_le_mul_of_nonneg_left lo (show 0 ≤ 8 * gap p x * upper p x i by
      positivity)]

end
end Max.Hypotheses.PolyMax.Scratch.Diagonal.JointGlobalScale

import Max.Hypotheses.PolyMax.Scratch.Diagonal.JointOrderFamily

/-! # A common coordinate for the visible signed transfers

The two-by-two minors of the matrix of Cramer responses are multiples
of the *original* spatial determinant. Choose the largest entry once.
Every response above the visibility threshold then has at least half
that threshold in this one coordinate.
-/
namespace Max.Hypotheses.PolyMax.Scratch.Diagonal.JointOrderPivot

open Electrostatics Conditioned SignSpread.EventModel JointMixedSliceMap JointMixedLinear
open JointMixedRegularTest JointOrderSpread Finset
open scoped Classical
set_option autoImplicit false
noncomputable section

variable {A : Mat} {k l : Axis} {u v : Space} {L D : ℝ} {m n : ℕ}

theorem columns (f : Axis → ℝ) (hi : ∀ i j, |A i j| ≤ f j) :
    |A.det| ≤ 6 * f 0 * f 1 * f 2 := by
  have nn (i) := (abs_nonneg _).trans (hi 0 i)
  have triple (i j k : Axis) : |A i 0 * A j 1 * A k 2| ≤ f 0 * f 1 * f 2 := by
    simp only [abs_mul]
    exact mul_le_mul (mul_le_mul (hi _ _) (hi _ _) (abs_nonneg _) (nn _))
      (hi _ _) (abs_nonneg _) (mul_nonneg (nn _) (nn _))
  rw [Matrix.det_fin_three,abs_le]
  constructor <;> linarith only [abs_le.mp (triple 0 1 2),abs_le.mp (triple 0 2 1),
    abs_le.mp (triple 1 0 2),abs_le.mp (triple 1 2 0),abs_le.mp (triple 2 0 1),
    abs_le.mp (triple 2 1 0)]

private theorem two (ne : k ≠ l) (hi : ∀ i j, |A i j| ≤ L) (hu : ‖u‖ ≤ 1) (hv : ‖v‖ ≤ 1) :
    |(replace l (replace k A u) v).det| ≤ 6 * L := by
  let f (j : Axis) := if j = l ∨ j = k then (1:ℝ) else L
  refine (columns f ?_).trans_eq ?_
  · intro i j
    simp only [replace,Matrix.updateCol_apply,f]
    split_ifs <;> grind [coord_le]
  dsimp only [f]
  fin_cases k <;> fin_cases l <;> try exact (ne rfl).elim
  all_goals norm_num [Axis,Fin.ext_iff]

set_option maxHeartbeats 1000000 in
theorem exchange (ne : k ≠ l) (A : Mat) (u v : Space) :
    read A k u * read A l v - read A l u * read A k v =
      A.det * (replace l (replace k A u) v).det := by
  fin_cases k <;> fin_cases l <;> try exact (ne rfl).elim
  all_goals
    simp only [read_eq,replace,Matrix.det_fin_three,Matrix.updateCol_apply]
    norm_num [Axis,Fin.ext_iff]
    ring

theorem cross (k l : Axis) (hi : ∀ i j, |A i j| ≤ L) (hu : ‖u‖ ≤ 1) (hv : ‖v‖ ≤ 1) :
    |read A k u * read A l v - read A l u * read A k v| ≤ |A.det| * (6 * L) := by
  by_cases e : k = l
  · have lo := (abs_nonneg _).trans (hi 0 0)
    rw [e,sub_self,abs_zero]
    positivity
  rw [exchange e,abs_mul]
  exact mul_le_mul_of_nonneg_left (two e hi hu hv) (abs_nonneg _)

private theorem large {a b c d : ℝ} (pos : 0 < D) (a₀ : D ≤ |a|) (b₀ : D ≤ |b|)
    (max : |c| ≤ |a|) (small : |a*b-c*d| ≤ D^2 / 2) : D/2 ≤ |d| := by
  have lo := (abs_sub_abs_le_abs_sub _ _).trans small
  rw [abs_mul,abs_mul] at lo
  apply le_of_mul_le_mul_left _ (pos.trans_le a₀)
  nlinarith only [lo,mul_le_mul_of_nonneg_right max (abs_nonneg d),
    mul_le_mul_of_nonneg_left a₀ pos.le,mul_le_mul_of_nonneg_left b₀ (abs_nonneg a)]

theorem common (V : Fin n → Space) [NeZero n] (hi : ∀ i j, |A i j| ≤ L)
    (norm : ∀ i, ‖V i‖ ≤ 1) (pos : 0 < D) (low : |A.det| * (6*L) ≤ D^2/2) :
    ∃ k : Axis, ∀ i l, D ≤ |read A l (V i)| → D/2 ≤ |read A k (V i)| := by
  let val (z : Fin n × Axis) := |read A z.2 (V z.1)|
  obtain ⟨⟨j,k⟩,_,best⟩ := exists_max_image univ val univ_nonempty
  refine ⟨k,?_⟩
  intro i l seen
  exact large pos (seen.trans (best (i,l) (mem_univ _))) seen (best (j,l) (mem_univ _))
    ((cross k l hi (norm j) (norm i)).trans low)

theorem mono {a b : ℕ} (h : a ≤ b) : tol b ≤ tol a :=
  inv_anti₀ (by positivity) (pow_le_pow_right₀ (by norm_num) h)

theorem fee {s : ℝ} (hs : 0 < s) (low : |A.det| ≤ tol (2*m+6) * s^3) :
    |A.det| * (6 * (4*s)) ≤ (tol m * s^2)^2/2 := by
  have eq : tol (2*m+6) = (tol m)^2/64 := by
    rw [tol,tol,pow_add,mul_comm 2 m,pow_mul,mul_inv,inv_pow]
    norm_num
    ring
  rw [eq] at low
  apply (mul_le_mul_of_nonneg_right low (show 0 ≤ 6*(4*s) by positivity)).trans
  nlinarith only [show 0 ≤ (tol m)^2 * s^4 by positivity]

theorem half (m : ℕ) : tol (m+1) = tol m / 2 := by
  rw [tol,tol,pow_succ,mul_inv,div_eq_mul_inv]

end
end Max.Hypotheses.PolyMax.Scratch.Diagonal.JointOrderPivot

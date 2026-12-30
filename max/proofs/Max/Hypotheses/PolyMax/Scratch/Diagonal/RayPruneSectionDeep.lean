import Max.Hypotheses.PolyMax.Scratch.Diagonal.RayPruneSectionInterval

/-! # Strict location of a nonflat observation outside the grid

Use the very same off-band hypothesis for the last inner distance,
the first outer distance and the load crossover. The two spare bits
make both faces strict at the observed point.
-/
namespace Max.Hypotheses.PolyMax.Scratch.Diagonal.RayPruneSectionDeep

open RaySplit RayCrossover RayLengths RayPruneSectionWide RayPruneSectionInterval
open Resolution.SplitScale JointTailGrid RayPruneSectionOffband Finset

set_option autoImplicit false
noncomputable section

variable {n M : ℕ} {p : Fin n → Space} {q : Fin n → ℝ}
  {x : Space} {i j : Fin n} {r d : ℝ}

theorem loaded (hq : q i ≠ 0) (j : Fin n) : 0 < load q (group p i j) := by
  have mem : i ∈ group p i j := mem_filter.mpr ⟨mem_univ _,by rw [dist_self]; positivity⟩
  exact sum_pos' (fun _ _ => abs_nonneg _) ⟨i,mem,abs_pos.mpr hq⟩

theorem inner (rp : 0 < r) (dp : 0 ≤ d) (le : d ≤ r)
    (small : 2^(M+33) * tail r d ≤ 1) : depth M * d < r := by
  rw [RayCrossover.small rp dp le,← mul_div_assoc,div_le_iff₀ rp,one_mul,
    show M+33 = M+31+2 by omega,pow_add _ (M+31)] at small
  unfold depth
  linarith only [rp,small]

theorem outer (rp : 0 < r) (le : r ≤ d)
    (small : 2^(M+33) * tail r d ≤ 1) : depth M * r < d := by
  rw [RayCrossover.flip] at small
  exact inner (rp.trans_le le) rp.le le small

variable [NeZero n]

theorem start (hq : q i ≠ 0) (out : ¬ band p q M x) (near : gap p x = dist x (p i))
    (lay : Layout p x (p i) (group p i j))
    (dominant : (2:ℝ)^(M+33)*(load q (group p i j)/dist x (p i)^2) ≤
      dist x (p i)*grade p q (p i) (group p i j)) :
    Active p q i j ∧ left p q i j M < dist x (p i) ∧ dist x (p i) < right p i j M := by
  have rp := lay.pos
  have ap := loaded (p := p) hq j
  have hi := (le_mul_of_one_le_left (by positivity) (show (1:ℝ) ≤ 2^(M+33) from
    one_le_pow₀ (by norm_num))).trans dominant
  have bp : 0 < grade p q (p i) (group p i j) :=
    pos_of_mul_pos_right ((div_pos ap (pow_pos rp 2)).trans_le hi) rp.le
  have ok : Active p q i j := ⟨ap,bp⟩
  refine ⟨ok,max_lt_iff.mpr ⟨?_,?_⟩,?_⟩
  · have h := lay.near j (mem_filter.mpr ⟨mem_univ _,le_rfl⟩)
    have small := remote out near (j,0)
    change 2^(M+33) * tail (dist x (p i)) (dist (p i) (p j)) ≤ 1 at small
    have near : dist (p i) (p j) ≤ dist x (p i) := by
      by_contra! lt
      have gt := outer rp lt.le small
      have ge : 4 ≤ depth M := by
        unfold depth
        exact (show (4:ℝ) = 2^2 by norm_num).trans_le
          (pow_le_pow_right₀ (by norm_num) (by omega))
      linarith only [gt,h,mul_le_mul_of_nonneg_right ge rp.le]
    exact (mul_le_mul_of_nonneg_right (big M) dist_nonneg).trans_lt
      (inner rp dist_nonneg near small)
  · refine inner rp (RayLengths.nonneg ..) ?_ (remote out near (j,1))
    apply le_of_pow_le_pow_left₀ (by decide : (3:ℕ) ≠ 0) rp.le
    rw [cubic_eq ok,div_le_iff₀ bp]
    rw [div_le_iff₀ (by positivity)] at hi
    linarith only [hi]
  obtain ⟨k,hk,eq⟩ := RayPruneSectionInterval.next ok
  rw [right,lt_div_iff₀' (pos M),eq]
  exact outer rp (by linarith only [rp,lay.far k hk]) (remote out near (k,0))

end
end Max.Hypotheses.PolyMax.Scratch.Diagonal.RayPruneSectionDeep

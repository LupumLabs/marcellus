import Max.Hypotheses.PolyMax.Sheet.Orthant.Expansion

/-! # Detecting the positive graph by four polynomial signs

Use strict positivity, with value minus one for a tie. The outer
sign of the moment masks all ties of the radical margin. Ties in the
radical elimination itself require no generic position assumption.
-/

namespace Max.Hypotheses.PolyMax.Sheet.Orthant

open Relative
open Bidegree (Degree)

set_option autoImplicit false
noncomputable section

/-- Sign with the closed negative half-line assigned to minus one. -/
def strict (x : ℝ) : ℝ := if 0 < x then 1 else -1

private theorem radical {a b d : ℝ} (hd : 0 < d) (nz : a+d*b ≠ 0) :
    2 * strict (a+d*b) = strict a + strict b +
      strict (a^2-d^2*b^2) * (strict a - strict b) := by
  have prod : a^2-d^2*b^2 = (a+d*b)*(a-d*b) := by ring
  rw [prod]
  by_cases ha : 0 < a
  · by_cases hb : 0 < b
    · simp [strict,ha,hb,add_pos ha (mul_pos hd hb)]
      norm_num
    have pos : 0 < a-d*b := sub_pos.mpr ((mul_nonpos_of_nonneg_of_nonpos hd.le
      (le_of_not_gt hb)).trans_lt ha)
    rcases nz.lt_or_gt with h|h
    · norm_num [strict,ha,hb,h.not_gt,(mul_neg_of_neg_of_pos h pos).not_gt]
    norm_num [strict,ha,hb,h,mul_pos h pos]
  by_cases hb : 0 < b
  · have neg : a-d*b < 0 := sub_neg.mpr ((le_of_not_gt ha).trans_lt (mul_pos hd hb))
    rcases nz.lt_or_gt with h|h
    · norm_num [strict,ha,hb,h.not_gt,mul_pos_of_neg_of_neg h neg]
    norm_num [strict,ha,hb,h,(mul_neg_of_pos_of_neg h neg).not_gt]
  have nonpos := add_nonpos (le_of_not_gt ha)
    (mul_nonpos_of_nonneg_of_nonpos hd.le (le_of_not_gt hb))
  norm_num [strict,ha,hb,nonpos.not_gt]

variable {n : ℕ} {p : Fin n → Space} {t : ℝ}

/-- Four polynomial evaluations suffice, even when some auxiliary tests vanish. -/
theorem detector (p : Fin n → Space) (ht : 0 < t) (j : Fin n) :
    let k := exponent n
    ∃ T A B C : Point j → ℝ, T ∈ block j (0,k) ∧ A ∈ block j (k,4*k) ∧
      B ∈ block j (k,4*k) ∧ C ∈ block j (2*k+1,8*k) ∧
      ∀ (s : Signs n) (x : Space), let z := lift p j t s x
      8 * (if ∀ i, 0 < v j z i then (1:ℝ) else 0) =
        (1 + strict (T z)) * (2 + strict (A z) + strict (B z) +
        strict (C z) * strict (A z) - strict (C z) * strict (B z)) := by
  letI : NeZero n := ⟨(Fin.pos j).ne'⟩
  obtain ⟨A,B,da,db,rel⟩ := expand p t j
  let k := exponent n
  let C (z : Point j) := A z^2 - D p j t z j * B z^2
  have ds : 2 • ((k,4*k) : Degree) ≤ (2*k+1,8*k) := by
    constructor <;> simp
    omega
  have dt : ((1,0) : Degree) + 2 • ((k,4*k) : Degree) = (2*k+1,8*k) := by
    ext <;> simp <;> omega
  have dc : C ∈ block j (2*k+1,8*k) :=
    (block j _).sub_mem (Bidegree.mono ds (Bidegree.pow da 2))
      (mul_mem (square_row j) (Bidegree.pow db 2) dt)
  refine ⟨_,A,B,C,total_mem j,da,db,dc,?_⟩
  intro s x
  let z := lift p j t s x
  let d := Real.sqrt (Soft.square p t x j)
  have sq : d^2 = D p j t z j := by
    rw [D_lift]
    exact Real.sq_sqrt (Soft.square_pos p ht.ne' x j).le
  have tri : Triangle (separation p) d (v j z) := triangle ht s x
  have rr := rel z d sq
  by_cases tt : 0 < total (v j z)
  · have hit : strict (total (v j z)) = 1 := if_pos tt
    by_cases hy : ∀ i, 0 < v j z i
    · have pos := (positive tri hy).2
      rw [rr] at pos
      have h := radical tri.pos pos.ne'
      rw [sq,show strict (A z + d*B z) = 1 from if_pos pos] at h
      dsimp only
      rw [if_pos hy,hit]
      unfold C
      linarith
    have neg := negative tri tt hy
    rw [rr] at neg
    have h := radical tri.pos neg.ne
    rw [sq,show strict (A z + d*B z) = -1 from if_neg neg.not_gt] at h
    dsimp only
    rw [if_neg hy,hit]
    unfold C
    linarith
  have miss : ¬∀ i, 0 < v j z i := fun hy => tt (positive tri hy).1
  have lost : strict (total (v j z)) = -1 := if_neg tt
  dsimp only
  rw [if_neg miss,lost]
  ring

end
end Max.Hypotheses.PolyMax.Sheet.Orthant

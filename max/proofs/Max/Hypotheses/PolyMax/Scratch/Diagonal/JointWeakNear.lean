import Max.Hypotheses.PolyMax.Scratch.Diagonal.RayShift

/-! # Uniform positive separation in the bounded part of an array

Use the minimum of finitely many direction-free separation ratios.
Its power 2(n−1) pays for the two external nodes at each other
site. Summing the single-site bounds recovers the unsigned scale
without a minimum-charge factor.
-/
namespace Max.Hypotheses.PolyMax.Scratch.Diagonal.JointWeakNear

open Electrostatics RayRationalFrame RayShiftPivot RayShiftChoice RayShiftNodes
open RayShiftTransport Resolution.SplitScale Finset
open Conditioned (slope)
open scoped Classical

set_option autoImplicit false
noncomputable section

variable {n : ℕ} [NeZero n] {p : Fin n → Space} {q : Fin n → ℝ}
  {a : Key n} {x : Space} {R b : ℝ}

def base (p : Fin n → Space) (R : ℝ) (t : Fin n × Fin n × Fin n) :=
  if t.2.1 = t.2.2 then (1:ℝ) else
    dist (p t.2.1) (p t.2.2) /
      (4096 * n * RayShiftGrid.price n * (R + max (dist (p t.1) (p t.2.1))
        (dist (p t.1) (p t.2.2))))

def FitsBase (p : Fin n → Space) (R b : ℝ) := ∀ t, b ≤ base p R t

def weight (n : ℕ) (b : ℝ) := (b^2)^(n-1) / (1280000*n)

theorem pos (bp : 0 < b) : 0 < weight n b := by
  have hn : 0 < (n:ℝ) := by exact_mod_cast NeZero.pos n
  unfold weight
  positivity

theorem pick (hp : Function.Injective p) (rp : 0 < R) :
    ∃ b, 0 < b ∧ FitsBase p R b := by
  obtain ⟨t,_,ht⟩ := exists_min_image univ (base p R) univ_nonempty
  refine ⟨base p R t,?_,fun j => ht j (mem_univ _)⟩
  unfold base
  split
  · exact zero_lt_one
  next ne =>
    have := RayShiftChoice.paid n
    have hn : 0 < (n:ℝ) := by exact_mod_cast NeZero.pos n
    exact div_pos (dist_pos.mpr (hp.ne ne)) (by positivity)

theorem pairs (h : Ready p q a x) (hb : FitsBase p R b)
    (inside : gap p x ≤ R) (i j : Fin n) (ne : i ≠ j) :
    b ≤ apart p x i j := by
  have e := hb (a.1.1,i,j)
  simp only [base,if_neg ne] at e
  have pos := RayShiftMetric.positive h.cone i j
  have pp := RayShiftChoice.paid n
  have hn : 0 < (n:ℝ) := by exact_mod_cast NeZero.pos n
  rw [nearest_eq h.cone] at inside
  refine e.trans (div_le_div_of_nonneg_left dist_nonneg (by positivity) ?_)
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  exact max_le ((dist_triangle ..).trans (add_le_add inside (le_max_left ..)))
    ((dist_triangle ..).trans (add_le_add inside (le_max_right ..)))

theorem guard (h : Ready p q a x) (bp : 0 < b) (hb : FitsBase p R b)
    (inside : gap p x ≤ R) (i : Fin n) :
    (b^2)^(n-1) ≤ RayShiftMask.guard p x i (univ.erase i) := by
  have e : (univ.erase i).card = n-1 := by simp
  rw [← e,← prod_const,RayShiftMask.guard]
  exact prod_le_prod (fun _ _ => sq_nonneg _) fun j hj =>
    pow_le_pow_left₀ bp.le (pairs h hb inside i j (mem_erase.mp hj).1.symm) _

theorem near (h : Ready p q a x) (choice : Chosen p a.1 x (shift a))
    (bp : 0 < b) (hb : FitsBase p R b) (inside : gap p x ≤ R) :
    weight n b * (gap p x * slope p q x) ≤ pivot p q a x := by
  have gp := (nearest_eq h.cone).trans_gt (rpos h.cone a.1.1)
  have hi (i) (_ : i ∈ univ) : (b^2)^(n-1) * (gap p x * (|q i| / dist x (p i)^3)) ≤
      1280000 * pivot p q a x := by
    have w := RayShiftMoment.physical h.cone choice (ceiling h) i
    have lb := guard h bp hb inside i
    have t := (mul_le_mul_of_nonneg_left lb
      (show 0 ≤ gap p x * |q i| / (1280000 * dist x (p i)^3) by positivity)).trans w
    rw [mul_comm (1280000:ℝ),← div_le_iff₀ (by norm_num)]
    apply le_trans _ t
    exact le_of_eq (by ring)
  have s := sum_le_sum hi
  rw [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,← mul_sum,← mul_sum] at s
  have hn : 0 < (n:ℝ) := by exact_mod_cast NeZero.pos n
  rw [weight,div_mul_eq_mul_div,div_le_iff₀ (by positivity),Conditioned.slope]
  exact s.trans_eq (by ring)

end
end Max.Hypotheses.PolyMax.Scratch.Diagonal.JointWeakNear

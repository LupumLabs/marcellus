import Max.Hypotheses.PolyMax.ComplexDegree.Angular.Direction
import Max.Hypotheses.PolyMax.ComplexDegree.Angular.Rounding

/-! # Collisions of rounded directions -/

namespace Max.Hypotheses.PolyMax.ComplexDegree.Angular

open Filter Topology
open Annulus ComplexRoots

set_option autoImplicit false
noncomputable section

open Finset

abbrev Choice := Fin 3 × Threshold
abbrev Bin := (Fin 3 → Bool) × Bool

def octant (u : Space) (i : Fin 3) := decide (0 ≤ u i)

/-- Keep the octant and one comparison of squared coordinates. -/
def bin (b : Choice) (u : Space) : Bin :=
  (octant u,decide (b.2.val ≤ (u b.1)^2))

private def chance (u v : Space) (j : Fin 3) :=
  if octant u = octant v then 1 - |(u j)^2 - (v j)^2| else (0 : ℝ)

private theorem same_sign {u v : Space} (h : octant u = octant v) (i : Fin 3) :
    (u i - v i)^2 ≤ |(u i)^2 - (v i)^2| := by
  have eq : 0 ≤ u i ↔ 0 ≤ v i := by simpa [octant] using congrFun h i
  have sign : 0 ≤ u i * v i := by
    by_cases h : 0 ≤ u i
    · exact mul_nonneg h (eq.mp h)
    exact mul_nonneg_of_nonpos_of_nonpos (le_of_not_ge h) (le_of_not_ge (mt eq.mpr h))
  rw [show (u i)^2 - (v i)^2 = (u i - v i) * (u i + v i) by ring,abs_mul,← sq_abs,sq]
  have le : |u i - v i| ≤ |u i + v i| := sq_le_sq.mp (by nlinarith)
  exact mul_le_mul_of_nonneg_left le (abs_nonneg _)

private theorem chance_le {x y a b : Space} (ab : a ≠ b) (xa : x ≠ a) (xb : x ≠ b)
    (ya : y ≠ a) (yb : y ≠ b) :
    (∑ j, chance (direction x a b) (direction y a b) j) ≤
      3 * ((1 + cosine x y a b)/2) := by
  by_cases eq : octant (direction x a b) = octant (direction y a b)
  · simp only [chance,eq,if_true,sum_sub_distrib,sum_const,card_univ,Fintype.card_fin,
      nsmul_eq_mul,Nat.cast_ofNat]
    have le := sum_le_sum (s := univ) fun i _ => same_sign eq i
    rw [spread ab xa xb ya yb] at le
    linarith [(abs_le.mp (cosine_bounds x y a b)).2]
  simp only [chance,eq,if_false,sum_const_zero]
  linarith [(abs_le.mp (cosine_bounds x y a b)).1]

private theorem bounded {u : Space} (hu : ‖u‖ = 1) (i : Fin 3) : u i ^2 ≤ 1 := by
  have le : |u i| ≤ 1 := by simpa [Real.norm_eq_abs,hu] using PiLp.norm_apply_le u i
  simpa using pow_le_pow_left₀ (abs_nonneg _) le 2

variable {ι : Type*} [Fintype ι]

private theorem choose_threshold (u v : ι → Space) (hu : ∀ i, ‖u i‖ = 1) (hv : ∀ i, ‖v i‖ = 1)
    (w : ι → ℝ) (j : Fin 3) :
    ∃ t : Threshold,
      (∑ i, w i * (if bin (j,t) (u i) = bin (j,t) (v i) then 1 else 0)) ≤
        ∑ i, w i * chance (u i) (v i) j := by
  let f i := (u i j)^2
  let g i := (v i j)^2
  let r (i : ι) := if octant (u i) = octant (v i) then w i else 0
  obtain ⟨t,ht,le⟩ := threshold (fun i => min (f i) (g i)) (fun i => max (f i) (g i)) r
    fun i => ⟨le_min (sq_nonneg _) (sq_nonneg _),min_le_max,
      max_le (bounded (hu i) _) (bounded (hv i) _)⟩
  let b : Choice := (j,⟨t,ht⟩)
  have val (i) : w i * (if bin b (u i) = bin b (v i) then 1 else 0) =
      r i - r i * (if min (f i) (g i) < t ∧ t ≤ max (f i) (g i) then 1 else 0) := by
    by_cases eq : octant (u i) = octant (v i)
    · simp only [r,b,bin,Prod.mk.injEq,eq,true_and,if_true,decide_eq_decide]
      change w i * (if t ≤ f i ↔ t ≤ g i then 1 else 0) = _
      simp only [min_lt_iff,le_max_iff]
      by_cases left : t ≤ f i <;> by_cases right : t ≤ g i <;>
        simp [left,right,lt_iff_not_ge]
    simp [r,b,bin,eq]
  have mean (i) : w i * chance (u i) (v i) j =
      r i - r i * (max (f i) (g i) - min (f i) (g i)) := by
    have gap : max (f i) (g i) - min (f i) (g i) = |f i - g i| := by
      rcases le_total (f i) (g i) with l|l
      · rw [max_eq_right l,min_eq_left l,abs_sub_comm,abs_of_nonneg (sub_nonneg.mpr l)]
      rw [max_eq_left l,min_eq_right l,abs_of_nonneg (sub_nonneg.mpr l)]
    rw [gap]
    unfold chance r f g
    split <;> ring
  refine ⟨⟨t,ht⟩,?_⟩
  change (∑ i, w i * (if bin b (u i) = bin b (v i) then 1 else 0)) ≤ _
  simp_rw [val,mean,sum_sub_distrib]
  exact sub_le_sub_left le _

theorem choose_bin {a b : Space} (ab : a ≠ b) (x y : ι → Space)
    (xa : ∀ i, x i ≠ a) (xb : ∀ i, x i ≠ b) (ya : ∀ i, y i ≠ a) (yb : ∀ i, y i ≠ b)
    (w : ι → ℝ) (hw : ∀ i, 0 ≤ w i) :
    ∃ t : Choice,
      (∑ i, w i * (if bin t (direction (x i) a b) = bin t (direction (y i) a b) then 1 else 0)) ≤
        ∑ i, w i * ((1 + cosine (x i) (y i) a b)/2) := by
  let u i := direction (x i) a b
  let v i := direction (y i) a b
  have some : ∃ j, (∑ i, w i * chance (u i) (v i) j) ≤
      ∑ i, w i * ((1 + cosine (x i) (y i) a b)/2) := by
    by_contra! bad
    have lt := sum_lt_sum_of_nonempty (univ_nonempty (α := Fin 3)) (fun j _ => bad j)
    rw [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,Nat.cast_ofNat,mul_sum,sum_comm] at lt
    apply lt.not_ge
    apply sum_le_sum
    intro i _
    rw [← mul_sum,mul_left_comm]
    exact mul_le_mul_of_nonneg_left (chance_le ab (xa i) (xb i) (ya i) (yb i)) (hw i)
  obtain ⟨j,hj⟩ := some
  obtain ⟨t,le⟩ := choose_threshold u v (fun i => unit ab (xa i) (xb i))
    (fun i => unit ab (ya i) (yb i)) w j
  exact ⟨(j,t),le.trans hj⟩

end
end Max.Hypotheses.PolyMax.ComplexDegree.Angular

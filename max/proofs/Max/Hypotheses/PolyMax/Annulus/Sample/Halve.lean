import Max.Hypotheses.PolyMax.Annulus.Sample.Motion
import Max.Hypotheses.PolyMax.Annulus.Ordering

/-! # Halving a simultaneous low-crossing path -/

namespace Max.Hypotheses.PolyMax.Annulus.Sample

open Filter Topology
open scoped ComplexConjugate

set_option autoImplicit false
noncomputable section

open Finset Path

variable {n : ℕ}

private def evenEdge (n : ℕ) : Fin (n/2) ↪ Fin (n-1) where
  toFun i := ⟨2*i.val, by omega⟩
  inj' i j h := Fin.ext (Nat.eq_of_mul_eq_mul_left (by decide : 0 < 2)
    (congrArg (@Fin.val (n-1)) h))

private def left (n : ℕ) : Fin (n/2) ↪ Fin n where
  toFun i := src (evenEdge n i)
  inj' _ _ h := (evenEdge n).injective (Fin.ext (congrArg (@Fin.val n) h))

private def right (n : ℕ) : Fin (n/2) ↪ Fin n where
  toFun i := dst (evenEdge n i)
  inj' _ _ h := (evenEdge n).injective (Fin.ext (Nat.succ.inj (congrArg (@Fin.val n) h)))

private theorem remainder {f : Fin n → ℝ} (lo : ∀ i, 0 ≤ f i) (hi : ∀ i, f i ≤ 1) :
    |(∑ i, f i) - ((∑ i, f (left n i)) + ∑ i, f (right n i))| ≤ 1 := by
  let s := univ.image (left n)
  let v := univ.image (right n)
  have dis : Disjoint s v := by
    rw [disjoint_left]
    intro i h g
    obtain ⟨j,_,rfl⟩ := mem_image.mp h
    obtain ⟨k,_,e⟩ := mem_image.mp g
    have : 2*k.val + 1 = 2*j.val := congrArg Fin.val e
    omega
  have sz : (s ∪ v)ᶜ.card ≤ 1 := by
    rw [card_compl,card_union_of_disjoint dis]
    simp only [s,v,card_image_of_injective _ (left n).injective,
      card_image_of_injective _ (right n).injective,card_univ,Fintype.card_fin]
    omega
  have split : (∑ i, f (left n i)) + ∑ i, f (right n i) = ∑ i ∈ s ∪ v, f i := by
    rw [sum_union dis,sum_image (left n).injective.injOn,sum_image (right n).injective.injOn]
  rw [split,← sum_add_sum_compl (s ∪ v) f,add_sub_cancel_left,
    abs_of_nonneg (sum_nonneg fun i _ => lo i)]
  refine le_trans (sum_le_sum fun i _ => hi i) ?_
  rw [sum_const,nsmul_eq_mul,mul_one]
  exact_mod_cast sz

private theorem difference (f : Fin n → ℝ) :
    |(∑ i, f (left n i)) - ∑ i, f (right n i)| ≤
      ∑ i, |f (src i) - f (dst i)| := by
  rw [← sum_sub_distrib]
  refine (abs_sum_le_sum_abs ..).trans ?_
  have le := sum_le_univ_sum_of_nonneg (s := univ.image (evenEdge n))
    (fun i => abs_nonneg (f (src i) - f (dst i)))
  rw [sum_image (evenEdge n).injective.injOn] at le
  exact le

private theorem halve (hn : 2 ≤ n) (v : Fin n → ℝ) (t : ℝ) :
    |average (above v t) - average (above v t ∘ left n)| ≤
      ((crossings {i | v i ≤ t}:ℝ) + 2)/n := by
  classical
  let f := above v t
  have lo (i) : 0 ≤ f i := by unfold f above; split <;> norm_num
  have hi (i) : f i ≤ 1 := by unfold f above; split <;> norm_num
  have step : (∑ i, |f (src i) - f (dst i)|) = (crossings {i | v i ≤ t}:ℝ) := by
    rw [crossings,card_filter,Nat.cast_sum]
    refine sum_congr rfl fun i _ => ?_
    simp only [Set.mem_setOf_eq,← not_lt, f,above]
    by_cases a : t < v (src i) <;> by_cases b : t < v (dst i) <;>
      simp [a,b]
  have diff := difference f
  rw [step] at diff
  have rem := remainder lo hi
  let y := average (f ∘ left n)
  have hp : 0 < n/2 := by omega
  have h : 0 ≤ y ∧ y ≤ 1 :=
    average_bounds hp (fun i => lo _) (fun i => hi _)
  have eq : ((n/2:ℕ):ℝ)*y = ∑ i, f (left n i) := by
    unfold y average
    rw [mul_inv_cancel_left₀ (by positivity)]
    rfl
  have low : 2 * ((n/2:ℕ):ℝ) ≤ n := by exact_mod_cast (show 2*(n/2) ≤ n by omega)
  have up : (n:ℝ) ≤ 2 * ((n/2:ℕ):ℝ) + 1 := by
    exact_mod_cast (show n ≤ 2*(n/2)+1 by omega)
  have pos : 0 < (n:ℝ) := by exact_mod_cast (show 0 < n by omega)
  change |average f - y| ≤ _
  rw [le_div_iff₀ pos,← abs_of_pos pos,← abs_mul,sub_mul,
    average,mul_comm _ (n:ℝ),mul_inv_cancel_left₀ pos.ne']
  rw [abs_le] at diff rem ⊢
  constructor <;> linarith only [diff,rem,eq,h.2,mul_le_mul_of_nonneg_right low h.1,
    mul_le_mul_of_nonneg_right up h.1]

/-- Retain the first endpoint of each disjoint consecutive pair. -/
theorem half {p : Fin n → Space} {e : Equiv.Perm (Fin n)} {k : ℕ}
    (hn : 2 ≤ n) (ord : Ordered p e k) :
    ∃ u : Fin (n/2) ↪ Fin n, Tracks p u (((k:ℝ)+2)/n) := by
  refine ⟨(left n).trans e.toEmbedding,?_⟩
  intro x t
  let v := fun i => ‖quad x (p i)‖
  have eq : average (above v t) = average (above (v ∘ e) t) :=
    congrArg ((n:ℝ)⁻¹ * ·) (Equiv.sum_comp e (above v t)).symm
  change |average (above v t) - average (above (v ∘ e) t ∘ left n)| ≤ _
  rw [eq]
  refine (halve hn (v ∘ e) t).trans ?_
  have le := ord {i | v i ≤ t} ⟨x,t,rfl⟩
  exact div_le_div_of_nonneg_right (add_le_add_left (Nat.cast_le.mpr le) _)
    (Nat.cast_nonneg _)

end
end Max.Hypotheses.PolyMax.Annulus.Sample

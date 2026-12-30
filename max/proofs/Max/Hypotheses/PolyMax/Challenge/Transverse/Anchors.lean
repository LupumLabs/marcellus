import Max.Hypotheses.PolyMax.Challenge.Transverse.Cover

/-! # Radii comparable to intersite distances

A transverse pair already controls the larger radius by its separation.
Only the smaller radius needs another anchor. This leaves three free
site labels in the bound based on the exact transverse record test.
-/

namespace Max.Hypotheses.PolyMax.Challenge.Transverse

open Electrostatics Record Set
open scoped RealInnerProductSpace

set_option autoImplicit false
noncomputable section

variable {n : ℕ} {p : Fin n → Space} {q : Fin n → ℝ}
    {i j : Fin n} {v : Space} {J : Type} [Fintype J] {x : J → Space}
    {B : ℕ → ℕ}

def Anchored (p : Fin n → Space) (v : Space) (i : Fin n) : Prop :=
  ∃ k, ‖p i-p k‖ / 2 ≤ ‖v-p i‖ ∧ ‖v-p i‖ ≤ 4 * ‖p i-p k‖

private def scale (p : Fin n → Space) (i j : Fin n) : ℝ :=
  if i = j then 1 else ‖p i-p j‖ / 2

private theorem scale_pos (hp : Function.Injective p) (i j : Fin n) : 0 < scale p i j := by
  unfold scale
  split
  · exact one_pos
  · exact half_pos (norm_pos_iff.mpr (sub_ne_zero.mpr (hp.ne ‹_›)))

private theorem in_scale (off : v ≠ p i) (lo : ‖p i-p j‖ / 2 ≤ ‖v-p i‖)
    (hi : ‖v-p i‖ ≤ 4 * ‖p i-p j‖) :
    scale p i j ≤ ‖v-p i‖ ∧ ‖v-p i‖ ≤ 8 * scale p i j := by
  have ne : i ≠ j := by
    rintro rfl
    simp only [sub_self,norm_zero,mul_zero] at hi
    exact (norm_pos_iff.mpr (sub_ne_zero.mpr off)).not_ge hi
  rw [scale,if_neg ne]
  exact ⟨lo,by linarith⟩

theorem RadiusTest.anchored (test : RadiusTest n B) (hn : 2 ≤ n) (hp : Function.Injective p)
    (hq : ∀ a, q a ≠ 0) (keep : (maxCount n : ℕ∞) ≤ (nondegenerateEquilibria q p).encard)
    (inj : Function.Injective x) (roots : ∀ k, Nondegenerate p q (x k))
    (cover : ∀ k, ∃ j, (∀ l, mass p q (x k) l ≤ mass p q (x k) j) ∧ Anchored p (x k) j) :
    Fintype.card J ≤ 2 * n^2 * B (n+2) := by
  have h := test.intervals hn hp hq keep inj roots (fun u : Fin n × Fin n => u.1)
    (fun u => scale p u.1 u.2) (fun _ => scale_pos hp _ _)
  suffices ∀ k, ∃ u : Fin n × Fin n, Radius p q (x k) u.1 (scale p u.1 u.2) by
    simpa [sq] using h this
  intro k
  obtain ⟨a,big,l,lo,hi⟩ := cover k
  exact ⟨(a,l),big,in_scale ((roots k).1.1 a) lo hi⟩

private theorem larger (off : v ≠ p j)
    (ang : |⟪axis p v j,v-p i⟫| < (15/16 : ℝ)*‖v-p i‖) :
    ‖p i-p j‖ / 2 ≤ max ‖v-p i‖ ‖v-p j‖ ∧ max ‖v-p i‖ ‖v-p j‖ ≤ 4 * ‖p i-p j‖ := by
  have rev : v-p j-(v-p i) = p i-p j := by abel
  have lo := norm_sub_le (v-p j) (v-p i)
  rw [rev] at lo
  have pos := norm_pos_iff.mpr (sub_ne_zero.mpr off)
  rw [axis,real_inner_smul_left,abs_mul,abs_inv,abs_of_pos pos,inv_mul_lt_iff₀ pos] at ang
  have dot := (le_abs_self _).trans_lt ang
  have eq := norm_sub_sq_real (v-p j) (v-p i)
  rw [rev] at eq
  constructor
  · linarith [le_max_left ‖v-p i‖ ‖v-p j‖,le_max_right ‖v-p i‖ ‖v-p j‖]
  · rw [max_le_iff]
    have sum := sq_nonneg (‖v-p i‖-‖v-p j‖)
    constructor <;> apply le_of_sq_le_sq _ (by positivity) <;>
      nlinarith only [dot,eq,sum,sq_nonneg ‖v-p i‖,sq_nonneg ‖v-p j‖]

private theorem ratio_range {a b u w : ℝ} (ha : 0 < a) (hb : 0 < b)
    (us : a ≤ u ∧ u ≤ 8*a) (ws : b ≤ w ∧ w ≤ 8*b) :
    ∃ d : Bool, let r := if d then a/b else a/b/8
                r*w ≤ u ∧ u ≤ 8*r*w := by
  have h₁ : a/b*w ≤ 8*a := by
    calc
      _ ≤ a/b*(8*b) := by gcongr; exact ws.2
      _ = 8*a := by field_simp
  have h₂ : a ≤ a/b*w := by
    calc
      a = a/b*b := by field_simp
      _ ≤ _ := by gcongr; exact ws.1
  rcases le_total (a/b*w) u with l|l
  · exact ⟨true,l,by simp; linarith [us.2]⟩
  · exact ⟨false,by simp; linarith [us.1],by simp; linarith⟩

private theorem both_scales (off : ∀ l, v ≠ p l)
    (ang : |⟪axis p v j,v-p i⟫| < (15/16 : ℝ)*‖v-p i‖)
    (anchor : (‖v-p i‖ ≤ ‖v-p j‖ ∧ Anchored p v i) ∨
      (‖v-p j‖ ≤ ‖v-p i‖ ∧ Anchored p v j)) :
    ∃ (k : Fin n) (d : Bool),
      (scale p i (if d then k else j) ≤ ‖v-p i‖ ∧ ‖v-p i‖ ≤ 8 * scale p i (if d then k else j)) ∧
      (scale p j (if d then i else k) ≤ ‖v-p j‖ ∧ ‖v-p j‖ ≤ 8 * scale p j (if d then i else k)) := by
  have h := larger (off j) ang
  rcases anchor with ⟨le,k,lo,hi⟩|⟨le,k,lo,hi⟩
  · rw [max_eq_right le,norm_sub_rev (p i)] at h
    exact ⟨k,true,in_scale (off i) lo hi,in_scale (off j) h.1 h.2⟩
  · rw [max_eq_left le] at h
    exact ⟨k,false,in_scale (off i) h.1 h.2,in_scale (off j) lo hi⟩

/-- The exact test controls every root with a transverse old label
provided the smaller of the two distances has an intersite anchor. -/
theorem Test.anchored (test : Test 0 B) (hn : 3 ≤ n) (hp : Function.Injective p)
    (hq : ∀ a, q a ≠ 0) (keep : (maxCount n : ℕ∞) ≤ (nondegenerateEquilibria q p).encard)
    (inj : Function.Injective x) (roots : ∀ k, Nondegenerate p q (x k))
    (cover : ∀ k, ∃ i j, (∀ l, mass p q (x k) l ≤ mass p q (x k) j) ∧
      |⟪axis p (x k) j,x k-p i⟫| < (15/16 : ℝ)*‖x k-p i‖ ∧
      ((‖x k-p i‖ ≤ ‖x k-p j‖ ∧ Anchored p (x k) i) ∨
       (‖x k-p j‖ ≤ ‖x k-p i‖ ∧ Anchored p (x k) j))) :
    Fintype.card J ≤ 4 * n^3 * B (n+1) := by
  let r (i j k : Fin n) (d e : Bool) :=
    let a := scale p i (if d then k else j)
    let b := scale p j (if d then i else k)
    if e then a/b else a/b/8
  let R : Fin n × Fin n × Fin n × Bool × Bool → ℝ := fun ⟨i,j,k,d,e⟩ => r i j k d e
  have pos (z) : 0 < R z := by
    obtain ⟨i,j,k,d,e⟩ := z
    have live := div_pos (scale_pos hp i (if d then k else j)) (scale_pos hp j (if d then i else k))
    cases e <;> simp only [R,r,Bool.false_eq_true,↓reduceIte] <;> positivity
  have h := test.ratios hn hq keep inj roots (fun z => z.1) (fun z => z.2.1) R pos
  suffices ∀ k, ∃ z, Ratio p q (x k) z.1 z.2.1 (R z) by
    refine (h this).trans_eq ?_
    simp only [Fintype.card_prod,Fintype.card_bool,Fintype.card_fin]
    ring
  intro k
  obtain ⟨i,j,big,ang,hk⟩ := cover k
  obtain ⟨l,d,us,ws⟩ := both_scales (roots k).1.1 ang hk
  obtain ⟨e,lo,hi⟩ := ratio_range (scale_pos hp _ _) (scale_pos hp _ _) us ws
  exact ⟨(i,j,l,d,e),big,lo,hi,ang⟩

end
end Max.Hypotheses.PolyMax.Challenge.Transverse

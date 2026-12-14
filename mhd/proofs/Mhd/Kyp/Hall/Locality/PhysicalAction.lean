import Mhd.Kyp.Hall.Locality.PhysicalProjection

/-!
# Realization on the original cycle

The signed opposite shifts obey a second-order recurrence in the centered
difference. Thus every matched kernel acts diagonally on every real wave
basis, including the zero modes.
-/

namespace Mhd.Kyp.Hall.Model.Cycle.Physical
noncomputable section

open Mhd.HallCycle Matrix RadiusBound
open scoped Fin.CommRing

variable {m R : ℕ} [NeZero (2*m)] {K : Kernel m}

private def pair (t : Site m) (v : Field m) := shift v t + alt t • shift v (-t)

private theorem one : alt (1 : Site m) = -1 := by simp [alt]

private theorem recurrence (t : Site m) (v : Field m) :
    pair (t+1+1) v = (2:ℝ) • C (pair (t+1) v) + pair t v := by
  funext j
  simp only [pair,shift,C,Pi.smul_apply,smul_eq_mul,Pi.add_apply,alt_add,one]
  rw [show j+1+(t+1) = j+(t+1+1) by ring,
    show j+1+ -(t+1) = j+ -t by ring,
    show j-1+(t+1) = j+t by ring,
    show j-1+ -(t+1) = j+ -(t+1+1) by ring]
  ring

private def swap (b : Fin 4) : Fin 4 := if b = 0 ∨ b = 2 then 1 else 0

private theorem opposite (b : Fin 4) : sign (swap b) = -sign b := by
  fin_cases b <;> norm_num [swap,sign,Fin.ext_iff]

private theorem alike (w : Waves m) (i : Site m) (a b : Fin 4) (h : sign a * sign b = 1) :
    wave w i a = wave w i b := by
  unfold sign at h
  unfold wave Waves.basis
  split_ifs at h ⊢ <;> first | rfl | norm_num at h

private theorem step (w : Waves m) (i : Site m) (b : Fin 4) :
    C (wave w i (swap b)) = (sign b * w.s i) • wave w i b := by
  fin_cases b <;> norm_num [wave,Waves.basis,swap,sign,Fin.ext_iff]
  all_goals first | exact w.backward i | exact (w.forward i).trans (neg_smul _ _)

private theorem span (w : Waves m) (i : Site m) (a : Fin 4) (n : ℕ) (b : Fin 4)
    (h : sign a * sign b = alt (n : Site m)) :
    ∃ c : ℝ, pair (n : Site m) (wave w i a) = c • wave w i b := by
  induction n using Nat.twoStepInduction generalizing b with
  | zero =>
    have e := alike w i a b (by simpa [alt] using h)
    refine ⟨2,?_⟩
    funext j
    simp [e,pair,alt,shift]
    ring
  | one =>
    rw [Nat.cast_one,one] at h
    have e := alike w i a (swap b) (by rw [opposite,mul_neg,h,neg_neg])
    refine ⟨2*(sign b*w.s i),?_⟩
    rw [Nat.cast_one,e,← smul_smul,← step]
    funext j
    simp [pair,one,shift,C,sub_eq_add_neg]
    ring
  | more n ih jh =>
    rw [show ((n+2:ℕ) : Site m) = n+1+1 by push_cast; ring,alt_add,alt_add,one,
      mul_neg_one,mul_neg_one,neg_neg] at h
    obtain ⟨c,hc⟩ := ih b h
    obtain ⟨d,hd⟩ := jh (swap b) (by rw [opposite,mul_neg,h,Nat.cast_add,Nat.cast_one,
      alt_add,one,mul_neg_one])
    refine ⟨2*d*(sign b*w.s i)+c,?_⟩
    rw [show ((n+2:ℕ) : Site m) = n+1+1 by push_cast; ring,recurrence,
      ← Nat.cast_one (R := Site m),← Nat.cast_add,hd,hc,C_scale,step,smul_smul,smul_smul,add_smul]

private theorem pair_eval (w : Waves m) (i t : Site m) (a b : Fin 4)
    (h : sign a * sign b = alt t) (x : Field m) :
    wave w i a ⬝ᵥ shift x t + sign a * sign b * (wave w i a ⬝ᵥ shift x (-t)) =
      (wave w i a ⬝ᵥ shift (wave w i b) t +
        sign a * sign b * (wave w i a ⬝ᵥ shift (wave w i b) (-t))) *
        (wave w i b ⬝ᵥ x) := by
  have he : ∃ c : ℝ, pair (-t) (wave w i a) = c • wave w i b := by
    have ht : ((-t).val : Site m) = -t := by simp
    simpa only [ht] using span w i a (-t).val b (by rw [ht,alt_neg,h])
  obtain ⟨c,hc⟩ := he
  have dot (y z : Field m) (r : Site m) : y ⬝ᵥ shift z r = shift y (-r) ⬝ᵥ z := by
    refine Fintype.sum_equiv (Equiv.addRight r) _ _ (fun j => ?_)
    simp [shift]
  have aux (y : Field m) :
      wave w i a ⬝ᵥ shift y t + sign a * sign b * (wave w i a ⬝ᵥ shift y (-t)) =
        c * (wave w i b ⬝ᵥ y) := by
    rw [dot,dot (wave _ _ _) y (-t),← smul_eq_mul (sign a * sign b),← smul_dotProduct,← add_dotProduct,h,
      ← alt_neg t,← pair, hc,smul_dotProduct,smul_eq_mul]
  rw [aux,aux,wave_norm,mul_one]

private theorem eval (h : Matched K) (w : Waves m) (i : Site m) (a b : Fin 4) (x : Field m) :
    (∑ t, K a b t * (wave w i a ⬝ᵥ shift x t)) = symbol K w i a b * (wave w i b ⬝ᵥ x) := by
  have total (y : Field m) :
      2*(∑ t, K a b t * (wave w i a ⬝ᵥ shift y t)) =
        ∑ t, K a b t * (wave w i a ⬝ᵥ shift y t +
          sign a * sign b * (wave w i a ⬝ᵥ shift y (-t))) := by
    rw [two_mul]
    simp only [mul_add,Finset.sum_add_distrib]
    congr 1
    refine Fintype.sum_equiv (Equiv.neg _) _ _ (fun t => ?_)
    simp only [Equiv.neg_apply,neg_neg,h.reverse]
    have hs : (sign a * sign b)^2 = 1 := by unfold sign; split_ifs <;> norm_num
    linear_combination -K a b t * (wave w i a ⬝ᵥ shift y t) * hs
  apply mul_left_cancel₀ (show (2:ℝ) ≠ 0 by norm_num)
  rw [total,← mul_assoc]
  simp only [symbol,Matrix.of_apply,total,Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro t _
  by_cases ht : sign a * sign b = alt t
  · rw [pair_eval w i t a b ht,mul_assoc (K a b t)]
  simp [h.support _ _ _ ht]

def matrix (K : Kernel m) : Storage m :=
  Matrix.of fun (a,i) (b,j) => K a b (j-i)

theorem Local.matrix (h : Local R K) : Radius R (Physical.matrix K) := by
  rintro ⟨a,i⟩ ⟨b,j⟩ hij
  rw [dist_diff] at hij
  exact h _ _ _ hij

private theorem row (K : Kernel m) (x : State m) (a : Fin 4) :
    channel (matrix K *ᵥ x) a =
      ∑ b, ∑ t, K a b t • shift (channel x b) t := by
  funext i
  simp only [channel,matrix,mulVec,dotProduct,Matrix.of_apply,Fintype.sum_prod_type,
    Finset.sum_apply,Pi.smul_apply,smul_eq_mul]
  apply Finset.sum_congr rfl
  intro b _
  symm
  refine Fintype.sum_equiv (Equiv.addLeft i) _ _ (fun t => ?_)
  simp [shift,channel]

theorem Matched.action (h : Matched K) (w : Waves m) (x : State m) (i : Site m) :
    w.mode (matrix K *ᵥ x) i = symbol K w i *ᵥ w.mode x i := by
  funext a
  change wave w i a ⬝ᵥ channel _ a = ∑ b, symbol K w i a b * (wave w i b ⬝ᵥ channel x b)
  simp only [row,dotProduct_sum,dotProduct_smul,smul_eq_mul,eval h]

end
end Mhd.Kyp.Hall.Model.Cycle.Physical

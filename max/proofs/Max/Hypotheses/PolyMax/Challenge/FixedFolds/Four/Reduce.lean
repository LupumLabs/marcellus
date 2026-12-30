import Max.Hypotheses.PolyMax.Challenge.FixedFolds.Four.Table

/-! # Verified eliminants and root extraction -/

namespace Max.Hypotheses.PolyMax.Challenge.FixedFolds.Four


set_option autoImplicit false
section

namespace Table

open Tape

variable {R : Type} [CommRing R] [CharP R 97] {ζ : R}

theorem numeral (ζ : R) (n : ℕ) :
    Digit.val ζ (OfNat.ofNat n) = (n : R) := by
  change Digit.val ζ ⟨n%97,0,0,0⟩ = _
  simp [Digit.val,Digit.cast_mod]

theorem forward_val (hz : ζ^4 = 5) (x : R) :
    (eliminant 1 10 61 63 23 x).E = value ζ x P := by
  have eq := eval_eq hz x forward_eq
  unfold forward at eq
  rw [(transport hz x).E,eval_const,eval_const,eval_const,eval_const,eval_const,eval_var] at eq
  rw [numeral ζ 1,numeral ζ 10,numeral ζ 61,numeral ζ 63,numeral ζ 23] at eq
  push_cast at eq
  exact eq

theorem backward_val (hz : ζ^4 = 5) (x : R) :
    (eliminant 10 1 61 (-23) (-63) x).E = value ζ x Q := by
  have eq := eval_eq hz x backward_eq
  unfold backward at eq
  rw [(transport hz x).E,eval_const,eval_const,eval_const,eval_const,eval_const,eval_var] at eq
  rw [numeral ζ 10,numeral ζ 1,numeral ζ 61,numeral ζ 74,numeral ζ 34] at eq
  push_cast at eq
  rw [show (-23:R) = 74 by linear_combination -Digit.n97 (K := R),
    show (-63:R) = 34 by linear_combination -Digit.n97 (K := R)]
  exact eq

variable {K : Type} [Field K] [CharP K 97] {z : K}

private theorem split_root (hz : z^4 = 5) {t : K} {l : List Sample}
    (root : value z t (split l) = 0) : ∃ u ∈ l, t = Digit.val z u.t := by
  induction l with
  | nil => rw [split,eval_const,Digit.one] at root; exact (one_ne_zero root).elim
  | cons x xs ih =>
    rw [split,(transport hz t).mul,(transport hz t).sub,eval_var,eval_const] at root
    rcases mul_eq_zero.mp root with e|e
    · exact ⟨x,List.mem_cons_self,sub_eq_zero.mp e⟩
    obtain ⟨u,hu,eq⟩ := ih e
    exact ⟨u,List.mem_cons_of_mem _ hu,eq⟩

theorem extract (hz : z^4 = 5) {t y : K} (inv : t*y = 1)
    (ep : (eliminant 1 10 61 63 23 t).E = 0)
    (eq : (eliminant 10 1 61 (-23) (-63) y).E = 0) :
    ∃ u ∈ samples, t = Digit.val z u.t := by
  rw [forward_val hz] at ep
  rw [backward_val hz] at eq
  have rev : value z t ⟨Q.data.reverse⟩ = 0 := by
    apply (mul_eq_zero.mp (show t * run z t Q.data.reverse = 0 from ?_)).resolve_left
      (left_ne_zero_of_mul_eq_one inv)
    rw [eval_reverse z t y inv,show run z y Q.data = 0 from eq,mul_zero]
  apply split_root hz
  rw [← eval_eq hz t bezout,(transport hz t).add,(transport hz t).mul,(transport hz t).mul,
    ep,rev,mul_zero,mul_zero,add_zero]

theorem constants (hz : z^4 = 5) :
    (eliminant (1:K) 10 61 63 23 0).E ≠ 0 ∧
      (eliminant (10:K) 1 61 (-23) (-63) 0).E ≠ 0 := by
  rw [forward_val hz,backward_val hz]
  have p : (51:K) ≠ 0 := by
    intro e
    exact (by decide : ¬ 97 ∣ 51) ((CharP.cast_eq_zero_iff K 97 51).mp (by simpa))
  have q : (39:K) ≠ 0 := by
    intro e
    exact (by decide : ¬ 97 ∣ 39) ((CharP.cast_eq_zero_iff K 97 39).mp (by simpa))
  simpa only [value,P,Q,run,zero_mul,add_zero,numeral z 51,numeral z 39,Nat.cast_ofNat] using And.intro p q

end Table

end
end Max.Hypotheses.PolyMax.Challenge.FixedFolds.Four

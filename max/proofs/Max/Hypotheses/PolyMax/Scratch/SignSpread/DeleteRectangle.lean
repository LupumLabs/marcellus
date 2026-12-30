import Max.Hypotheses.PolyMax.Scratch.SignSpread.DeleteRate
import Max.Hypotheses.PolyMax.Scratch.SignSpread.DeleteLift

/-! # A common population failing before simultaneous site deletion tests

Every label is tested separately on the same maximizing field. A jump
in the maximum forces a positive fraction of losses in each column,
including both boundary exits. Counting failures before selecting rows
produces a common rectangle on which no lift reaches the midpoint.
-/
namespace Max.Hypotheses.PolyMax.Scratch.SignSpread.DeleteRectangle

open Finset Challenge Electrostatics Transport DeleteLift DeleteRate Cube Rates

set_option autoImplicit false
noncomputable section

open scoped Classical

variable {n d : ℕ} {p : Fin n → Space} {q : Fin n → ℝ} {S : Finset Space}

def lost (p : Fin n → Space) (q : Fin n → ℝ) (x : Space) : Vertex n :=
  univ.filter fun i => ¬Survives p q i x

theorem column (data : Prepared.Data p q) (full : S.card = maxCount n) (i : Fin n) :
    maxCount n - maxCount (n-1) ≤ (S.filter fun x => i ∈ lost p q x).card := by
  have bound := DeleteLift.count (i := i) data (S.filter (Survives p q i))
    (fun _ h => (mem_filter.mp h).2)
  have sum := card_filter_add_card_filter_not (s := S) (Survives p q i)
  have eq : (S.filter fun x => i ∈ lost p q x) =
      S.filter fun x => ¬Survives p q i x := filter_congr fun _ _ => by simp [lost]
  rw [eq]
  omega

theorem total (jump : Jump n d) (hn : 0 < n)
    (data : Prepared.Data p q) (full : S.card = maxCount n) :
    Rate.allowance n d * S.card < ∑ x ∈ S, (lost p q x).card := by
  rw [Common.incidence,full]
  let r := maxCount n - maxCount (n-1)
  calc
    _ < n*r := by
      apply Nat.lt_of_mul_lt_mul_left (a := 4*d)
      rw [← mul_assoc]
      refine lt_of_le_of_lt (Nat.mul_le_mul_right _ (Nat.mul_div_le _ _)) ?_
      rw [mul_left_comm]
      exact Nat.mul_lt_mul_of_pos_left jump.2 hn
    _ = ∑ _i : Fin n, r := by simp
    _ ≤ _ := sum_le_sum fun i _ => column data full i

theorem rectangle (hd : 0 < d) (jump : Jump n d) (hn : 4*d ≤ n)
    (data : Prepared.Data p q) (full : S.card = maxCount n)
    (reg : ∀ x ∈ S, Nondegenerate p q x) :
    ∃ (L : Vertex n) (T : Finset Space), L.card = labels n d ∧ T ⊆ S ∧
      maxCount n < (2^bits d)^(labels n d+1)*T.card ∧ Many.Block p q L T ∧
      ∀ x ∈ T, ∀ i ∈ L, ¬Survives p q i x := by
  obtain ⟨L,T,len,sub,fee,all⟩ := Common.rectangle (by omega : 0 < n) (Rates.scale hd hn)
    (Rates.small n d) (total jump (by omega) data full)
  have fail (x) (hx : x ∈ T) (i) (hi : i ∈ L) := (mem_filter.mp (all x hx hi)).2
  rw [full] at fee
  refine ⟨L,T,len,sub,fee,?_,fail⟩
  intro x hx
  have root := reg x (sub hx)
  exact ⟨root,fun i hi h => fail x hx i hi (survives root h)⟩

end
end Max.Hypotheses.PolyMax.Scratch.SignSpread.DeleteRectangle

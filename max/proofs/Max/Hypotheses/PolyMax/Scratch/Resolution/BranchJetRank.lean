import Max.Hypotheses.PolyMax.Scratch.Resolution.BranchJetResultant
import Max.Hypotheses.PolyMax.Scratch.Resolution.BranchSectionRank

/-! # A transverse list bound for a visible jet of any order

A pair of projected jets with multiplication cost at most ε, and
Bézout certificates of price B with Bε ≤ 1/2, reduces the transverse
tests to (2k−1)² lists. The smallness required is uniform operator
control on the sample, stronger than pointwise smallness.
-/

namespace Max.Hypotheses.PolyMax.Scratch.Resolution.BranchJetRank

open BranchFlatCost BranchFlatMoment BranchFormGradient BranchJetResultant
open BranchSectionRank Finset

set_option autoImplicit false
noncomputable section

variable {ι : Type} [Fintype ι] {w : ι → Space} {j k : ℕ}
variable {p q : Polynomial ℝ} {B ε : ℝ}

/-- A cost bound for a sum over any finite set, including an empty interval. -/
theorem finite {J : Type} (s : Finset J) {f : J → ι → ℝ} {c : J → ℝ}
    (h : ∀ i ∈ s, Cost w (f i) (c i)) :
    Cost w (fun a => ∑ i ∈ s, f i a) (∑ i ∈ s, c i) := by
  have a := total (w := fun i : s => f i) (p := fun i : s => c i) (fun i => h i i.property)
  rw [s.sum_coe_sort] at a
  exact a.congr fun i => s.sum_coe_sort (fun j => f j i)

theorem bound (hk : 0 < k) (w : ι → Space) (p : Polynomial ℝ) :
    Cost w (fun i => binary (k-1) p (w i 1) (w i 2)) (cost k p) := by
  rw [show k = k-1+1 by omega] at *
  simp only [Nat.add_sub_cancel,binary,cost]
  apply finite
  intro j _
  simpa only [mul_one] using ((power w 1 j).scale (p.coeff j)).mul (power w 2 (k-1-j))

theorem read (h : Resolves k p q B) (pay : B*ε ≤ 1/2)
    (first : Cost w (fun i => binary k p (w i 1) (w i 2)) ε)
    (second : Cost w (fun i => binary k q (w i 1) (w i 2)) ε)
    (hj : j ≤ width k) (hit : Solves k p q B j) :
    Cost w (fun i => w i 1 ^ j * w i 2 ^ (width k-j)) (1/2) := by
  obtain ⟨s,t,hs,ht,eq,fee⟩ := hit
  refine (((first.mul (bound h.pos w s)).add (second.mul (bound h.pos w t))).mono ?_).congr ?_
  · rw [← mul_add,mul_comm]
    exact (mul_le_mul_of_nonneg_right fee first.pos).trans pay
  exact fun i => BranchJetBinary.evaluate hj h.first h.second (by omega) (by omega)
    eq (w i 1) (w i 2)

theorem reduce (h : Resolves k p q B) (pay : B*ε ≤ 1/2)
    (first : Cost w (fun i => binary k p (w i 1) (w i 2)) ε)
    (second : Cost w (fun i => binary k q (w i 1) (w i 2)) ε) :
    Reduced w (width k) := by
  have pos : 0 < width k := h.pos.trans_le (Nat.le_add_right ..)
  have X := read h pay first second le_rfl h.stop
  have Y := read h pay first second (Nat.zero_le _) h.start
  simp only [Nat.sub_self,Nat.sub_zero,pow_zero,one_mul,mul_one] at X Y
  intro a b
  rcases lt_or_ge a (width k) with ha|ha
  · rcases lt_or_ge b (width k) with hb|hb
    · exact low w ha hb
    apply high pos
    have small := (power w 1 a).mul (Y.mul (power w 2 (b-width k)))
    simp only [one_mul,mul_one,← pow_add,Nat.add_sub_of_le hb] at small
    exact small
  apply high pos
  have small := (X.mul (power w 1 (a-width k))).mul (power w 2 b)
  simp only [mul_one,← pow_add,Nat.add_sub_of_le ha] at small
  exact small

end
end Max.Hypotheses.PolyMax.Scratch.Resolution.BranchJetRank

import Max.Hypotheses.PolyMax.ComplexDegree.Angular.Decisions
import Max.Hypotheses.PolyMax.ComplexDegree.Angular.Signs

/-! # Choosing deterministic parities without losing real mass -/

namespace Max.Hypotheses.PolyMax.ComplexDegree.Angular

open Filter Topology
open Annulus ComplexRoots

set_option autoImplicit false
noncomputable section

open Finset Sheet
open Max.Hypotheses.PolyMax.ComplexDegree.Moments.PathTest

variable {n m : ℕ}

private theorem pick (v u w : Fin m → ℝ) (hv : ∀ j, |v j| ≤ 1)
    (hu : ∀ j, u j = 1 ∨ u j = -1) :
    ∃ t : Threshold, (∑ j, w j * ((1 + u j * v j)/2)) ≤
      ∑ j, w j * (if u j = polarity (decide (t.val ≤ (1 + v j)/2)) then 1 else 0) := by
  let l j := if u j = 1 then 0 else (1 + v j)/2
  let r j := if u j = 1 then (1 + v j)/2 else 1
  have bounded (j) : 0 ≤ l j ∧ l j ≤ r j ∧ r j ≤ 1 := by
    obtain ⟨lo,hi⟩ := abs_le.mp (hv j)
    unfold l r
    split <;> constructor <;> try constructor
    all_goals linarith
  obtain ⟨t,⟨lo,hi⟩,le⟩ := threshold l r w bounded
  have len (j) : r j - l j = (1 + u j * v j)/2 := by
    rcases hu j with h|h <;> norm_num [l,r,h]
    ring
  have outcome (j) : l j < t ∧ t ≤ r j ↔
      u j = polarity (decide (t ≤ (1 + v j)/2)) := by
    rcases hu j with h|h <;> rcases le_or_gt t ((1 + v j)/2) with side|side <;>
      norm_num [l,r,h,lo,hi,side,polarity]
  refine ⟨⟨t,lo,hi⟩,?_⟩
  simpa only [len,outcome] using le

/-- Round a product of linear probabilities to common coordinate
thresholds on a finite sample with arbitrary prescribed signs. -/
theorem round_signs (s : Finset (Fin n)) (v u : Fin n → Fin m → ℝ)
    (hv : ∀ i j, |v i j| ≤ 1) (hu : ∀ i j, u i j = 1 ∨ u i j = -1) :
    ∃ t : Fin n → Threshold, (∑ j, ∏ i ∈ s, (1 + u i j * v i j)/2) ≤
      ((univ.filter fun j => ∀ i ∈ s, u i j = polarity (thresholdRequest v t j i)).card : ℝ) := by
  let F i j := (1 + u i j * v i j)/2
  let G (i : Fin n) (b : Threshold) (j : Fin m) : ℝ :=
    if u i j = polarity (decide (b.val ≤ (1 + v i j)/2)) then 1 else 0
  have step i (w : Fin m → ℝ) (_ : ∀ j, 0 ≤ w j) :
      ∃ b, 1 * (∑ j, w j * F i j) ≤ 1 * ∑ j, w j * G i b j := by
    simp only [one_mul]
    exact pick _ _ w (hv i) (hu i)
  have pos (i j) : 0 ≤ F i j := by
    obtain ⟨lo,hi⟩ := abs_le.mp (hv i j)
    rcases hu i j with h | h <;> unfold F <;> rw [h] <;> linarith
  obtain ⟨t,le⟩ := select_product s 1 F G pos (by intros; unfold G; split <;> norm_num) step
  have row (j) : (∏ i ∈ s, G i (t i) j) =
      if ∀ i ∈ s, u i j = polarity (thresholdRequest v t j i) then 1 else 0 := by
    split
    · rename_i h
      exact prod_eq_one fun i hi => if_pos (h i hi)
    · rename_i h
      push Not at h
      obtain ⟨i,hi,ne⟩ := h
      exact prod_eq_zero hi (if_neg ne)
  simp only [row,one_mul,sum_boole] at le
  exact ⟨t,le⟩

/-- The thresholds can be common to all observations, including different
signings at the same position. -/
theorem assign (p : Fin n → Space) (e : Equiv.Perm (Fin n)) (s : Finset (Fin n))
    (x : Fin m → Space) (y : Space) (u : Fin m → Signs n) :
    ∃ t : Fin n → Threshold,
      (∑ j, (kernel p e s y (signed p (u j) (x j))).re) ≤
        ((univ.filter fun j => u j ∈ signings e s (request p e x y t j)).card : ℝ) := by
  obtain ⟨t,le⟩ := round_signs s (fun i j => angle p e (x j) y i)
    (fun i j => parity e (u j) i) (fun _ _ => cosine_bounds ..) (fun i j => by
      unfold parity
      cases (u j) (e i) <;> cases (u j) (e (finRotate n i)) <;> norm_num [polarity])
  refine ⟨t,?_⟩
  simpa only [signed_value,Complex.ofReal_re,weight,signings,mem_filter,
    mem_univ,true_and,request,thresholdRequest] using le

end
end Max.Hypotheses.PolyMax.ComplexDegree.Angular

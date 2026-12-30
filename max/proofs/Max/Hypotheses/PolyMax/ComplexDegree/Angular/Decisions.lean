import Max.Hypotheses.PolyMax.ComplexDegree.Angular.Ratio
import Max.Hypotheses.PolyMax.ComplexDegree.Angular.Rounding
import Max.Hypotheses.PolyMax.ComplexDegree.Angular.Kernel

/-! # Rounding sign requests at real positions -/

namespace Max.Hypotheses.PolyMax.ComplexDegree.Angular

open Filter Topology
open Annulus ComplexRoots

set_option autoImplicit false
noncomputable section

open Finset Sheet
open Max.Hypotheses.PolyMax.ComplexDegree.Moments.PathTest

variable {n m : ℕ} {p : Fin n → Space} {x : Fin m → Space} {y : Space}

def request (p : Fin n → Space) (e : Equiv.Perm (Fin n)) (x : Fin m → Space)
    (y : Space) (t : Fin n → Threshold) (j : Fin m) (i : Fin n) :=
  decide ((t i).val ≤ (1 + angle p e (x j) y i)/2)

private theorem compare (a c : ℝ) :
    (a ≤ c ↔ if 0 ≤ a then 0 ≤ c ∧ a^2 ≤ c^2 else 0 ≤ c ∨ c^2 ≤ a^2) := by
  split
  · rename_i ha
    constructor
    · exact fun h => ⟨ha.trans h,pow_le_pow_left₀ ha h _⟩
    exact fun ⟨hc,h⟩ => (sq_le_sq₀ ha hc).mp h
  rename_i na
  have ha := le_of_not_ge na
  rcases le_total 0 c with hc|hc
  · simp [hc,ha.trans hc]
  rw [sq_le_sq,abs_of_nonpos ha,abs_of_nonpos hc,neg_le_neg_iff]
  exact ⟨Or.inr,fun h => h.elim (ha.trans ·) id⟩

def thresholdRequest (c : Fin n → Fin m → ℝ) (t : Fin n → Threshold) (j : Fin m) (i : Fin n) :=
  decide ((t i).val ≤ (1 + c i j)/2)

/-- Common thresholds on a list of ratios need only two quartic tests
per coordinate, with ties handled on the actual sample. -/
theorem threshold_request_bound (c : Fin n → Fin m → ℝ)
    (ratio : ∀ i, Ratio x (c i)) (t : Fin n → Threshold) :
    (univ.image (thresholdRequest c t)).card ≤ 8^3 * (2*n+1)^3 := by
  let a i := 2 * (t i).val - 1
  let tests (i : Fin n) : Bool → Set (Fin m)
    | false => {j | 0 ≤ c i j}
    | true => if 0 ≤ a i then {j | (a i)^2 ≤ (c i j)^2} else {j | (c i j)^2 ≤ (a i)^2}
  have valid (z : Fin n × Bool) : tests z.1 z.2 ∈ quartics x := by
    rcases z with ⟨i,_|_⟩
    · exact (ratio i).sign
    change (if 0 ≤ a i then _ else _) ∈ quartics x
    split
    · exact ((ratio i).squares _).1
    exact ((ratio i).squares _).2
  have test (i j) : (t i).val ≤ (1 + c i j)/2 ↔
      if 0 ≤ a i then (j ∈ tests i false ∧ j ∈ tests i true)
      else (j ∈ tests i false ∨ j ∈ tests i true) := by
    rw [show (t i).val ≤ (1+c i j)/2 ↔ a i ≤ c i j by unfold a; constructor <;> intro h <;> linarith,
      compare]
    split <;> rename_i h <;> simp [tests,h]
  have read (j l : Fin m) (h : ∀ z : Fin n × Bool, j ∈ tests z.1 z.2 ↔
      l ∈ tests z.1 z.2) : thresholdRequest c t j = thresholdRequest c t l := by
    funext i
    refine decide_eq_decide.mpr ((test i j).trans (Iff.trans ?_ (test i l).symm))
    split
    · exact and_congr (h (i,false)) (h (i,true))
    exact or_congr (h (i,false)) (h (i,true))
  simpa only [Fintype.card_prod,Fintype.card_bool,Fintype.card_fin,mul_comm n 2]
    using code_count x _ _ valid read

theorem request_bound (off : ∀ j i, x j ≠ p i) (away : ∀ i, y ≠ p i)
    (e : Equiv.Perm (Fin n)) (t : Fin n → Threshold) :
    (univ.image (request p e x y t)).card ≤ 8^3 * (2*n+1)^3 :=
  threshold_request_bound (fun i j => angle p e (x j) y i)
    (fun _ => cosine_ratio (fun j => off j _) (fun j => off j _) (away _) (away _)) t

end
end Max.Hypotheses.PolyMax.ComplexDegree.Angular

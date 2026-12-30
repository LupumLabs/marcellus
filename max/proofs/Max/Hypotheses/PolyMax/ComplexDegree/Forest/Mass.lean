import Max.Hypotheses.PolyMax.ComplexDegree.Forest.Signs
import Max.Hypotheses.PolyMax.ComplexDegree.Angular.Upper

/-! # Bounding real forest mass by a short list of physical counts -/

namespace Max.Hypotheses.PolyMax.ComplexDegree.Forest

open Filter Topology
open Annulus ComplexRoots

set_option autoImplicit false
noncomputable section

open Finset Moments

open Lift Sheet Electrostatics
open scoped Classical

variable {n : ℕ} {p : Fin n → Space} {q : Fin n → ℝ} {b : Fin n → Fin n}
  {s : Finset (Fin n)} {y : Fin n → Space}

def realMass (p : Fin n → Space) (q : Fin n → ℝ) (b : Fin n → Fin n)
    (s : Finset (Fin n)) (y : Fin n → Space) :=
  ∑ z ∈ Angular.realLifts p q, (detector p id b s y z).re

/-- All nonreal positions are grouped before estimating the loss. -/
def nonrealMass (p : Fin n → Space) (q : Fin n → ℝ) (b : Fin n → Fin n)
    (s : Finset (Fin n)) (y : Fin n → Space) :=
  ∑ z ∈ (universal p).fiber (fun i => (q i : ℂ)) with ¬ RealPosition z,
    (detector p id b s y z).re

theorem split (gp : General p) (four : 4 ≤ n) (hq : ∀ i, q i ≠ 0)
    (full : Full p (fun i => (q i : ℂ))) (forest : Acyclic id b s) (y : Fin n → Space) :
    8 * (realMass p q b s y + nonrealMass p q b s y) =
      2^(n-s.card) * ((n-1:ℕ) : ℝ) * (9 * (n-1:ℕ) * (n-2:ℕ) + 16) := by
  have ha := Moments.full_mem gp (universal p) full (fun i => Complex.ofReal_ne_zero.mpr (hq i))
  exact Angular.split_of_total p q s _ (total gp four ha forest
    (fun i => Angular.form (y i) (p i) (p (b i))))

/-- Each edge may be observed from its own fixed center. -/
theorem few_signs (p : Fin n → Space) (q : Fin n → ℝ)
    (forest : Acyclic id b s) (away : ∀ i j, y i ≠ p j) :
    ∃ S : Finset (Signs n), S.card ≤ Angular.patterns n * 2^(n-s.card) ∧
      realMass p q b s y ≤ ∑ v ∈ S, ({x | Nondegenerate p (charges q v) x}.ncard : ℝ) := by
  refine Angular.few_signs_of_requests p q (fun z => (detector p id b s y z).re)
    (completions b s) _ _ (fun u => (card_completions forest u).le) ?_
  intro m x u off
  let c i j := test p id b (x j) y i
  obtain ⟨t,le⟩ := Angular.round_signs s c (fun i j => ask id b (u j) i)
    (fun _ _ => Angular.cosine_bounds ..) (fun i j => ask_unit _ _ _ i)
  have r (i) : Angular.Ratio x (c i) :=
    Angular.cosine_ratio (fun j => off j i) (fun j => off j (b i)) (away i _) (away i _)
  refine ⟨Angular.thresholdRequest c t,Angular.threshold_request_bound c r t,?_⟩
  simpa only [signed_value,Complex.ofReal_re,weight,completions,mem_filter,
    mem_univ,true_and,c] using le

theorem real_upper (forest : Acyclic id b s) (away : ∀ i j, y i ≠ p j) {B : ℕ}
    (bound : ∀ v, {x | Nondegenerate p (charges q v) x}.encard ≤ (B : ℕ∞)) :
    realMass p q b s y ≤ ((Angular.patterns n * 2^(n-s.card) * B : ℕ) : ℝ) :=
  Angular.upper_of_list bound (few_signs p q forest away)

end
end Max.Hypotheses.PolyMax.ComplexDegree.Forest

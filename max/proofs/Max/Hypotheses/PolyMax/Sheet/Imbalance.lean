import Max.Hypotheses.PolyMax.Sheet.Imbalance.Count
import Max.Hypotheses.PolyMax.Sheet.Soft
import Max.Hypotheses.PolyMax.Sheet.Relative.Window

/-! # The positive orthant bound for physical equilibria

Soften and tilt before varying the strengths. Only the chosen physical
branches must persist. The other signings can have degenerate equilibria
in the original array. -/

namespace Max.Hypotheses.PolyMax.Sheet.Imbalance

open Relative Bidegree.Truncated
open Filter Topology Set

set_option autoImplicit false
noncomputable section

variable {n : ℕ} {j : Fin n} {p : Fin n → Space} {q : Fin n → ℝ} {t : ℝ}

open Electrostatics
open Orthant (order)
variable {J : Type*} [Fintype J] {x : J → Space}

/-- Vary the strengths to regularize all sheets while keeping the chosen roots. -/
theorem regularize (ht : 0 < t) (full : affineSpan ℝ (range p) = ⊤)
    (inj : Function.Injective x) (reg : ∀ a, Soft.Simple (Soft.soft p q j t) (x a)) :
    ∃ (r : Fin n → ℝ) (y : J → Space),
      (∀ z, system p r j t z = 0 → Function.Bijective (fderiv ℝ (system p r j t) z)) ∧
      Function.Injective y ∧ ∀ a, Soft.soft p r j t (y a) = 0 := by
  let F := fun (r : Fin n → ℝ) => Soft.soft p r j t
  have smooth (a) : ContDiffAt ℝ 1 (Function.uncurry F) (q,x a) := by
    have eq (r : Fin n → ℝ) : charges r (fun _ => true) = r := by ext; simp [charges,polarity]
    change ContDiffAt ℝ 1 (fun y : (Fin n → ℝ) × Space => Soft.soft p y.1 j t y.2) _
    simpa only [eq] using Proper.regular_joint p (fun _ => true) j ht (q,x a)
  choose g base cont good using fun a => signed_branch (F := F) (smooth a)
    (reg a).1 (reg a).2
  have uniq := eventually_injective_family cont (by simpa only [base] using inj)
  obtain ⟨r,all,distinct,roots⟩ := ((Proper.generic full q j ht).and_eventually
    (uniq.and (eventually_all.mpr good))).exists
  exact ⟨r,fun a => g a r,all,distinct,fun i => (roots i).1⟩

/-- Remove the simplicity hypothesis on all other sheets. -/
theorem softened (ht : 0 < t) (full : affineSpan ℝ (range p) = ⊤)
    (inj : Function.Injective x) (reg : ∀ a, Soft.Simple (Soft.soft p q j t) (x a)) :
    2 * Fintype.card J + 3 * Bidegree.budget (degrees j) 4 ≤ 6 * window (n-1) (order n) := by
  obtain ⟨_,_,all,distinct,roots⟩ := regularize ht full inj reg
  exact count ht all distinct roots

/-- The n poles and the point at infinity all lie on the positive sheet
after softening a nonneutral configuration. -/
theorem physical (hp : Function.Injective p) (hq : ∀ i, q i ≠ 0)
    (full : affineSpan ℝ (range p) = ⊤) (mass : ∑ i, q i ≠ 0) (j : Fin n)
    (inj : Function.Injective x) (reg : ∀ a, Nondegenerate p q (x a)) :
    2 * (Fintype.card J + (n+1)) + 3 * Bidegree.budget (degrees j) 4 ≤
      6 * window (n-1) (order n) := by
  obtain ⟨t,⟨y,distinct,roots⟩,ht⟩ := ((Soft.augment hp hq mass j inj reg).and
    self_mem_nhdsWithin).exists
  simpa only [Fintype.card_sum,Fintype.card_option,Fintype.card_fin] using
    softened (j := j) (q := q) (t := t) ht full distinct roots

end
end Max.Hypotheses.PolyMax.Sheet.Imbalance

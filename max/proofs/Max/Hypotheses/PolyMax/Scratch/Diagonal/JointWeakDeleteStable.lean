import Max.Hypotheses.PolyMax.Scratch.Diagonal.JointWeakDeleteRegion
import Max.Hypotheses.PolyMax.SignSpread.GenericDense

/-! # One simultaneous perturbation of the shortened array

Keep the original field fixed. Uniformity on the compact frontiers
and closure clearance allow one generic change of the shortened
array preserving every comparison. No regularity of that array
is required before this change, even if a charge vanished.
-/
namespace Max.Hypotheses.PolyMax.Scratch.Diagonal.JointWeakDeleteStable

open Electrostatics SignSpread Challenge Height JointWeakDeleteRegion
open Set Filter Topology

set_option autoImplicit false
noncomputable section

variable {n m : ℕ} {p : Fin n → Space} {q : Fin n → ℝ} {A : Path.P m}
  {U : Set Space} {ι : Type*} [Finite ι] {V : ι → Set Space}

theorem near (h : Region p q A.1 A.2 U) :
    ∀ᶠ B in 𝓝 A, Region p q B.1 B.2 U := by
  have hold : ∀ᶠ B in 𝓝 A, Margin p q B.1 B.2 U := by
    have compact := h.compact.of_isClosed_subset isClosed_frontier frontier_subset_closure
    apply StableCompact.uniform (test := fun w : Path.P m × Space =>
      ‖field w.1.1 w.1.2 w.2 - field p q w.2‖ < ‖field p q w.2‖) compact
    intro x hx
    have mem := frontier_subset_closure (s := U) hx
    have f : ContinuousAt (fun w : Path.P m × Space => field p q w.2) (A,x) :=
      (Folds.smooth_field (f := fun _ => (p,q)) contDiffAt_const contDiffAt_snd
        (h.before x mem)).continuousAt
    have g : ContinuousAt (fun w : Path.P m × Space => field w.1.1 w.1.2 w.2) (A,x) :=
      (Folds.smooth_field contDiffAt_fst contDiffAt_snd (h.after x mem)).continuousAt
    exact (g.sub f).norm.eventually_lt f.norm (h.edge x hx)
  filter_upwards [StableCompact.away (A := A) h.compact h.after,hold] with B off edge
  exact ⟨h.op,h.compact,h.before,off,edge⟩

theorem joint (hm : 0 < m) (h : ∀ i, Region p q A.1 A.2 (V i)) :
    ∃ᶠ B in 𝓝 A, Chamber.AllGood (parameters B.1 B.2) ∧
      ∀ i, Region p q B.1 B.2 (V i) :=
  (GenericDense.fresh hm A).and_eventually (eventually_all.mpr fun i => near (A := A) (h i))

end
end Max.Hypotheses.PolyMax.Scratch.Diagonal.JointWeakDeleteStable

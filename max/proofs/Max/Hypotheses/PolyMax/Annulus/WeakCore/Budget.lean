import Max.Hypotheses.PolyMax.Annulus.WeakCore.Deletion
import Max.Hypotheses.PolyMax.ComplexRoots.Selection

/-! # A degree budget on selected sheets at a deletion endpoint -/

namespace Max.Hypotheses.PolyMax.Annulus.WeakCore

open Filter Topology ComplexRoots

set_option autoImplicit false
noncomputable section

open Lift
open scoped Classical

variable {n D : ℕ} {p : Fin n → Space} {K S : Finset (Fin n)}
  {o : Fin n} {M : ℝ} {t : Fin n → ℝ} {b : Fin n → ℂ}
  {J I : Type} [Fintype J] {u : Ultrafilter I} {a : I → Fin n → ℂ}

/-- Count using only the retained system. We do not require a consistent
labeling of the roots as the parameters vary. -/
theorem deletion_bound (span : Spans p K) (sub : K ⊆ S) (ho : o ∈ S)
    {h : Bounded (system (p ∘ labels S)) D} (full : b ∘ labels S ∈ h.good)
    (off : ∀ j, j ∉ S → b j = 0) (near : Tendsto a u (𝓝 b))
    (pt : ∀ i, 0 < t i)
    (cap : ∀ᶠ r in u, ∀ w, Simple (system p (a r)) w → ∀ i, ‖ratio o i w‖ ≤ M)
    (hit : ∀ᶠ r in u, Carries J (system p (a r)) (Selected S o t)) :
    Fintype.card J ≤ D := by
  choose! x inj sol using fun r (hr : Carries J (system p (a r)) (Selected S o t)) =>
    show ∃ x : J → Point n, Function.Injective x ∧
      ∀ j, Simple (system p (a r)) (x j) ∧ Selected S o t (x j) from hr
  have roots (j) : ∀ᶠ r in u, Simple (system p (a r)) (x r j) :=
    hit.mono fun r hr => (sol r hr j).1
  have bounded (j) : ∀ᶠ r in u, ∀ i, ‖ratio o i (x r j)‖ ≤ M :=
    (cap.and (roots j)).mono fun _ h => h.1 _ h.2
  have side (j) : ∀ᶠ r in u, Selected S o t (x r j) :=
    hit.mono fun r hr => (sol r hr j).2
  choose y lim reg valid pos using fun j => deletion_limit span sub ho full off near pt
    (z := fun r => x r j) (roots j) (bounded j) (side j)
  let f (j) : h.fiber (b ∘ labels S) := ⟨project S (y j),h.mem.mpr (valid j)⟩
  have distinct : Function.Injective f := by
    intro i j e
    have same := project_injective ho (reg i).root (reg j).root (pos i) (pos j)
      (show project S (y i) = project S (y j) from congrArg Subtype.val e)
    have together := Simple.eventually_eq (joint_analytic p) (reg i) near
      (lim i) (same.symm ▸ lim j : Tendsto (fun r => x r j) u (𝓝 (y i)))
      ((roots i).mono fun _ h => h.root) ((roots j).mono fun _ h => h.root)
    obtain ⟨r,hr,eq⟩ := (hit.and together).exists
    exact inj r hr eq
  have le := Fintype.card_le_of_injective f distinct
  rw [Fintype.card_coe] at le
  exact le.trans (h.card _)

end
end Max.Hypotheses.PolyMax.Annulus.WeakCore

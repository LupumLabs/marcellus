import Max.Hypotheses.PolyMax.Realization.Tight.Interpolation
import Max.Hypotheses.PolyMax.Realization.Weights

/-! # Prescribed phases on two circles with shared poles -/

namespace Max.Hypotheses.PolyMax.Realization.Tight

open Electrostatics Modes Finset
open scoped RealInnerProductSpace

set_option autoImplicit false
noncomputable section

variable {D N d : ℕ} {p : Fin N → Space} {i j : Fin 3}

theorem supported (hp : Function.Injective p) (unit : ∀ l, ‖p l‖ = 1) (ne : i ≠ j)
    (s : Finset (Fin N)) (plane : ∀ l ∈ s, OnPlane i j (p l))
    (size : 2*d < s.card ∨ (2*d = s.card ∧ ∏ l ∈ s, coord i j (p l) = Complex.I)) :
    ∃ w : Fin N → ℝ, Cancels p w d ∧ ∀ x : Space, ∑ l, w l * ⟪x,p l⟫^d =
      (HarmonicJet.α * HarmonicJet.plane i j (fun r => x r)^d).re := by
  rcases size with more | ⟨eq, prod⟩
  · exact Modes.supported hp unit ne s plane more HarmonicJet.α
  let u (l : s) := p l.val
  have inj : Function.Injective u := hp.comp Subtype.val_injective
  have product : ∏ l, coord i j (u l) = Complex.I := (prod_attach s _).trans prod
  obtain ⟨b, lower, top⟩ := Tight.on_circle inj (fun _ => unit _) ne
    (fun l => plane _ l.property) (by simpa using eq : 2*d = Fintype.card s) product
  exact extend_mode (p := p) s b lower top

theorem family (hp : Function.Injective p) (unit : ∀ l, ‖p l‖ = 1)
    (rules : ∀ k ∈ Icc 2 D, ∃ s : Finset (Fin N),
      (∀ l ∈ s, OnPlane (if Even k then 0 else 1) (if Even k then 1 else 2) (p l)) ∧
      (2*k < s.card ∨ (2*k = s.card ∧ ∏ l ∈ s, coord
        (if Even k then 0 else 1) (if Even k then 1 else 2) (p l) = Complex.I)))
    (t : ℝ) : ∃ F : Family D N t, F.p = p ∧ F.mass = 0 := by
  have row (k) (hk : k ∈ Icc 2 D) :
      ∃ w : Fin N → ℝ, Cancels p w k ∧ ∀ x : Space,
        ∑ l, w l * ⟪x,p l⟫^k = HarmonicJet.piece k (fun r => x r) := by
    obtain ⟨s, plane, size⟩ := rules k hk
    have ne : (if Even k then 0 else 1 : Fin 3) ≠ (if Even k then 1 else 2) := by
      split <;> decide
    have h := Tight.supported hp unit ne s plane size
    by_cases even : Even k <;> simpa only [HarmonicJet.piece, even, if_true, if_false] using h
  choose! v lower top using row
  exact ⟨⟨p, hp, unit, 0, v, lower, top, 0, fun h => (h rfl).elim⟩, rfl, rfl⟩

end
end Max.Hypotheses.PolyMax.Realization.Tight

import Max.Hypotheses.PolyMax.Realization.Weights

/-! # Two meridians suffice for all the nested modes -/

namespace Max.Hypotheses.PolyMax.Realization

open Electrostatics Finset Filter Topology
open scoped RealInnerProductSpace

set_option autoImplicit false
noncomputable section

variable {D N : ℕ} {p : Fin N → Space}

/-- Only the largest even and odd degrees on their respective
coordinate circles constrain the sample counts. -/
def Covered (p : Fin N → Space) (D : ℕ) : Prop :=
  ∀ k ∈ Icc 2 D, 2*k+1 ≤ Fintype.card {l // p l (if Even k then 2 else 0) = 0}

theorem Covered.modes (cover : Covered p D)
    (hp : Function.Injective p) (unit : ∀ i, ‖p i‖ = 1) :
    ∃ v : ℕ → Fin N → ℝ, (∀ k ∈ Icc 2 D, Cancels p (v k) k) ∧
      ∀ k ∈ Icc 2 D, ∀ x : Space,
        ∑ i, v k i * ⟪x,p i⟫^k = HarmonicJet.piece k (fun j => x j) := by
  have row (k) (hk : k ∈ Icc 2 D) :
      ∃ w : Fin N → ℝ, Cancels p w k ∧ ∀ x : Space,
        ∑ i, w i * ⟪x,p i⟫^k = HarmonicJet.piece k (fun j => x j) := by
    let a : Fin 3 := if Even k then 2 else 0
    let s := univ.filter fun l => p l a = 0
    have size : 2*k < s.card := by
      simpa only [s, a, Fintype.card_subtype, Nat.succ_le_iff] using cover k hk
    by_cases he : Even k
    · have plane (l) (hl : l ∈ s) : Modes.OnPlane 0 1 (p l) := by
        intro i h0 h1
        have eq : i = 2 := by omega
        simpa only [a, if_pos he, eq] using (mem_filter.mp hl).2
      simpa only [Cancels, HarmonicJet.piece, if_pos he] using
        Modes.supported hp unit (by decide : (0 : Fin 3) ≠ 1) s plane size HarmonicJet.α
    have plane (l) (hl : l ∈ s) : Modes.OnPlane 1 2 (p l) := by
      intro i h1 h2
      have eq : i = 0 := by omega
      simpa only [a, if_neg he, eq] using (mem_filter.mp hl).2
    simpa only [Cancels, HarmonicJet.piece, if_neg he] using
      Modes.supported hp unit (by decide : (1 : Fin 3) ≠ 2) s plane size HarmonicJet.α
  choose! v lower top using row
  exact ⟨v, lower, top⟩

theorem Covered.signed (cover : Covered p D) (hp : Function.Injective p)
    (unit : ∀ i, ‖p i‖ = 1) (t : ℝ) : ∃ F : Family D N t, F.p = p ∧ F.mass = 0 := by
  obtain ⟨v, lower, top⟩ := cover.modes hp unit
  exact ⟨⟨p, hp, unit, 0, v, lower, top, 0, fun h => (h rfl).elim⟩, rfl, rfl⟩

theorem Covered.positive (cover : Covered p D) (hp : Function.Injective p)
    (unit : ∀ i, ‖p i‖ = 1) {w : Fin N → ℝ} (pos : ∀ i, 0 < w i)
    (area : Area p w D) (t : ℝ) : ∃ F : Family D N t, F.p = p ∧ F.Nonnegative := by
  obtain ⟨v, lower, top⟩ := cover.modes hp unit
  obtain ⟨B, good⟩ := positive_mix pos v D t
  exact ⟨⟨p, hp, unit, w, v, lower, top, B, fun _ => area⟩, rfl,
    good.frequently.mono fun _ h i => (h i).le⟩

end
end Max.Hypotheses.PolyMax.Realization

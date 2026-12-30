import Max.Hypotheses.PolyMax.Challenge.Height.Polynomial
import Max.Hypotheses.PolyMax.Challenge.Height.Quadratic

/-! # A bounded integer representative of the whole count spectrum

An array regular and nonneutral on all sheets has a whole neighborhood
with the same counts and sign pattern. The grid meets every such region.
-/

namespace Max.Hypotheses.PolyMax.Challenge.Chamber

open Height Filter Topology

set_option autoImplicit false
noncomputable section

variable {n : ℕ} {η : Slot n → ℝ}

open Sampling

/-- Stability is only needed at points where every signing is
regular and nonneutral. The starting point can be exceptional. -/
theorem representative (hn : 0 < n) {U : (Slot n → ℝ) → Prop}
    (stable : ∀ z, AllGood z → ∀ᶠ w in 𝓝 z, U w ↔ U z)
    (inside : ‖η‖ < 1) (near : ∀ᶠ z in 𝓝 η, U z) :
    ∃ p : Slot n → ℤ, (∀ j, (p j).natAbs ≤ budget n) ∧
      ‖grid p (budget n)‖ < 1 ∧ AllGood (grid p (budget n)) ∧ U (grid p (budget n)) := by
  obtain ⟨P,ne,deg,size,good⟩ := polynomial hn
  obtain ⟨p,bound,inner,live,ok⟩ :=
    Quadratic.sample ne deg size (fun z hz => stable z (good z hz)) inside near
  simp only [card_slot] at bound inner live ok
  exact ⟨p,bound,inner,good _ live,ok⟩

private def same (η z : Slot n → ℝ) :=
  spectrum z = spectrum η ∧ ∀ i, 0 < charges η i * charges z i

private theorem stable_same (η z : Slot n → ℝ) (g : AllGood z) :
    ∀ᶠ w in 𝓝 z, same η w ↔ same η z := by
  filter_upwards [g.near] with w hw
  unfold same
  rw [hw.2.1]
  exact and_congr_right fun _ =>
    ⟨fun s i => same_sign_trans (s i) (by rw [mul_comm]; exact hw.2.2 i),
      fun s i => same_sign_trans (s i) (hw.2.2 i)⟩

theorem AllGood.bounded (hn : 0 < n) (g : AllGood η) :
    ∃ (q : Fin n → ℤ) (b : Fin n → Fin 3 → ℤ),
      (∀ i, (q i).natAbs ≤ budget n) ∧ (∀ i j, (b i j).natAbs ≤ budget n) ∧
      AllGood (parameters (latticeSite ∘ b) (fun i => (q i : ℝ))) ∧
      spectrum (parameters (latticeSite ∘ b) (fun i => (q i : ℝ))) = spectrum η ∧
      ∀ i, 0 < charges η i * (q i : ℝ) := by
  obtain ⟨z,inside,gz,sz,sign⟩ := g.shrink
  have near := (stable_same η z gz).mono (fun _ h => h.mpr ⟨sz,sign⟩)
  obtain ⟨p,bd,_,good,counts,same⟩ := representative hn (stable_same η) inside near
  obtain ⟨q,b,lowq,lowb,all,h,s⟩ := integer_all (budget_pos n) bd good
  exact ⟨q,b,lowq,lowb,all,h.trans counts,fun i => same_sign_trans (same i) (s i)⟩

theorem record_grid (hn : 0 < n) :
    ∃ p : Slot n → ℤ, (∀ j, (p j).natAbs ≤ budget n) ∧
      ‖grid p (budget n)‖ < 1 ∧ AllGood (grid p (budget n)) ∧ Record (grid p (budget n)) := by
  obtain ⟨z,inside,g,r⟩ := exists_record hn
  exact representative hn (fun _ h => h.good.stable) inside
    (g.stable.mono fun _ h => h.mpr r)

end
end Max.Hypotheses.PolyMax.Challenge.Chamber

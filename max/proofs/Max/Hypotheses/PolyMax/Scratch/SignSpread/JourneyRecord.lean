import Max.Hypotheses.PolyMax.Scratch.SignSpread.JourneyMaximum

/-! # One more root at a prepared strict record

An exact split has one additional regular equilibrium. The exhaustive
selection survives on an open neighborhood of a separated array, so
we can impose the full chamber and reversal tests there. Such arrays
accumulate at the coincident reference. The new count is the previous
maximum plus one, with no assertion of maximality at the new size.
-/
namespace Max.Hypotheses.PolyMax.Scratch.SignSpread.JourneyRecord

open Electrostatics Challenge Set Filter Topology Record DeleteStart CancelSplit

set_option autoImplicit false
noncomputable section

open Challenge.Path (P)

variable {n : ℕ} {A : P n} {j : Fin n} {δ τ : ℝ}

structure Winner (δ τ : ℝ) (j : Fin n) (C : P (n+1)) : Prop where
  data : Prepared.Data C.1 C.2
  position : GeneralPosition C.1
  chamber : Chamber.AllGood (Height.parameters C.1 C.2)
  inventory : ∃ f : Fin (maxCount n + 1) → Space, Exhaustive δ τ C.1 C.2 0 j.succ f

theorem exact_count {C : P (n+1)} (h : Winner δ τ j C) :
    (equilibria C.2 C.1).encard = ↑(maxCount n+1 : ℕ) := by
  obtain ⟨_,pass⟩ := h.inventory
  exact pass.count

theorem smaller {C : P (n+1)} (h : Winner δ τ j C) {m : ℕ} (pos : 0 < m) (le : m ≤ n)
    {p : Fin m → Space} {q : Fin m → ℝ} (hp : Function.Injective p) (hq : ∀ i, q i ≠ 0) :
    (isolatedLocus p q).encard < (equilibria C.2 C.1).encard := by
  rw [exact_count h]
  exact (isolated_le_maxCount hp hq).trans_lt
    (ENat.coe_lt_coe.mpr (Nat.lt_succ_of_le (maxCount_mono pos le)))

theorem dense (data : Prepared.Data A.1 A.2) (full : Full A.1 A.2)
    (total : (∑ l, A.2 l) ≠ 0) (hn : 3 ≤ n) (j : Fin n) (ang : 0 < δ) (low : 0 < τ) :
    ∀ᶠ s in atTop, ∃ᶠ C in 𝓝 (add A j s), Winner δ τ j C := by
  let e : Space := EuclideanSpace.single (0 : Fin 3) (1 : ℝ)
  have he : ‖e‖ = 1 := by simp [e]
  filter_upwards [exact_connected data.inj data.active (.inl total) data.initial j he ang low]
    with s connected
  have mass : (∑ l, split A.2 j s l) ≠ 0 := (split_sum A.2 j s).trans_ne total
  have near : Tendsto (fun u => (shift A.1 j e u,split A.2 j s))
      (𝓝[≠] 0) (𝓝 (add A j s)) :=
    ((shift_tendsto A.1 j e).prodMk_nhds tendsto_const_nhds).mono_left nhdsWithin_le_nhds
  intro deny
  obtain ⟨u,⟨ok,U,op,con,old,stable⟩,bad⟩ :=
    (connected.and (near.eventually deny.eventually_nhds)).exists
  have all := eventually_exhaustive ok.sites ok.active mass ok.regular ok.finite
    (ok.count.trans (congrArg (· + 1) (JourneyMaximum.count (A := A) data full)))
    ok.pair op con old stable
  obtain ⟨C,⟨p,g,c⟩,w,no⟩ := ((GenericDense.full (by omega : 4 ≤ n+1)
    (shift A.1 j e u,split A.2 j s)).and_eventually (all.and bad)).exists
  exact no ⟨p,g,c,w⟩

end
end Max.Hypotheses.PolyMax.Scratch.SignSpread.JourneyRecord

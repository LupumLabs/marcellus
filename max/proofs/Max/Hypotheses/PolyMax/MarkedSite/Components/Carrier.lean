import Max.Hypotheses.PolyMax.MarkedSite.Components.Carrier.Anchors
import Max.Hypotheses.PolyMax.MarkedSite.Components.Carrier.Count
import Max.Hypotheses.PolyMax.MarkedSite.Components.Carrier.Pair

/-! # Quartic bound on spheres and planes carrying residual curves

`Carrier.bound` gives the universal sextic estimate. When the sites
are neither cospherical nor coplanar, two contacts suffice and their
markers can be chosen from five fixed labels. The strengths and
critical values may vary from carrier to carrier.
-/

namespace Max.Hypotheses.PolyMax.MarkedSite.Components.Carrier

open Set

set_option autoImplicit false
noncomputable section

variable {ι : Type*} [Fintype ι] {p : ι → Space}

/-- With full rank, four labels and one of five anchors encode the carrier. -/
theorem quartic (hp : Function.Injective p) (full : Full p) :
    (family p).Finite ∧ (family p).ncard ≤ 5 * Fintype.card ι ^ 4 := by
  classical
  obtain ⟨c,off⟩ := (finite_range p).exists_notMem
  obtain ⟨g,wide⟩ := (full.invert off).anchors
  let e := some ∘ g
  have card (i) : Fintype.card {j // j ≠ e i} = Fintype.card ι := by
    apply Nat.succ.inj
    simpa only [Fintype.card_option] using Fintype.card_congr (Equiv.optionSubtypeNe (e i))
  let z (i) := Fintype.equivOfCardEq (card i).symm
  let decode (w : Fin 5 × (Fin 4 → ι)) : Fin 4 → Option ι :=
    ![(z 0 (w.2 0)).val,(z 0 (w.2 1)).val,(z w.1 (w.2 2)).val,(z w.1 (w.2 3)).val]
  let R (w : Fin 5 × (Fin 4 → ι)) := Pair (augmented p c) (e 0) (e w.1) (decode w)
  rw [show 5 * Fintype.card ι ^ 4 = Fintype.card (Fin 5 × (Fin 4 → ι)) by
    simp]
  refine count_codes R (fun a b => Pair.scale a b) _ (original_scale c) ?_
  intro U hU
  obtain ⟨h,nz,eq,witness⟩ := codes hp off hU
  obtain ⟨j,a,pair,h₀,h₁,h₂,h₃⟩ :=
    select_pair (p := augmented p c) e 0 wide nz (fun i => witness (g i))
  let b := ![(z 0).symm ⟨a 0,h₀⟩,(z 0).symm ⟨a 1,h₁⟩,
    (z j).symm ⟨a 2,h₂⟩,(z j).symm ⟨a 3,h₃⟩]
  have same : decode (j,b) = a := by
    funext k
    fin_cases k <;> simp [decode,b]
  refine ⟨h,nz,eq,(j,b),?_⟩
  unfold R
  rw [same]
  exact pair

end
end Max.Hypotheses.PolyMax.MarkedSite.Components.Carrier

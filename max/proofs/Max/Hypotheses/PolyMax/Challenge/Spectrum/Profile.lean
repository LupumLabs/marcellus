import Max.Hypotheses.PolyMax.Challenge.Height.Representative
import Max.Hypotheses.PolyMax.Sheet.Mean

/-! # How many different tables of counts occur?

Record the isolated count at every relative signing. Where all signings
are regular and nonneutral the whole table is locally constant. Its
description length is polynomial even though it has exponentially many
entries. This is a cardinality estimate, with no efficiency guarantee.
-/

namespace Max.Hypotheses.PolyMax

open Electrostatics Height Filter Topology Set

set_option autoImplicit false
noncomputable section

variable {n : ℕ} {η : Slot n → ℝ}

def Sheet.tally (p : Fin n → Space) (q : Fin n → ℝ) (s : Sheet.Signs n) : ℕ :=
  (isolatedLocus p (Sheet.charges q s)).ncard

namespace Challenge.Chamber

/-- The entries are counts, not the positions of the roots. -/
@[ext] structure Profile (n : ℕ) where
  count : Sheet.Signs n → ℕ
  realized : ∃ η : Slot n → ℝ, AllGood η ∧ ∀ s, (count s : ℕ∞) = spectrum η s

theorem AllGood.tally (g : AllGood η) (s : Sheet.Signs n) :
    (Sheet.tally (positions η) (charges η) s : ℕ∞) = spectrum η s := by
  have eq : isolatedLocus (positions η) (Sheet.charges (charges η) s) =
      equilibria (Sheet.charges (charges η) s) (positions η) :=
    Subset.antisymm (fun _ h => mem_iff.mpr h.1) (le_isolated _ fun x hx =>
      ⟨hx,(g s).hessian x hx⟩)
  unfold Sheet.tally spectrum
  rw [(isolated_equilibria_finite ..).1.cast_ncard_eq,eq]

def AllGood.profile (g : AllGood η) : Profile n :=
  ⟨Sheet.tally (positions η) (charges η),η,g,g.tally⟩

namespace Profile

theorem mean (u : Profile n) (hn : 0 < n) :
    8 * (∑ s, u.count s) ≤ 2^n * Sheet.cubic n := by
  obtain ⟨η,g,eq⟩ := u.realized
  have same : u.count = Sheet.tally (positions η) (charges η) :=
    funext fun s => Nat.cast_injective (R := ℕ∞) ((eq s).trans (g.tally s).symm)
  rw [same]
  exact Sheet.mean hn g.good.injective g.good.active

private def label (u : Profile n) (η : Slot n → ℝ) : Prop :=
  ∀ s, (u.count s : ℕ∞) = spectrum η s

private theorem locally (u : Profile n) (g : AllGood η) :
    ∀ᶠ z in 𝓝 η, label u z ↔ label u η := by
  filter_upwards [g.near] with z h
  simp only [label,h.2.1]

private theorem interior (u : Profile n) :
    ∃ z, ‖z‖ < 1 ∧ ∀ᶠ w in 𝓝 z, label u w := by
  obtain ⟨η,g,eq⟩ := u.realized
  obtain ⟨z,small,gz,same,_⟩ := g.shrink
  exact ⟨z,small,(locally u gz).mono fun _ e => e.mpr fun s => by rw [same,eq]⟩

theorem family {J : Type*} [Fintype J] {u : J → Profile n} (hn : 0 < n)
    (inj : Function.Injective u) : Fintype.card J ≤ 2 ^ Size.bits n := by
  obtain ⟨P,ne,deg,_,good⟩ := polynomial hn
  have pos : 0 < Size.D n := by unfold Size.D; positivity
  have bound := label_bound (L := fun i => label (u i)) ne pos deg
    (fun i _ h => locally (u i) (good _ h)) (fun i => interior (u i))
    (fun i j z _ hi hj => inj (Profile.ext (funext fun s =>
      Nat.cast_injective (R := ℕ∞) ((hi s).trans (hj s).symm))))
  rw [card_slot] at bound
  exact bound.trans (Size.labels hn)

instance [NeZero n] : Finite (Profile n) := by
  by_contra! inf
  let f : Fin (2 ^ Size.bits n + 1) → Profile n := Infinite.natEmbedding _ ∘ Fin.val
  have h := family (u := f) (NeZero.pos n) ((Infinite.natEmbedding _).injective.comp Fin.val_injective)
  rw [Fintype.card_fin] at h
  exact Nat.not_succ_le_self _ h

instance [NeZero n] : Fintype (Profile n) := Fintype.ofFinite _

theorem card [NeZero n] : Fintype.card (Profile n) ≤ 2 ^ Size.bits n :=
  family (NeZero.pos n) Function.injective_id

end Profile
end Challenge.Chamber
end
end Max.Hypotheses.PolyMax

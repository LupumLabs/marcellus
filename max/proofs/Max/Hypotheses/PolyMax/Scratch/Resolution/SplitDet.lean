import Max.Hypotheses.PolyMax.Scratch.Resolution.Split
import Max.Hypotheses.PolyMax.Scratch.Resolution.BarrierGain

/-! # Branching components are components of a joint smallness set

Positive downstream rank forces a small normalized determinant at
every point. The component is therefore unchanged by intersecting the
field condition with the determinant condition. Counting the resulting
components that meet the core suffices to count all potential branches.
-/

namespace Max.Hypotheses.PolyMax.Scratch.Resolution.SplitDet

open Electrostatics Conditioned Component Set

set_option autoImplicit false
noncomputable section

variable {n j d L : ℕ} [NeZero n] {p : Fin n → Space} {q : Fin n → ℝ} {x : Space}
variable {U A : Set Space} {active : ∃ i, q i ≠ 0} {fee : ℕ → ℕ}

/-- Simultaneous smallness of the field and the normalized spatial determinant. -/
def thin (p : Fin n → Space) (q : Fin n → ℝ) (j L : ℕ) :=
  {x ∈ smallField p q (tau j) |
    (2:ℝ)^L * |(Conditioned.slope p q x)⁻¹ ^ 3 * (fderiv ℝ (field p q) x).det| < 1}

theorem subset (a : A ∈ nodes p active U j) (free : fee 1 = 0)
    (high : 0 < Tree.rank fee (children p active U) d j A) (f : 2 * L + 38 ≤ 2^j) :
    A ⊆ thin p q j L := by
  intro x hx
  have h := Split.inside a hx
  refine ⟨h,lt_of_not_ge fun low => ?_⟩
  exact Split.obstruction a free high (L := L+7) (by omega) x hx (BarrierGain.gain h.1 active low)

theorem label (a : A ∈ nodes p active U j) (free : fee 1 = 0)
    (high : 0 < Tree.rank fee (children p active U) d j A) (f : 2 * L + 38 ≤ 2^j)
    (hx : x ∈ A) : A = connectedComponentIn (thin p q j L) x := by
  have eq := Component.label p active U a hx
  have pc : IsPreconnected A := eq.symm ▸ isPreconnected_connectedComponentIn
  exact Subset.antisymm (pc.subset_connectedComponentIn hx (subset a free high f))
    ((connectedComponentIn_mono x (show thin p q j L ⊆ smallField p q (tau j)
      from fun _ h => h.1)).trans eq.ge)

/-- A counting reduction for all nodes with positive rank at one level. -/
theorem count (p : Fin n → Space) (active : ∃ i, q i ≠ 0) (U : Set Space)
    (free : fee 1 = 0) (d : ℕ) (f : 2 * L + 38 ≤ 2^j) :
    ((nodes p active U j).filter fun A => 0 < Tree.rank fee (children p active U) d j A).card ≤
      (connectedComponentIn (thin p q j L) '' (U ∩ core p q (tau j) ∩ thin p q j L)).encard := by
  rw [← encard_coe_eq_coe_finsetCard]
  apply encard_le_encard
  intro A h
  obtain ⟨a,high⟩ := Finset.mem_filter.mp h
  obtain ⟨x,hx,rfl⟩ := (member p active U).mp a
  have mem := mem_connectedComponentIn (core_small active hx.2)
  exact ⟨x,⟨hx,subset a free high f mem⟩,(label a free high f mem).symm⟩

end
end Max.Hypotheses.PolyMax.Scratch.Resolution.SplitDet

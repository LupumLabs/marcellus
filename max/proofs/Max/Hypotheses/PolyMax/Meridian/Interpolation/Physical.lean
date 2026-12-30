import Max.Hypotheses.PolyMax.Meridian.Interpolation.Orbit
import Max.Hypotheses.PolyMax.Meridian.Interpolation.Reverse

/-! # Inverse interpolation of the complete spatial zero set

The input tests one point per orbit and finitely many ordinary moments.
At equality in the meridian budget these tests prescribe every equilibrium
and its exact spatial order, including at every point of each circle.
-/

namespace Max.Hypotheses.PolyMax.Meridian.Interpolation.Family

open Electrostatics Orders Layers Finset

set_option autoImplicit false
noncomputable section

variable {ι : Type} (F : Family ι) {n : ℕ} {a q : Fin n → ℝ}

/-- Only lower jets at the upper representatives and lower moments are required. -/
structure Prescribed (a q : Fin n → ℝ) : Prop where
  lower : ∀ i k, k < (F.target i).order →
    iteratedFDeriv ℝ k (field (axis ∘ a) q) (embed (F.target i).z) = 0
  moments : ∀ k < F.infinity, moment a q k = 0

/-- Exact physical output of the interpolation problem. -/
structure Realizes (a q : Fin n → ℝ) : Prop where
  nonzero : ∀ j, q j ≠ 0
  roots : ∀ y, Equilibrium (axis ∘ a) q y ↔ ∃ i, y ∈ (F.target i).orbit
  jets : ∀ i y, y ∈ (F.target i).orbit →
    (∀ k < (F.target i).order, iteratedFDeriv ℝ k (field (axis ∘ a) q) y = 0) ∧
    iteratedFDeriv ℝ (F.target i).order (field (axis ∘ a) q) y ≠ 0
  moments : ∀ k < F.infinity, moment a q k = 0
  active : moment a q F.infinity ≠ 0

variable {F} in
theorem Realizes.prescribed (h : F.Realizes a q) : F.Prescribed a q :=
  ⟨fun i => (h.jets i _ (F.target i).embed_mem).1,h.moments⟩

theorem prescribed_iff (inside : ∀ j, a j ∈ F.domain) :
    F.Prescribed a q ↔ Constraints a q F.point F.order F.infinity := by
  constructor
  · intro h
    refine ⟨F.point_injective,fun p => (F.target p.1).pos,F.point_away inside,?_,h.moments⟩
    intro p k lt
    have eq : representative (embed (F.point p)) = (F.target p.1).z :=
      (F.target p.1).location_mem p.2
    rw [jet_representative,eq]
    exact h.lower p.1 k lt
  · intro h
    exact ⟨fun i => h.jets ⟨i,⟨0,(F.target i).copies_pos⟩⟩,h.moments⟩

variable [Fintype ι]

theorem prescribed_iff_rows (inj : Function.Injective a) (inside : ∀ j, a j ∈ F.domain) :
    F.Prescribed a q ↔ ∀ r, ∑ j, q j * F.row r (a j) = 0 :=
  (F.prescribed_iff inside).trans (F.constraints_iff inj inside)

theorem exhaust (size : n = F.cost + 1) (inj : Function.Injective a)
    (inside : ∀ j, a j ∈ F.domain) (h : F.Prescribed a q) (nz : ∀ j, q j ≠ 0)
    (S : Orders a q) :
    (∀ z, z ∈ S.roots ↔ z ∈ Set.range F.point) ∧
      (∀ p, S.order (F.point p) = F.order p) ∧ S.infinity = F.infinity :=
  ((F.prescribed_iff inside).mp h).exhaust inj nz S (by rw [F.sum_order,size])

theorem realizes (size : n = F.cost + 1) (inj : Function.Injective a)
    (inside : ∀ j, a j ∈ F.domain) (h : F.Prescribed a q) (nz : ∀ j, q j ≠ 0) :
    F.Realizes a q := by
  haveI : NeZero n := ⟨by omega⟩
  obtain ⟨S⟩ := exists_orders inj nz
  obtain ⟨roots,orders,inf⟩ := F.exhaust size inj inside h nz S
  refine ⟨nz,?_,?_,h.moments,inf ▸ S.active⟩
  · intro y
    rw [equilibrium_representative,← S.mem_iff,roots]
    constructor
    · rintro ⟨p,eq⟩
      refine ⟨p.1,Complex.ext (eq.symm ▸ (F.target p.1).location_re p.2) ?_⟩
      rw [← abs_of_nonneg (representative_upper y),← eq]
      exact (F.target p.1).location_height p.2
    · rintro ⟨i,hi⟩
      exact ⟨⟨i,⟨0,(F.target i).copies_pos⟩⟩,(show representative y = _ from hi).symm⟩
  · intro i y hy
    let p : F.Points := ⟨i,⟨0,(F.target i).copies_pos⟩⟩
    have first := S.first ((roots (F.point p)).mpr ⟨p,rfl⟩)
    rw [orders] at first
    have eq : representative y = F.point p := hy
    simp only [ne_eq,jet_representative a q y,eq]
    exact first

/-- Inverse collinear interpolation. The realizing strengths are unique
up to a common scalar even among vectors satisfying just the lower tests. -/
theorem solve (size : n = F.cost + 1) (inj : Function.Injective a)
    (inside : ∀ j, a j ∈ F.domain) :
    ∃ q : Fin n → ℝ, F.Realizes a q ∧
      ∀ p : Fin n → ℝ, F.Prescribed a p → ∃ c : ℝ, p = c • q := by
  obtain ⟨q,nz,null,uniq⟩ := Independent.annihilator F.independent
    (by rw [F.card_row,size]) inj inside
  refine ⟨q,F.realizes size inj inside ((F.prescribed_iff_rows inj inside).mpr null) nz,?_⟩
  exact fun p hp => uniq p ((F.prescribed_iff_rows inj inside).mp hp)

end
end Max.Hypotheses.PolyMax.Meridian.Interpolation.Family

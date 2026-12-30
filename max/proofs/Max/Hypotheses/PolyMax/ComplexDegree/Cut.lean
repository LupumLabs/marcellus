import Max.Hypotheses.PolyMax.ComplexDegree.Cut.Regular
import Max.Hypotheses.PolyMax.ComplexDegree.Cut.Powers
import Max.Hypotheses.PolyMax.ComplexDegree.Enumerate

/-! # Exact contact contributions to the common degree -/

namespace Max.Hypotheses.PolyMax.ComplexDegree

open Annulus ComplexRoots Filter Topology

set_option autoImplicit false
noncomputable section

namespace Cut

variable {n : ℕ} {p : Fin n → Space} {s : Finset (Fin n)} {j : Fin n}

theorem at_position (gp : General p) (weak : j ∉ s) (lo : 2 ≤ s.card) (hs : s.card ≤ 3)
    {x : V} {w : Fin n → ℂ} (h : Contact p j s x w) :
    ∃ X : Finset (Lift.Point n), X.card = 3^s.card * 2^(n-s.card) ∧
      ∀ z, z ∈ X ↔ pos z = x ∧ Solution p j s (pos z) (invDist z) := by
  classical
  obtain ⟨F,card,mem⟩ := power_choices (k := 3) s (by decide) (target_ne gp weak lo h)
  let lift (v) := pack x (raw s j v)
  have left (v) (hv : v ∈ F) : normalize s j (invDist (lift v)) = v :=
    norm_raw weak (Powers.nz gp weak lo h ((mem v).mp hv) j)
  have inj : Set.InjOn lift F := by
    intro v hv u hu eq
    calc
      v = normalize s j (invDist (lift v)) := (left v hv).symm
      _ = u := by rw [eq, left u hu]
  refine ⟨F.image lift, (Finset.card_image_iff.mpr inj).trans card, ?_⟩
  intro z
  rw [Finset.mem_image]
  constructor
  · rintro ⟨v,hv,rfl⟩
    exact ⟨rfl,Powers.solution gp weak lo h ((mem v).mp hv)⟩
  rintro ⟨rfl,sol⟩
  exact ⟨_, (mem _).mpr (sol.powers gp lo hs h),
    point_ext rfl (raw_norm (sol.nz j) weak)⟩

/-- Two positions, three inverse-distance choices on each contact
and two on each remaining label. Every listed lift is simple. -/
theorem count (gp : General p) (weak : j ∉ s) (lo : 2 ≤ s.card) (hs : s.card ≤ 3) :
    ∃ X : Finset (Lift.Point n), X.card = 2 * (3^s.card * 2^(n-s.card)) ∧
      (∀ z ∈ X, Seed.Valid p j ⟨.cut s,z⟩) ∧
      ∀ z, (model p j s).system z = 0 → (∀ i, invDist z i ≠ 0) → z ∈ X := by
  obtain ⟨T,card,mem⟩ := gp.contacts weak lo hs
  obtain ⟨X,size,hit⟩ := enumerate T (3^s.card * 2^(n-s.card)) id pos
      (fun z => Solution p j s (pos z) (invDist z)) Function.injective_id (by
        intro x hx
        obtain ⟨w,h⟩ := (mem x).mp hx
        exact at_position gp weak lo hs h)
  refine ⟨X, by rw [size,card], ?_, ?_⟩
  · intro z hz
    exact valid gp weak lo hs ((hit z).mp hz).2
  intro z root nz
  have sol := (root_iff weak).mp ⟨root,nz⟩
  exact (hit z).mpr ⟨⟨_,(mem _).mpr ⟨_,sol.contact⟩,rfl⟩,sol⟩

end Cut

end
end Max.Hypotheses.PolyMax.ComplexDegree

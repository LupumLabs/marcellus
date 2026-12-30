import Max.Hypotheses.PolyMax.ComplexDegree.Generic.Regular

/-! # Full simple fibers outside finitely many pencil parameters -/

namespace Max.Hypotheses.PolyMax.ComplexDegree

open Annulus ComplexRoots Filter Topology

set_option autoImplicit false
noncomputable section

variable {n : ℕ} {p : Fin n → Space} {j : Fin n} {a : Fin n → ℂ}

/-- Exact enumeration of the whole root set. Includes the assertion
that every root has injective derivative. -/
def Full (p : Fin n → Space) (a : Fin n → ℂ) : Prop :=
  ∃ S : Finset (Lift.Point n), S.card = degree n ∧
    (∀ z, z ∈ S ↔ Lift.system p a z = 0) ∧
    ∀ z ∈ S, Simple (Lift.system p a) z

theorem Full.simple (h : Full p a) (z : Lift.Point n) (root : Lift.system p a z = 0) :
    Simple (Lift.system p a) z := by
  obtain ⟨_,_,mem,ok⟩ := h
  exact ok z ((mem z).mpr root)

theorem Full.good (h : Full p a) (gp : General p) {B : ℕ} (b : Bounded (Lift.system p) B) :
    a ∈ b.good := by
  obtain ⟨S,size,_,ok⟩ := h
  intro c
  have sub : S ⊆ b.fiber a := fun z hz => b.mem.mpr (ok z hz)
  exact (bounded gp c _ (fun z hz => b.mem.mp hz)).trans (size ▸ Finset.card_le_card sub)

theorem pencil_maximal (gp : General p) (j : Fin n) (a : Fin n → ℂ) {B : ℕ}
    (b : Bounded (Lift.system p) B) : ∀ᶠ t in cofinite, strengths j a t ∈ b.good := by
  obtain ⟨S,list⟩ := Seed.catalog gp j
  obtain ⟨g,_,he⟩ := Seed.family list.valid a
  obtain ⟨t,inj,sol⟩ := he.exists
  have good : strengths j a t ∈ b.good := by
    intro c
    have sub : Finset.univ.image (fun s : S => Seed.lift p s (g s) t) ⊆
        b.fiber (strengths j a t) := by
      intro z hz
      obtain ⟨s,_,rfl⟩ := Finset.mem_image.mp hz
      exact b.mem.mpr (sol s)
    have le := Finset.card_le_card sub
    rw [Finset.card_image_of_injective _ inj, Finset.card_univ, Fintype.card_coe,
      list.count] at le
    exact (bounded gp c _ (fun z hz => b.mem.mp hz)).trans le
  exact Bounded.generic (h := b) good (pencil_strengths p j a)

/-- Every target strength vector is reached at parameter one, and all
but finitely many points on this pencil have exactly the given number
of roots, all simple. The target itself may be exceptional. -/
theorem pencil_full (gp : General p) (j : Fin n) (a : Fin n → ℂ) :
    ∀ᶠ t in cofinite, Full p (strengths j a t) := by
  let b := bounded gp
  filter_upwards [pencil_maximal gp j a b, pencil_regular gp j a] with t ha ok
  refine ⟨_,generic_eq gp b ha,fun z => ?_,fun _ hz => b.mem.mp hz⟩
  rw [b.mem]
  exact ⟨fun hz => hz.root,ok z⟩

end
end Max.Hypotheses.PolyMax.ComplexDegree

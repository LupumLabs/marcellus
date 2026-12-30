import Max.Hypotheses.PolyMax.ComplexDegree.Generic.Full
import Max.Hypotheses.PolyMax.ComplexDegree.Generic.Incidence
import Mathlib.Algebra.MvPolynomial.Funext
import Mathlib.Topology.Algebra.MvPolynomial

/-! # A polynomial exceptional set for exact simple fibers -/

namespace Max.Hypotheses.PolyMax.ComplexDegree

open Annulus ComplexRoots Filter Topology

set_option autoImplicit false
noncomputable section

variable {n : ℕ} {p : Fin n → Space}

theorem near_full (gp : General p) (j : Fin n) (a : Fin n → ℂ) :
    ∃ᶠ b in 𝓝 a, Full p b := by
  have cont : Continuous (strengths j a) := by
    apply continuous_pi
    intro i
    by_cases e : i = j <;> simp only [strengths,coeff,e,if_false,if_true] <;> fun_prop
  intro h
  have ev := (cont.tendsto 1).eventually (show ∀ᶠ b in 𝓝 (strengths j a 1), ¬ Full p b by
    rwa [strengths_one])
  obtain ⟨t,bad,ok⟩ := ((ev.filter_mono (nhdsWithin_le_nhds (s := {1}ᶜ))).and
    ((pencil_full gp j a).filter_mono (nhdsNE_le_cofinite 1))).exists
  exact bad ok

theorem full_iff (gp : General p) (a : Fin n → ℂ) :
    Full p a ↔ (¬ ∃ z, Lift.system p a z = 0 ∧ ¬ Simple (Lift.system p a) z) ∧
      ∃ x : Fin (degree n) → Lift.Point n, Function.Injective x ∧
        ∀ i, Lift.system p a (x i) = 0 := by
  classical
  constructor
  · intro h
    refine ⟨fun ⟨z,hz,neg⟩ => neg (h.simple z hz), ?_⟩
    obtain ⟨S,size,mem,_⟩ := h
    let e := (Fintype.equivFinOfCardEq (show Fintype.card S = degree n by
      rw [Fintype.card_coe,size])).symm
    exact ⟨fun i => (e i).val,Subtype.val_injective.comp e.injective,
      fun i => (mem _).mp (e i).property⟩
  rintro ⟨no,x,inj,root⟩
  have regular (z) (hz : Lift.system p a z = 0) : Simple (Lift.system p a) z := by
    by_contra neg
    exact no ⟨z,hz,neg⟩
  let b := bounded gp
  refine ⟨b.fiber a,le_antisymm (b.card a) ?_,?_,fun _ hz => b.mem.mp hz⟩
  · have sub : Finset.univ.image x ⊆ b.fiber a := by
      intro z hz
      obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp hz
      exact b.mem.mpr (regular _ (root i))
    simpa only [Finset.card_image_of_injective _ inj,Finset.card_univ,Fintype.card_fin]
      using Finset.card_le_card sub
  intro z
  rw [b.mem]
  exact ⟨fun h => h.root,regular z⟩

theorem stable_full (gp : General p) : Stable (Full p) := by
  have h : Joint (Lift.system p) := Lift.substitute p _ _
    (fun _ => CPoly.coord _) (fun _ => CPoly.coord _)
  exact (h.singular.not.and (h.many (degree n))).congr fun a => (full_iff gp a).symm

/-- A nonzero polynomial in the strengths outside whose zero locus
the whole system has exactly the stated degree and is regular.
No effective bound on this polynomial is asserted. -/
theorem full_polynomial (gp : General p) (j : Fin n) :
    ∃ D : MvPolynomial (Fin n) ℂ, D ≠ 0 ∧ ∀ a, MvPolynomial.eval a D ≠ 0 → Full p a := by
  obtain ⟨D,nz,eq⟩ := stable_full gp
  have witness : ∃ a, MvPolynomial.eval a D ≠ 0 := by
    by_contra! zero
    exact nz (MvPolynomial.funext fun a => by rw [zero,map_zero])
  obtain ⟨a,ha⟩ := witness
  have ev := (MvPolynomial.continuous_eval D).continuousAt.eventually_ne ha
  obtain ⟨b,full,nb⟩ := ((near_full gp j a).and_eventually ev).exists
  exact ⟨D,nz,fun c nc => (eq b c nb nc).mp full⟩

end
end Max.Hypotheses.PolyMax.ComplexDegree

import Max.Hypotheses.PolyMax.Scratch.Diagonal.RayPruneSectionTicket
import Max.Hypotheses.PolyMax.Axial.Rolle
import Mathlib.Analysis.Calculus.LocalExtr.Rolle

/-! # The same scalar event test controls every target height

An ordinary Rolle argument on one whole component charges an extra
unit beyond the derivative zeros. Derivatives are used only in the
open gap between two observations, including when one or both
observations lie on the limiting spheres.
-/
namespace Max.Hypotheses.PolyMax.Scratch.Diagonal.RayPruneSectionRolle

open Electrostatics RayPruneSectionGraph RayPruneSectionTrace RayPruneSectionPiece
open RayPruneSectionAnalytic RayPruneSectionEvent RayPruneSectionTicket Set Filter Topology

set_option autoImplicit false
noncomputable section

variable {n d : ℕ} {p : Fin n → Space} {q : Fin n → ℝ} {f : Frame p q}
  {r R t u : ℝ} {A T : Set ℝ}

theorem derivative (near : domain f ∈ 𝓝 u) : HasDerivAt (height f) (rate f u) u := by
  obtain ⟨g,G⟩ := local_graph f (mem_of_mem_nhds near)
  apply (RayPruneSectionEvent.scalar f (mem_of_mem_nhds near) G).congr_of_eventuallyEq
  have same := G.same
  rw [nhdsWithin_eq_nhds.mpr near] at same
  filter_upwards [same] with t ht
  exact congrArg Prod.fst ht.symm

theorem gap (ord : IsPreconnected A) (dom : A ⊆ domain f)
    {a b : ℝ} (ha : a ∈ A) (hb : b ∈ A) (lt : a < b) (level : height f a = height f b) :
    ∃ v ∈ Ioo a b, rate f v = 0 := by
  have sub := (ord.ordConnected.out ha hb).trans dom
  apply exists_hasDerivAt_eq_zero lt
    ((RayPruneSectionAnalytic.continuous f).fst.mono sub) level
  exact fun u hu => derivative (mem_of_superset (isOpen_Ioo.mem_nhds hu)
    (Ioo_subset_Icc_self.trans sub))

theorem level (ord : IsPreconnected A) (dom : A ⊆ domain f) (pay : Ticket (rate f) A d)
    (sub : T ⊆ A) (same : ∀ u ∈ T, height f u = t) :
    T.encard ≤ ↑(6*d+2 : ℕ) := by
  let Z := {u ∈ A | rate f u = 0}
  have cap : Z.encard ≤ ↑(6*d+1 : ℕ) :=
    piece pay (fun _ hu => hu.1) fun _ hu => hu.2
  have fin := finite_of_encard_le_coe cap
  rw [fin.encard_eq_coe_toFinset_card,ENat.coe_le_coe] at cap
  have test (S : Finset ℝ) (inc : ↑S ⊆ T) : S.card ≤ 6*d+2 := by
    apply (Finset.card_le_of_interleaved (t := fin.toFinset) ?_).trans (Nat.succ_le_succ cap)
    intro a ha b hb lt _
    have x := sub (inc ha)
    have y := sub (inc hb)
    obtain ⟨v,hv,zero⟩ := gap ord dom x y lt ((same a (inc ha)).trans (same b (inc hb)).symm)
    exact ⟨v,fin.mem_toFinset.mpr ⟨ord.ordConnected.out x y (Ioo_subset_Icc_self hv),zero⟩,hv⟩
  have finite := Axial.finite_of_card_bound test
  rw [finite.encard_eq_coe_toFinset_card,ENat.coe_le_coe]
  exact test finite.toFinset (by simp)

theorem all (h : Complete f r R) (pay : Paid (rate f) (patch f r R) d)
    (sub : T ⊆ patch f r R) (same : ∀ u ∈ T, height f u = t) :
    T.encard ≤ ↑(4*(6*d+2) : ℕ) := by
  apply four h sub
  intro v hv
  exact level isPreconnected_connectedComponentIn
    ((connectedComponentIn_subset _ _).trans RayPruneSectionTrace.subset)
    (pay v hv) inter_subset_right fun u hu => same u hu.1

end
end Max.Hypotheses.PolyMax.Scratch.Diagonal.RayPruneSectionRolle

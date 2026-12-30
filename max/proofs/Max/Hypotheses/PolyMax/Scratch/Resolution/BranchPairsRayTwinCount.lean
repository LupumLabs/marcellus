import Max.Hypotheses.PolyMax.Scratch.Resolution.BranchPairsRayTwinOuter

/-! # The entire physical inventory has seven roots

For each good choice of h the 4-source array has exactly seven
equilibria, all regular, for every sufficiently small positive t.
The admissible threshold on t may depend on h.
-/

namespace Max.Hypotheses.PolyMax.Scratch.Resolution.BranchPairsRayTwinCount

open Electrostatics Electrostatics.ExteriorStability Cascade Cascade.Scale
open BranchPairsRayTwinSmooth Filter Topology Metric SignSpread.StableCompact
open Set hiding center
open BranchPairsRayTwinRadii BranchPairsRayTwinModel BranchPairsRayTwinOld

set_option autoImplicit false
noncomputable section


open scoped Classical

def w (h t : ℝ) := Retain.path (p h) (q h) center (shift h) (c h) t

def roots (h t : ℝ) := {x | Equilibrium (w h t).1 (w h t).2 x}

variable {h : ℝ}

theorem old_pos (g : Radii h) (i) : 0 < q h i :=
  BranchPairsRayTwinData.pos (BranchPairsRayTwinOld.range g.positive g.small) i

theorem count (g : Radii h) :
    ∀ᶠ t in 𝓝[>] (0:ℝ), (roots h t).Finite ∧ (roots h t).ncard = 7 ∧
      ∀ x ∈ roots h t, Nondegenerate (w h t).1 (w h t).2 x := by
  let e : Space ↪ Space := ⟨fun v => v+shift h, add_left_injective _⟩
  let V := (BranchPairsRayTwinSix.list g).map e
  have eq (z : Space) : z ∈ V ↔ z ≠ shift h ∧ BranchPairsRayTwinOld.model h z = 0 := by
    rw [root_iff g.positive g.small,BranchPairsRayTwinSix.exact_list g]
    constructor
    · intro hz
      obtain ⟨v,hv,rfl⟩ := Finset.mem_map.mp hz
      simpa [e] using hv
    intro hz
    exact Finset.mem_map.mpr ⟨_,hz,sub_add_cancel z (shift h)⟩
  obtain ⟨y,dy,old,reg⟩ := background g.positive g.small
  have eqs := initial g.positive g.small
  obtain ⟨U,op,zoom⟩ := BranchPairsRayTwinZoom.zoom (reg _ eqs)
    (cp g.positive g.small) V eq
    (fun z hz => nonsingular g z ((eq z).mp hz).1 ((eq z).mp hz).2)
  obtain ⟨W,win,wy,sub⟩ : ∃ W ∈ 𝓝 center, Wᶜ ∈ 𝓝 y ∧ W ⊆ U := by
    obtain ⟨W,Y,uw,uy,oc,oy,d⟩ := t2_separation dy.symm
    exact ⟨U ∩ W,inter_mem op (uw.mem_nhds oc),
      mem_of_superset (uy.mem_nhds oy) fun x hx hw => disjoint_left.mp d hw.2 hx,inter_subset_left⟩
  have out := BranchPairsRayTwinOuter.dropped (p := p h) (q := q h)
    (BranchPairsRayTwinData.inj _) (fun i => (old_pos g i).ne')
    (Finset.sum_pos (fun i _ => old_pos g i) Finset.univ_nonempty).ne'
    eqs (reg _ ((old y).mpr (Or.inr rfl))) (fun x => (old x).mp)
    W win wy (shift h) (c h)
  filter_upwards [zoom W win sub,out.filter_mono nhdsWithin_le_nhds] with t a b
  obtain ⟨z,zout,nz,exh⟩ := b
  let H := W ∩ roots h t
  have all : roots h t = Insert.insert z H := by
    ext x
    constructor
    · intro hx
      exact (exh _ hx).symm.imp_right fun hx' => ⟨hx',hx⟩
    rintro (rfl|hx)
    · exact nz.1
    exact hx.2
  rw [all]
  obtain ⟨fin,card,valid⟩ := a
  refine ⟨fin.insert z,?_,forall_mem_insert.mpr ⟨nz,valid⟩⟩
  rw [ncard_insert_of_notMem (show z ∉ H from fun bad => zout bad.1) fin,
    show H.ncard = _ from card]
  simp [V,BranchPairsRayTwinSix.card]

end
end Max.Hypotheses.PolyMax.Scratch.Resolution.BranchPairsRayTwinCount

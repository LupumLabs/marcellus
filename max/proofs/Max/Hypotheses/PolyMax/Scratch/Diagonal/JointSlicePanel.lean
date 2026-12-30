import Max.Hypotheses.PolyMax.Scratch.Diagonal.JointSliceFreeze
import Max.Hypotheses.PolyMax.Scratch.Diagonal.JointSliceSweep

/-! # Time-preserving projections of compact polynomial regions -/
namespace Max.Hypotheses.PolyMax.Scratch.Diagonal.JointSlicePanel

open Set MvPolynomial JointSliceClosed JointSliceFreeze JointSliceSweep
  JointSliceSlab JointSliceRefuge
open scoped Classical
set_option autoImplicit false
noncomputable section

structure Panel (σ X : Type*) [Fintype σ] [TopologicalSpace X] (D : ℕ) where
  K : Set (Lift σ)
  cp : IsCompact K
  p : MvPolynomial (Option σ) ℝ
  deg : p.totalDegree ≤ D
  inside : localSet K p ⊆ interior K
  f : Lift σ → X
  cont : Continuous f
  bad : Finset ℝ
  size : bad.card ≤ D ^ (Fintype.card σ + 1)
  rise : ∀ x ∈ localSet K p, x none ∉ bad → Rise none (localSet K p) x

variable {σ X : Type*} [Fintype σ] [TopologicalSpace X] {D : ℕ} {J : Set ℝ}

def window (A : Set (ℝ × X)) (J : Set ℝ) := A ∩ {w | w.1 ∈ J}
def fiber (A : Set (ℝ × X)) (t : ℝ) := {x | (t,x) ∈ A}

namespace Panel

variable (P : Panel σ X D)

def body := localSet P.K P.p
def domain (J : Set ℝ) := slab none P.body J
def proj (z : Lift σ) := (z none,P.f z)
def image := P.proj '' P.body

theorem compact : IsCompact P.body := P.cp.inter_right
  (isClosed_le continuous_const P.p.continuous_eval)

theorem continuous : Continuous P.proj := (continuous_apply none).prodMk P.cont

theorem stable (cl : IsClosed J) (iv : Convex ℝ J)
    (ok : J.Subsingleton ∨ Disjoint J (P.bad : Set ℝ)) : Stable P.body J := by
  refine ⟨cl,iv,ok.imp_right fun sep x hx => P.rise x hx.1 ?_⟩
  exact disjoint_left.mp sep hx.2

theorem pieces (hd : 0 < D) (good : Stable P.body J) (ne : J.Nonempty) :
    ∃ F : Finset (Set (Lift σ)), F.card ≤ D ^ Fintype.card σ ∧
      (F : Set _) = parts (P.domain J) :=
  inventory P.cp P.inside hd P.deg good ne

theorem slice_connected (good : Stable P.body J) {C : Set (Lift σ)} (hc : C ∈ parts (P.domain J))
    {t : ℝ} (ht : t ∈ J) : IsConnected (fiber (P.proj '' C) t) := by
  obtain ⟨x,hx,rfl⟩ := hc
  have eq : fiber (P.proj '' connectedComponentIn (P.domain J) x) t =
      P.f '' slice none (connectedComponentIn (P.domain J) x) t := by
    ext y
    constructor
    · rintro ⟨z,hz,eq⟩
      exact ⟨z,⟨hz,congrArg Prod.fst eq⟩,congrArg Prod.snd eq⟩
    rintro ⟨z,⟨hz,et⟩,rfl⟩
    exact ⟨z,hz,Prod.ext et rfl⟩
  rw [eq]
  exact (connected P.compact good hx ht).image _ P.cont.continuousOn

theorem part_compact (cl : IsClosed J) {C : Set (Lift σ)} (hc : C ∈ parts (P.domain J)) :
    IsCompact C := by
  obtain ⟨x,hx,rfl⟩ := hc
  exact compact_component (JointSliceSlab.compact P.compact none cl) hx

theorem part_closed (hd : 0 < D) (good : Stable P.body J) (ne : J.Nonempty)
    {C : Set (Lift σ)} (hc : C ∈ parts (P.domain J)) :
    IsClosed C ∧ IsClosed (P.domain J \ C) := by
  obtain ⟨F,_,eq⟩ := P.pieces hd good ne
  refine ⟨(P.part_compact good.1 hc).isClosed,?_⟩
  have mem (A : Set (Lift σ)) : A ∈ F ↔ A ∈ parts (P.domain J) := by
    rw [← eq]; rfl
  have e : P.domain J \ C = ⋃ A ∈ F.erase C, A := by
    ext y
    constructor
    · rintro ⟨hy,no⟩
      have here := mem_connectedComponentIn hy
      exact mem_iUnion₂.mpr ⟨_,Finset.mem_erase.mpr
        ⟨fun es => no (es ▸ here),(mem _).mpr ⟨y,hy,rfl⟩⟩,here⟩
    intro h
    obtain ⟨A,ha,hy⟩ := mem_iUnion₂.mp h
    obtain ⟨diff,af⟩ := Finset.mem_erase.mp ha
    obtain ⟨a,_,rfl⟩ := (mem _).mp af
    obtain ⟨c,_,rfl⟩ := hc
    exact ⟨connectedComponentIn_subset _ _ hy,fun hy' => diff
      ((connectedComponentIn_eq hy).trans (connectedComponentIn_eq hy').symm)⟩
  rw [e]
  exact (F.erase C).finite_toSet.isClosed_biUnion
    (fun A ha => (P.part_compact good.1 ((mem A).mp (Finset.mem_of_mem_erase ha))).isClosed)

end Panel
end
end Max.Hypotheses.PolyMax.Scratch.Diagonal.JointSlicePanel

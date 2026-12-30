import Max.Hypotheses.PolyMax.Scratch.Diagonal.JointRows
import Max.Hypotheses.PolyMax.Scratch.Diagonal.JointExponent

/-! # Preserving a specified starting row while separating bias endpoints

The same placement is reused. For any original group containing a
retained anchor, debit the global row loss once, then take one row
per distinct bias endpoint, always keeping the anchor. No hypothesis
on how the original group was chosen is needed.
-/
namespace Max.Hypotheses.PolyMax.Scratch.Diagonal.JointAnchor

open Electrostatics RaySurface Set JointRows

set_option autoImplicit false
noncomputable section

open scoped ENNReal Classical

variable {n J : ℕ} {p : Fin n → Space} {q : Fin n → ℝ} {a : Plane}
  {T U V : Finset Space} {g : Space → Space} {G : Set Space}

variable {x : Space} {W : Finset Space} {e : ℕ}

theorem choose (x : Space) (hx : x ∈ V) (g : Space → Space) :
    ∃ Y ⊆ V, x ∈ Y ∧ InjOn g Y ∧ Y.image g = V.image g := by
  have each (y) (hy : y ∈ V.image g) : ∃ z ∈ V, g z = y ∧ (y = g x → z = x) := by
    by_cases eq : y = g x
    · exact ⟨x,hx,eq.symm,fun _ => rfl⟩
    obtain ⟨z,hz,rfl⟩ := Finset.mem_image.mp hy
    exact ⟨z,hz,rfl,fun h => (eq h).elim⟩
  choose! f mem right keep using each
  let Y := (V.image g).image f
  have sub : Y ⊆ V := by
    intro z hz
    obtain ⟨y,hy,rfl⟩ := Finset.mem_image.mp hz
    exact mem _ hy
  have xx : g x ∈ V.image g := Finset.mem_image_of_mem _ hx
  refine ⟨Y,sub,Finset.mem_image.mpr ⟨_,xx,keep _ xx rfl⟩,?_,?_⟩
  · intro z hz w hw eq
    obtain ⟨y,hy,rfl⟩ := Finset.mem_image.mp hz
    obtain ⟨v,hv,rfl⟩ := Finset.mem_image.mp hw
    rw [right _ hy,right _ hv] at eq
    exact congrArg f eq
  apply Finset.Subset.antisymm (Finset.image_subset_image sub)
  intro y hy
  exact Finset.mem_image.mpr ⟨_,Finset.mem_image_of_mem f hy,right _ hy⟩

theorem keep (h : Placement p q a U g) (inc : U ⊆ T)
    (cost : 2 * (T.card - U.card) ≤ 2^e) (sub : W ⊆ T) (many : 2^e < W.card)
    (hx : x ∈ U) (mem : x ∈ W) :
    ∃ Y ⊆ U, Y ⊆ W ∧ x ∈ Y ∧ W.card ≤ 4*Y.card ∧ InjOn g Y := by
  obtain ⟨Y,s,k,inj,id⟩ := choose x (Finset.mem_inter.mpr ⟨hx,mem⟩) g
  have cap := h.capacity (U ∩ W) Finset.inter_subset_left
  rw [← id,Finset.card_image_of_injOn inj] at cap
  have le := Finset.card_le_card (Finset.union_subset inc sub)
  have size := Finset.card_union_add_card_inter U W
  exact ⟨Y,s.trans Finset.inter_subset_left,s.trans Finset.inter_subset_right,k,by omega,inj⟩

theorem margin (h : Placement p q a U g) (inc : U ⊆ T)
    (lost : n + 2*J + U.card ≥ T.card)
    (enough : 2 * (n + 2*J) ≤ 2^e) (sub : W ⊆ T) (many : 2^e < W.card)
    (hx : x ∈ U) (mem : x ∈ W) :
    ∃ Y ⊆ U, Y ⊆ W ∧ x ∈ Y ∧ 2^e < 4*Y.card ∧ InjOn g Y := by
  obtain ⟨Y,s,w,k,c,inj⟩ := keep h inc (by omega) sub many hx mem
  exact ⟨Y,s,w,k,many.trans_le c,inj⟩

end
end Max.Hypotheses.PolyMax.Scratch.Diagonal.JointAnchor

import Max.Hypotheses.PolyMax.Scratch.SignSpread.ArcConflict

/-! # Joint angular separation on the original companion rows

Fix any retained start and any affordable subset of labels. A single
subset containing this start keeps all the requested component conditions
and has no direction in common across different rows, even if observers
and measured columns are varied independently over the entire table.
The polynomial loss is independent of the positions, strengths and
conditioning. This is exact projective separation, with no angle floor.
-/
namespace Max.Hypotheses.PolyMax.Scratch.SignSpread.ArcJoint

open Finset Filter DeleteWitness TubeWidth EventTube ArcConflict ArcColumn

set_option autoImplicit false
noncomputable section


open scoped Classical

variable {n d : ℕ} {A : Table n} {x : Space} {U T : Finset Space}

def Separate (A : Table n) (U : Finset Space) :=
  ∀ y ∈ U, ∀ z ∈ U, same A y z → y = z

def Shared (A : Table n) (e : ℕ) (x : Space) (S : Finset (Fin n)) (U : Finset Space) :=
  ∀ i ∈ S, ∀ y ∈ U, A.f y i ∈ cell A.p A.q i (2^share n e S.card) (A.f x i)

def Packed (A : Table n) (e : ℕ) : Prop :=
  ∀ x ∈ A.T, ∀ S ⊆ A.L, Fits n e S.card →
    ∃ U ⊆ A.T, x ∈ U ∧ 2^e < U.card * loss n ∧ Shared A e x S U ∧ Separate A U

variable [NeZero n]

theorem thin (h : Hard A d) (sub : T ⊆ A.T) (hx : x ∈ T) :
    ∃ U ⊆ T, x ∈ U ∧ T.card ≤ U.card * loss n ∧ Separate A U := by
  let B (y : Space) := T.filter (same A y)
  have m (y) (hy : y ∈ T) : y ∈ B y := mem_filter.mpr ⟨hy,self _ _⟩
  have r (y) (hy : y ∈ T) (z) (_ : z ∈ T) (e : z ∈ B y) : y ∈ B z :=
    mem_filter.mpr ⟨hy,sym (mem_filter.mp e).2⟩
  obtain ⟨V,inc,keep,le,sep⟩ := ArcPacking.pack hx B m r (fun y _ => cost h sub y)
  exact ⟨V,inc,keep,le,fun y hy z hz e => sep y hy z hz (mem_filter.mpr ⟨inc hz,e⟩)⟩

theorem pack (h : Hard A d) : Packed A (Rates.depth n d) := by
  intro y hy S inc fit
  obtain ⟨V,sub,keep,big,c⟩ := h.2.2.2.2.2.1.joint y hy S inc fit
  obtain ⟨W,inside,mem,le,sep⟩ := thin h sub keep
  exact ⟨W,inside.trans sub,mem,big.trans_le le,fun i hi z hz => c i hi z (inside hz),sep⟩

end
end Max.Hypotheses.PolyMax.Scratch.SignSpread.ArcJoint

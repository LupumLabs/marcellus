import Max.Hypotheses.PolyMax.Scratch.Diagonal.JointMixedCageTrack

/-! # Signed degree vanishes on each clopen part of the compact track

The empty last slice makes the time of each projected zero
unique. Delete the compact projection of the other part
of the track from the open interior. The selected projection then
traps the homotopy, whose last zero fiber is empty.
-/
namespace Max.Hypotheses.PolyMax.Scratch.Diagonal.JointMixedCageSlice

open Electrostatics Set Index JointMixedCageTrack
open scoped Classical

set_option autoImplicit false
noncomputable section

variable {n : ℕ} {p : Fin n → Space} {q Q : Fin n → ℝ} {b : ℝ} {K : Set Space}
  {U : Set (track p q Q K b)}

def zone (U : Set (track p q Q K b)) := interior K \ (proj '' Uᶜ)

theorem projection (cp : IsCompact K) (h : Guard p q Q K b)
    (part : IsClopen U) : IsCompact (proj '' U) := by
  haveI := isCompact_iff_compactSpace.mp (compact cp h)
  exact part.isClosed.isCompact.image continuous_subtype_val.snd

theorem accept (h : Guard p q Q K b)
    (U : Set (track p q Q K b))
    (z : track p q Q K b) : proj z ∈ zone U ↔ z ∈ U := by
  refine ⟨fun hz => by_contra fun no => hz.2 ⟨z,no,rfl⟩,fun hz => ⟨(inside h z).2,?_⟩⟩
  rintro ⟨u,no,eq⟩
  exact no ((injective h eq).symm ▸ hz)

def scaled (p : Fin n → Space) (q Q : Fin n → ℝ) (b : ℝ) (z : ℝ × Space) :=
  fieldAt p q Q (b * z.1,z.2)

theorem degree (cp : IsCompact K) (bp : 0 < b) (h : Guard p q Q K b)
    (part : IsClopen U)
    {T : Finset Space} (mem : ∀ x, x ∈ T ↔ x ∈ zone U ∧ field p q x = 0)
    (reg : ∀ x ∈ T, Nondegenerate p q x) :
    ∑ x ∈ T, orientation (fderiv ℝ (field p q) x).det = 0 := by
  have op : IsOpen (zone U) :=
    isOpen_interior.sdiff (projection cp h part.compl).isClosed
  have sub : proj '' U ⊆ zone U := by
    rintro _ ⟨z,hz,rfl⟩
    exact (accept h U z).mpr hz
  have smooth (t : ℝ) (_ : t ∈ Icc (0:ℝ) 1) (x) (hx : x ∈ zone U) :
      ContDiffAt ℝ 2 (scaled p q Q b) (t,x) := by
    have off := (h 0 ⟨le_rfl,bp.le⟩ x (interior_subset hx.1)).1
    let a (z : ℝ × Space) := (b*z.1,z.2)
    have diff : ContDiffAt ℝ 2 a (t,x) := by unfold a; fun_prop
    exact (JointMixedCageTrack.smooth off q Q (b*t)).comp (t,x) diff
  have trap (t) (ht : t ∈ Icc (0:ℝ) 1) (x) (hx : x ∈ zone U)
      (zero : scaled p q Q b (t,x) = 0) : x ∈ proj '' U := by
    have time : b*t ∈ Icc (0:ℝ) b :=
      ⟨mul_nonneg bp.le ht.1,mul_le_of_le_one_right bp.le ht.2⟩
    let z : track p q Q K b := ⟨(b*t,x),time,interior_subset hx.1,zero⟩
    exact ⟨z,(accept h U z).mp hx,rfl⟩
  have start : (fun y => scaled p q Q b (0,y)) = field p q := by
    funext y
    simp [scaled,initial]
  have finish (x) : x ∈ (∅ : Finset Space) ↔ x ∈ zone U ∧ scaled p q Q b (1,x) = 0 := by
    simp only [Finset.notMem_empty,false_iff,scaled,mul_one]
    rintro ⟨hx,zero⟩
    exact (lt_irrefl b) ((h b ⟨bp.le,le_rfl⟩ x (interior_subset hx.1)).2 zero).1
  have first (x) : x ∈ T ↔ x ∈ zone U ∧ scaled p q Q b (0,x) = 0 := by
    rw [mem]
    exact and_congr_right fun _ => by simp [scaled,initial]
  have all := LocalDegree.invariant op smooth (projection cp h part) sub trap first finish
    (by rw [start]; exact fun _ hx => (reg _ hx).2) (by simp)
  rwa [start,Finset.sum_empty] at all

end
end Max.Hypotheses.PolyMax.Scratch.Diagonal.JointMixedCageSlice

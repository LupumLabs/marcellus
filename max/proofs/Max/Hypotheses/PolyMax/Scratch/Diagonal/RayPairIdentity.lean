import Max.Hypotheses.PolyMax.Scratch.Diagonal.RayPairSplit

/-! # Reached positions at a coincident split

At zero separation the old and new arrays have equal fields and equal
pole sets. The full regular locus, its connected components along every
truncation and the actual reached set are unchanged. This identity is
separate from the construction with distinct sites.
-/

namespace Max.Hypotheses.PolyMax.Scratch.Diagonal.RayPairIdentity

open Electrostatics Level RayPairSplit RayBiasSites RayAtlas RayReached RayIntegral
open Set

set_option autoImplicit false
noncomputable section

variable {m : ℕ} {z : Fin m → Space} {A t : ℝ} {c x : Space}

theorem outside (x : Space) : (∀ i, x ≠ P 0 i) ↔ ∀ i, x ≠ sites i := by
  constructor
  · exact fun h j => by simpa only [P,Fin.cons_succ] using h j.succ
  intro h i
  cases i using Fin.cases with
  | zero => simpa [P] using h 3
  | succ j => simpa only [P,Fin.cons_succ] using h j

theorem regular : Regular (P 0) (Q A t 0) c x ↔ Regular sites (charges t) c x := by
  constructor
  · rintro ⟨off,v,b⟩
    rw [identical] at v b
    exact ⟨(outside x).mp off,v,b⟩
  rintro ⟨off,v,b⟩
  refine ⟨(outside x).mpr off,?_,?_⟩ <;> rw [identical] <;> assumption

theorem locus (A t : ℝ) (v : unitInterval → Space) :
    RayChart.locus (P 0) (Q A t 0) v = RayChart.locus sites (charges t) v := by
  ext
  exact regular

theorem domain (A t : ℝ) : Domain (P 0) (Q A t 0) = Domain sites (charges t) := by
  ext x
  simp only [Domain,mem_setOf_eq,Discriminant.critical,outside,identical]

theorem copy (s : Sample sites (charges t) 0 z) (A : ℝ) : Sample (P 0) (Q A t 0) 0 z :=
  ⟨s.inj,fun j => regular.mpr (s.reg j)⟩

theorem identical_ends (s : Sample sites (charges t) 0 z) (A : ℝ) :
    ends (copy s A) = ends s := by
  ext x
  simp only [RayReached.iff,domain,RayTrace.route,locus,identical]

theorem accessible (s : Sample sites (charges t) 0 z) (A : ℝ) (a : RaySurface.Plane) :
    RayDirection.Accessible (RayAngle.dir a) (copy s A) x ↔
      RayDirection.Accessible (RayAngle.dir a) s x := by
  rw [← fiber,← fiber,identical_ends,bearing,bearing,identical]

end
end Max.Hypotheses.PolyMax.Scratch.Diagonal.RayPairIdentity

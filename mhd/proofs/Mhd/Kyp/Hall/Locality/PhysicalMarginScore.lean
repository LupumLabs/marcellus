import Mhd.Kyp.Hall.Locality.PhysicalMargin
import Mhd.Kyp.Hall.Locality.PhysicalComplementComplete

/-!
# The objective depends only on the four values at zero

At unit normalized trace the free node coordinates cancel out of
the objective. They still enter the cone and the trace constraint.
-/

namespace Mhd.Kyp.Hall.Model.Cycle.Physical.Affine.Adjoint
noncomputable section

open Sampled

variable {m R : ℕ}

def Complement.score (h : Complement m R) : ℝ :=
  h.u.eval 0 + 2*h.p.eval 0 + 2*h.w.eval 0 - h.v.eval 0

/-- Feasibility in the reduced coordinates, without dense moment equations. -/
def Complement.normalized (h : Complement m R) : Prop :=
  ∃ b f : Fin (m/2) → ℝ,
    (∀ i, (scaled (gap (m := m) i) (h.atNode i) (b i) (f i)).PSD) ∧
    (h.u.eval 0+2*h.p.eval 0+2*h.w.eval 0)/4 + h.v.eval 0/4 +
      2*(∑ i, (2*f i-b i)) = 1

namespace Margin

theorem reduced_iff (t : ℝ) :
    (∃ Z, Dual m R Z ∧ constant m Z = t) ↔
    ∃ h : Complement m R, h.normalized ∧ 1/5 - 3/10*h.score = t := by
  constructor
  · rintro ⟨Z,⟨hp,hh,ht⟩,rfl⟩
    obtain ⟨h,b,f,rfl⟩ := moments_columns_iff_tuple.mp hh
    rw [Complement.tuple_trace] at ht
    refine ⟨h,⟨b,f,fun i => scaled_psd_of_displayed (gap_pos i) (hp i),ht⟩,?_⟩
    rw [Complement.tuple_constant,Complement.score]
    linarith only [ht]
  rintro ⟨h,⟨b,f,hp,ht⟩,rfl⟩
  refine ⟨h.tuple b f,⟨fun i => displayed_psd (gap_pos i) (hp i),?_,?_⟩,?_⟩
  · rw [Complement.tuple_columns]
    exact h.moments
  · rwa [Complement.tuple_trace]
  rw [Complement.tuple_constant,Complement.score]
  linarith only [ht]

/-- The maximum reduced score decides both feasibility questions at the same threshold. -/
theorem score_optimum (hm : 2 ≤ m) (R : ℕ) :
    ∃ s, IsGreatest {s | ∃ h : Complement m R, h.normalized ∧ h.score = s} s ∧
      IsGreatest {t | Admits m R t} (1/5 - 3/10*s) ∧
      (Fits m R ↔ s < 2/3) ∧ (ClosedFits m R ↔ s ≤ 2/3) := by
  obtain ⟨t,_,_,hp,hd⟩ := attained hm R
  obtain ⟨h,hn,rfl⟩ := (reduced_iff _).mp hd.1
  refine ⟨h.score,⟨⟨h,hn,rfl⟩,?_⟩,hp,?_,?_⟩
  · rintro _ ⟨g,hg,rfl⟩
    have hu := hd.2 ((reduced_iff _).mpr ⟨g,hg,rfl⟩)
    linarith only [hu]
  · rw [fits_iff_pos hp]
    constructor <;> intro h <;> linarith only [h]
  rw [closed_iff_nonneg hp]
  constructor <;> intro h <;> linarith only [h]

end Margin
end
end Mhd.Kyp.Hall.Model.Cycle.Physical.Affine.Adjoint

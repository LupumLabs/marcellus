import Mhd.Kyp.Hall.Locality.PhysicalAdjointEnvelope
import Mhd.Kyp.Hall.Locality.PhysicalAffine

/-!
# Four adjoint columns on the live grid

The column entries omit a common factor 4y. The moments restore
this factor and respect the two distinct physical degree bounds.
-/

namespace Mhd.Kyp.Hall.Model.Cycle.Physical.Affine.Adjoint
noncomputable section

open Polynomial Sampled Finset

structure Columns where
  u : ℝ
  p : ℝ
  w : ℝ
  v : ℝ

def Columns.act (z : Columns) (y u p w v : ℝ) :=
  z.u*(4*y*u) + z.p*(4*y*p) + z.w*(4*y*w) + z.v*(4*y*v)

structure Multiplier where
  U : Block
  V : Block

namespace Multiplier

def PSD (z : Multiplier) : Prop := z.U.PSD ∧ z.V.PSD

def trace (z : Multiplier) := z.U.trace + z.V.trace

def constant (z : Multiplier) (y : ℝ) := -z.U.a-z.V.a+7/5*y*(z.U.c+z.V.c)

def adjoint (z : Multiplier) (y : ℝ) : Columns :=
  ⟨z.V.a-z.U.a-y*z.V.b,z.U.a+z.U.b+z.V.b-y*z.V.c,
    -z.U.b-z.V.b,y*(z.U.b+z.U.c-z.V.c)⟩

def pair (z : Multiplier) (y u p w v : ℝ) :=
  (A y u p w v).pair z.U + (B y u p w v).pair z.V

theorem expansion (z : Multiplier) (y u p w v : ℝ) :
    z.pair y u p w v = z.constant y + (z.adjoint y).act y u p w v := by
  simp only [pair,Block.pair,A,B,constant,adjoint,Columns.act]
  ring

variable {z : Multiplier} {y u p w v : ℝ}

theorem PSD.pair_nonneg (hz : z.PSD) (h : Closed y u p w v) : 0 ≤ z.pair y u p w v :=
  add_nonneg (h.1.pair_nonneg hz.1) (h.2.pair_nonneg hz.2)

theorem PSD.pair_pos (hz : z.PSD) (ht : 0 < z.trace) (hy : 0 < y)
    (h : Test y u p w v) : 0 < z.pair y u p w v := by
  obtain ⟨ha,hb⟩ := (test_iff_pd hy).mp h
  rcases lt_or_ge 0 z.U.trace with hu|hu
  · exact add_pos_of_pos_of_nonneg (ha.pair_pos hz.1 hu) (hb.psd.pair_nonneg hz.2)
  have hv : 0 < z.V.trace := by unfold trace at ht; linarith only [ht,hu]
  exact add_pos_of_nonneg_of_pos (ha.psd.pair_nonneg hz.1) (hb.pair_pos hz.2 hv)

end Multiplier

def columns (m : ℕ) (Z : Fin (m/2) → Multiplier) (i : Fin (m/2)) :=
  (Z i).adjoint (gap (m := m) i)

def totalTrace (m : ℕ) (Z : Fin (m/2) → Multiplier) := ∑ i, (Z i).trace

def constant (m : ℕ) (Z : Fin (m/2) → Multiplier) :=
  ∑ i, (Z i).constant (gap (m := m) i)

/-- The additional site cost j is zero for p,w and one for u,v. -/
def Annihilates (m R j : ℕ) (z : Fin (m/2) → ℝ) : Prop :=
  ∀ f : ℝ[X], 2*f.natDegree+j ≤ R →
    ∑ i, z i * (4*gap (m := m) i * f.eval (gap (m := m) i)) = 0

structure Moments (m R : ℕ) (H : Fin (m/2) → Columns) : Prop where
  u : Annihilates m R 1 (fun i => (H i).u)
  p : Annihilates m R 0 (fun i => (H i).p)
  w : Annihilates m R 0 (fun i => (H i).w)
  v : Annihilates m R 1 (fun i => (H i).v)

variable {m R : ℕ} {H : Fin (m/2) → Columns} {Z : Fin (m/2) → Multiplier}

def applyAt (D : Design R) (y : ℝ) (z : Columns) :=
  z.act y (D.u.eval y) (D.p.eval y) (D.w.eval y) (D.v.eval y)

theorem Moments.cancel (hh : Moments m R H) (D : Design R) :
    ∑ i, applyAt D (gap (m := m) i) (H i) = 0 := by
  have odd (z : Fin (m/2) → ℝ) (hz : Annihilates m R 1 z)
      (f : ℝ[X]) (hf : f = 0 ∨ 2*f.natDegree+1 ≤ R) :
      ∑ i, z i * (4*gap (m := m) i * f.eval (gap (m := m) i)) = 0 := by
    rcases hf with rfl|h
    · simp
    exact hz f h
  simp only [applyAt,Columns.act,sum_add_distrib,odd _ hh.u _ D.hu,odd _ hh.v _ D.hv,
    hh.p D.p D.hp,hh.w D.w D.hw,add_zero]

def paired (m : ℕ) (Z : Fin (m/2) → Multiplier) (D : Design R) :=
  ∑ i, let y := gap (m := m) i
       (Z i).pair y (D.u.eval y) (D.p.eval y) (D.w.eval y) (D.v.eval y)

def Holds (D : Design R) (y : ℝ) :=
  Closed y (D.u.eval y) (D.p.eval y) (D.w.eval y) (D.v.eval y)

def ClosedFits (m R : ℕ) := ∃ D : Design R, ∀ i, Holds D (gap (m := m) i)

theorem paired_nonneg (hz : ∀ i, (Z i).PSD) {D : Design R}
    (h : ∀ i, Holds D (gap (m := m) i)) : 0 ≤ paired m Z D :=
  sum_nonneg fun i _ => (hz i).pair_nonneg (h i)

theorem paired_pos (hz : ∀ i, (Z i).PSD) (ht : 0 < totalTrace m Z) {D : Design R}
    (h : ∀ i, D.Passes (gap (m := m) i)) : 0 < paired m Z D := by
  obtain ⟨i,hi⟩ : ∃ i, 0 < (Z i).trace := by
    by_contra! hn
    exact ht.not_ge (sum_nonpos fun j _ => hn j)
  exact sum_pos' (fun j _ => (hz j).pair_nonneg (closed_of_test (gap_pos j) (h j)))
    ⟨i,mem_univ _,(hz i).pair_pos hi (gap_pos i) (h i)⟩

theorem paired_eq (D : Design R) (hh : Moments m R (columns m Z)) :
    paired m Z D = constant m Z := by
  simp only [paired,Multiplier.expansion,sum_add_distrib]
  exact add_eq_left.mpr (hh.cancel D)

/-- Zero constant suffices when the tuple has positive trace. -/
theorem exact_not_fits (hz : ∀ i, (Z i).PSD) (ht : 0 < totalTrace m Z)
    (hh : Moments m R (columns m Z)) (hc : constant m Z ≤ 0) : ¬Fits m R := by
  rintro ⟨D,h⟩
  exact hc.not_gt ((paired_pos hz ht h).trans_eq (paired_eq D hh))

theorem exact_obstruction (hm : 3 ≤ m) (hz : ∀ i, (Z i).PSD) (ht : 0 < totalTrace m Z)
    (hh : Moments m R (columns m Z)) (hc : constant m Z ≤ 0) :
    ¬(localWeakRates m R).Nonempty :=
  mt (weak_iff hm).mp (exact_not_fits hz ht hh hc)

theorem exact_closed (hz : ∀ i, (Z i).PSD) (hh : Moments m R (columns m Z))
    (hc : constant m Z < 0) : ¬ClosedFits m R := by
  rintro ⟨D,h⟩
  exact hc.not_ge ((paired_nonneg hz h).trans_eq (paired_eq D hh))

theorem ClosedFits.of_fits (h : Fits m R) : ClosedFits m R := by
  obtain ⟨D,hD⟩ := h
  exact ⟨D,fun i => closed_of_test (gap_pos i) (hD i)⟩

end
end Mhd.Kyp.Hall.Model.Cycle.Physical.Affine.Adjoint

import Mhd.Kyp.Hall.Locality.PhysicalAdjointComplement
import Mhd.Kyp.Hall.Locality.SampledRadius

/-!
# Weighted residual obstruction at a physical radius

The multiplier blocks must be positive semidefinite. The four moment
conditions apply only to the reference columns. Their discrepancies
from the actual adjoint are charged at the feasible sample bounds.
-/

namespace Mhd.Kyp.Hall.Model.Cycle.Physical.Affine.Adjoint
noncomputable section

open Finset Sampled

/-- The differentiated entries vanish identically at radius zero. -/
def residual (m R : ℕ) (Z : Fin (m/2) → Multiplier) (H : Fin (m/2) → Columns)
    (i : Fin (m/2)) : Columns :=
  let a := columns m Z i
  ⟨if R = 0 then 0 else a.u-(H i).u,a.p-(H i).p,a.w-(H i).w,
    if R = 0 then 0 else a.v-(H i).v⟩

def error (m R : ℕ) (Z : Fin (m/2) → Multiplier) (H : Fin (m/2) → Columns) :=
  ∑ i, let r := residual m R Z H i
       cost (gap (m := m) i) r.u r.p r.w r.v

variable {m R : ℕ} {Z : Fin (m/2) → Multiplier} {H : Fin (m/2) → Columns}

theorem error_uniform {e : ℝ}
    (hr : ∀ i, let r := residual m R Z H i
               |r.u| ≤ e ∧ |r.p| ≤ e ∧ |r.w| ≤ e ∧ |r.v| ≤ e) :
    error m R Z H ≤ 44/5*↑(m/2:ℕ)*e := by
  calc
    _ ≤ ∑ _ : Fin (m/2), 44/5*e := by
      refine sum_le_sum fun i _ => ?_
      obtain ⟨hu,hp,hw,hv⟩ := hr i
      exact cost_uniform (gap_pos i).le hu hp hw hv
    _ = _ := by rw [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul]; ring

theorem residual_act (D : Design R) (i : Fin (m/2)) (y : ℝ) :
    applyAt D y (columns m Z i) =
      applyAt D y (residual m R Z H i) + applyAt D y (H i) := by
  by_cases hr : R = 0
  · have hu := D.hu.resolve_right (by omega)
    have hv := D.hv.resolve_right (by omega)
    simp only [applyAt,Columns.act,residual,hr,if_true,hu,hv,Polynomial.eval_zero]
    ring
  simp only [applyAt,Columns.act,residual,if_neg hr]
  ring

theorem paired_le {D : Design R} (h : ∀ i, Holds D (gap (m := m) i))
    (hh : Moments m R H) : paired m Z D ≤ constant m Z + error m R Z H := by
  rw [← add_zero (constant m Z + _),← hh.cancel D]
  unfold constant error paired
  rw [← sum_add_distrib,← sum_add_distrib]
  refine sum_le_sum fun i _ => ?_
  let r := residual m R Z H i
  have he := (h i).le_cost (gap_pos i) (gap_le_one i) r.u r.p r.w r.v
  dsimp only
  rw [Multiplier.expansion]
  change (Z i).constant _ + applyAt D _ (columns m Z i) ≤ _
  rw [residual_act (H := H),← add_assoc]
  exact add_le_add_left (add_le_add_right he _) _

/-- A positive ordinary trace suffices. No normalization is required. -/
theorem residual_not_fits (hz : ∀ i, (Z i).PSD) (ht : 0 < totalTrace m Z)
    (hh : Moments m R H) (hc : constant m Z + error m R Z H ≤ 0) :
    ¬Fits m R := by
  rintro ⟨D,h⟩
  have hd (i) := closed_of_test (gap_pos i) (h i)
  exact hc.not_gt ((paired_pos hz ht h).trans_le (paired_le (D := D) hd hh))

theorem residual_obstruction (hm : 3 ≤ m) (hz : ∀ i, (Z i).PSD)
    (ht : 0 < totalTrace m Z) (hh : Moments m R H)
    (hc : constant m Z + error m R Z H ≤ 0) : ¬(localWeakRates m R).Nonempty :=
  mt (weak_iff hm).mp (residual_not_fits hz ht hh hc)

/-- A negative bound excludes even a design with singular sample blocks. -/
theorem residual_closed (hz : ∀ i, (Z i).PSD) (hh : Moments m R H)
    (hc : constant m Z + error m R Z H < 0) : ¬ClosedFits m R := by
  rintro ⟨D,h⟩
  exact hc.not_ge ((paired_nonneg hz h).trans (paired_le h hh))

theorem radius_lower (hm : 3 ≤ m) (h : ¬(localWeakRates m R).Nonempty) :
    R < weakRadius m ∧ R < strictRadius m := by
  obtain ⟨hw,_,_,hle,_⟩ := radius_bracket hm
  have hr : R < weakRadius m := by
    apply lt_of_not_ge
    intro he
    obtain ⟨l,hl,inst,B,hb,hs,hp⟩ := hw
    exact h ⟨l,hl,inst,B,fun i j hij => hb i j (he.trans_lt hij),hs,hp⟩
  exact ⟨hr,hr.trans_le hle⟩

end
end Mhd.Kyp.Hall.Model.Cycle.Physical.Affine.Adjoint

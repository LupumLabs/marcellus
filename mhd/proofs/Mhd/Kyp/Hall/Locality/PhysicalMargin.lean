import Mhd.Kyp.Hall.Locality.PhysicalMarginCompact
import Mhd.Kyp.Hall.Locality.PhysicalMarginDual
import Mhd.Kyp.Hall.Locality.PhysicalMarginOffset

/-!
# Attained primal and dual margins

The optimum lies between minus one and one fifth. A negative dual
constant is necessary and sufficient to exclude closed designs.
Exactly zero optimum means closed feasibility without strict feasibility.
-/

namespace Mhd.Kyp.Hall.Model.Cycle.Physical.Affine.Adjoint
noncomputable section

open Sampled Separation Finset

variable {m R : ℕ} {t : ℝ} {Z : Fin (m/2) → Multiplier}

namespace Margin

theorem dual_attained (h : IsGreatest {r | Admits m R r} t) :
    IsLeast {r | ∃ Z, Dual m R Z ∧ constant m Z = r} t := by
  obtain ⟨W,hp,ht,he⟩ := support h
  have hw : Dual m R W := ⟨hp,moments_of_bound he,ht⟩
  refine ⟨⟨W,hw,le_antisymm ?_ (weak_duality h.1 hw)⟩,?_⟩
  · exact (paired_eq (origin R) hw.2.1).symm.trans_le (he _)
  rintro _ ⟨Y,hy,rfl⟩
  exact weak_duality h.1 hy

/-- The two optima exist and agree in the normalized coordinates. -/
theorem attained (hm : 2 ≤ m) (R : ℕ) :
    ∃ t, -1 ≤ t ∧ t ≤ 1/5 ∧ IsGreatest {r | Admits m R r} t ∧
      IsLeast {r | ∃ Z, Dual m R Z ∧ constant m Z = r} t := by
  obtain ⟨r,hr⟩ := primal_attained hm R
  exact ⟨r,hr.2 (baseline m R),upper hm hr.1,hr,dual_attained hr⟩

private theorem relax {y : ℝ} {P : Block} (hy : 0 < y)
    (hp : (block (shift y t P)).PSD) (ht : 0 ≤ t) :
    P.PSD ∧ (0 < t → P.PD) := by
  have hn (x z : ℝ) : 0 ≤ (P.a-t)*x^2+2*P.b*x*z+(P.c-y*t)*z^2 := hp.quad x z
  constructor
  · rw [Block.psd_iff_quad]
    intro x z
    linarith only [hn x z,mul_nonneg ht (sq_nonneg x),
      mul_nonneg (mul_nonneg hy.le ht) (sq_nonneg z)]
  intro h
  rw [Block.pd_iff_quad]
  intro x z hx
  rcases hx with hx|hz
  · linarith only [hn x z,mul_pos h (sq_pos_of_ne_zero hx),
      mul_nonneg (mul_nonneg hy.le ht) (sq_nonneg z)]
  linarith only [hn x z,mul_nonneg ht (sq_nonneg x),
    mul_pos (mul_pos hy h) (sq_pos_of_ne_zero hz)]

theorem closed_iff_nonneg (h : IsGreatest {r | Admits m R r} t) :
    ClosedFits m R ↔ 0 ≤ t := by
  refine ⟨fun hc => h.2 (admits_zero.mpr hc),fun ht => ?_⟩
  obtain ⟨D,hd⟩ := h.1
  exact ⟨D,fun i => ⟨(relax (gap_pos i) (hd (i,true)) ht).1,
    (relax (gap_pos i) (hd (i,false)) ht).1⟩⟩

theorem fits_iff_pos (h : IsGreatest {r | Admits m R r} t) : Fits m R ↔ 0 < t := by
  constructor
  · intro hf
    obtain ⟨W,hw,he⟩ := (dual_attained h).1
    have ht : 0 < totalTrace m W := by
      apply lt_of_lt_of_le _ (normalizedTrace_le hw.1)
      rw [hw.2.2]
      exact zero_lt_one
    exact ((fits_iff_positive.mp hf) W hw.1 ht hw.2.1).trans_eq he
  intro ht
  obtain ⟨D,hd⟩ := h.1
  refine ⟨D,fun i => (test_iff_pd (gap_pos i)).mpr ?_⟩
  exact ⟨(relax (gap_pos i) (hd (i,true)) ht.le).2 ht,
    (relax (gap_pos i) (hd (i,false)) ht.le).2 ht⟩

theorem zero_iff (h : IsGreatest {r | Admits m R r} t) :
    t = 0 ↔ ClosedFits m R ∧ ¬Fits m R := by
  rw [closed_iff_nonneg h,fits_iff_pos h,not_lt,and_comm,le_antisymm_iff]

/-- Raise a negative dual constant to any larger value, keeping exact moments.
The new blocks are definite. Trace normalization is not imposed. -/
theorem strictify (hz : ∀ i, (Z i).PSD) (hh : Moments m R (columns m Z))
    (hn : constant m Z < 0) (ht : constant m Z < t) :
    ∃ W : Fin (m/2) → Multiplier, (∀ i, (W i).U.PD ∧ (W i).V.PD) ∧
      0 < totalTrace m W ∧ Moments m R (columns m W) ∧ constant m W = t := by
  obtain ⟨i,_,_⟩ := exists_ne_zero_of_sum_ne_zero hn.ne
  have hm : 2 ≤ m := by have := i.isLt; omega
  let W := offset m Z (t-constant m Z)
  have hp (j) : (W j).U.PD ∧ (W j).V.PD := offset_pd hz (sub_pos.mpr ht) j
  refine ⟨W,hp,?_,?_,?_⟩
  · have hu (j) : 0 < (W j).trace :=
      add_pos (add_pos (hp j).1.1 (hp j).1.right) (add_pos (hp j).2.1 (hp j).2.right)
    exact sum_pos' (fun j _ => (hu j).le) ⟨i,mem_univ _,hu i⟩
  · rwa [show columns m W = columns m Z from offset_columns]
  rw [show constant m W = _ from offset_constant hm,add_sub_cancel]

end Margin

/-- Closed infeasibility always has a strictly negative four-column witness. -/
theorem not_closed_iff : ¬ClosedFits m R ↔ ∃ Z : Fin (m/2) → Multiplier,
    (∀ i, (Z i).PSD) ∧ Moments m R (columns m Z) ∧ constant m Z < 0 := by
  constructor
  · intro hn
    have hm : 2 ≤ m := by
      by_contra! h
      exact hn ⟨Margin.origin R,fun i => by have := i.isLt; omega⟩
    obtain ⟨r,_,_,hp,hd⟩ := Margin.attained hm R
    have hr := lt_of_not_ge (mt (Margin.closed_iff_nonneg hp).mpr hn)
    obtain ⟨W,hw,he⟩ := hd.1
    exact ⟨W,hw.1,hw.2.1,he.trans_lt hr⟩
  rintro ⟨W,hp,hh,hc⟩
  exact exact_closed hp hh hc

/-- Every strict obstruction can be given constant zero, including those
on grids with no closed design. -/
theorem not_fits_iff_zero : ¬Fits m R ↔ ∃ Z : Fin (m/2) → Multiplier,
    (∀ i, (Z i).PSD) ∧ 0 < totalTrace m Z ∧ Moments m R (columns m Z) ∧
      constant m Z = 0 := by
  constructor
  · intro hn
    obtain ⟨W,hp,ht,hh,hc⟩ := not_fits_iff.mp hn
    rcases hc.eq_or_lt with he|he
    · exact ⟨W,hp,ht,hh,he⟩
    obtain ⟨Y,hy,hu,hv,hw⟩ := Margin.strictify hp hh he he
    exact ⟨Y,fun i => ⟨(hy i).1.psd,(hy i).2.psd⟩,hu,hv,hw⟩
  rintro ⟨W,hp,ht,hh,hc⟩
  exact exact_not_fits hp ht hh hc.le

end
end Mhd.Kyp.Hall.Model.Cycle.Physical.Affine.Adjoint

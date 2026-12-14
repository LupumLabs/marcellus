import Mhd.Kyp.Hall.Locality.PhysicalAlternativePencil

/-!
# Exact strict alternative for the physical radius

Failure of the open design test gives a positive-trace PSD multiplier
with four exact moment columns and nonpositive constant. A zero
constant is included, with no assumption of closed feasibility.
-/

namespace Mhd.Kyp.Hall.Model.Cycle.Physical.Affine.Adjoint
noncomputable section

open Sampled Finset

variable {m R : ℕ} {Z : Fin (m/2) → Multiplier}

private theorem paired_scale (D : Design R) (t : ℝ) :
    paired m Z (Design.combine t 0 D D) =
      constant m Z + t * ∑ i, applyAt D (gap (m := m) i) (columns m Z i) := by
  rw [paired,constant,mul_sum,← sum_add_distrib]
  refine sum_congr rfl fun i _ => ?_
  obtain ⟨hu,hp,hw,hv⟩ := Separation.combine_eval t 0 D D (gap (m := m) i)
  simp only [Multiplier.expansion,hu,hp,hw,hv,columns,applyAt,Columns.act]
  ring

private theorem cancel_of_nonpos (h : ∀ D : Design R, paired m Z D ≤ 0) (D : Design R) :
    ∑ i, applyAt D (gap (m := m) i) (columns m Z i) = 0 := by
  let x := ∑ i, applyAt D (gap (m := m) i) (columns m Z i)
  change x = 0
  by_contra hx
  have ht := h (Design.combine ((1-constant m Z)/x) 0 D D)
  rw [paired_scale] at ht
  change constant m Z + (1-constant m Z)/x*x ≤ 0 at ht
  rw [div_mul_cancel₀ _ hx] at ht
  linarith only [ht]

/-- Test each column on its full permitted polynomial space. -/
theorem paired_nonpos_iff :
    (∀ D : Design R, paired m Z D ≤ 0) ↔
      Moments m R (columns m Z) ∧ constant m Z ≤ 0 := by
  refine ⟨fun h => ?_,fun ⟨hh,hc⟩ D => (paired_eq D hh).trans_le hc⟩
  have hh : Moments m R (columns m Z) := by
    constructor <;> intro f hf
    · simpa [applyAt,Columns.act] using cancel_of_nonpos h
        ⟨f,0,0,0,.inr hf,by simp,by simp,.inl rfl⟩
    · simpa [applyAt,Columns.act] using cancel_of_nonpos h
        ⟨0,f,0,0,.inl rfl,hf,by simp,.inl rfl⟩
    · simpa [applyAt,Columns.act] using cancel_of_nonpos h
        ⟨0,0,f,0,.inl rfl,by simp,hf,.inl rfl⟩
    simpa [applyAt,Columns.act] using cancel_of_nonpos h
      ⟨0,0,0,f,.inl rfl,by simp,by simp,.inr hf⟩
  let D₀ : Design R := ⟨0,0,0,0,.inl rfl,by simp,by simp,.inl rfl⟩
  exact ⟨hh,(paired_eq D₀ hh).symm.trans_le (h D₀)⟩

def Obstructs (m R : ℕ) (Z : Fin (m/2) → Multiplier) : Prop :=
  (∀ i, (Z i).PSD) ∧ 0 < totalTrace m Z ∧ Moments m R (columns m Z) ∧ constant m Z ≤ 0

theorem not_fits_iff : ¬Fits m R ↔ ∃ Z, Obstructs m R Z := by
  constructor
  · intro h
    obtain ⟨Z,hp,ht,he⟩ := Separation.separate_designs h
    exact ⟨Z,hp,ht,paired_nonpos_iff.mp he⟩
  rintro ⟨Z,hp,ht,hh,hc⟩
  exact exact_not_fits hp ht hh hc

theorem fits_iff_positive : Fits m R ↔
    ∀ Z : Fin (m/2) → Multiplier, (∀ i, (Z i).PSD) → 0 < totalTrace m Z →
      Moments m R (columns m Z) → 0 < constant m Z := by
  constructor
  · rintro ⟨D,h⟩ Z hp ht hh
    exact (paired_pos hp ht h).trans_eq (paired_eq D hh)
  intro h
  by_contra hn
  obtain ⟨Z,hp,ht,hh,hc⟩ := not_fits_iff.mp hn
  exact hc.not_gt (h Z hp ht hh)

theorem no_weak_iff (hm : 3 ≤ m) :
    ¬(localWeakRates m R).Nonempty ↔ ∃ Z, Obstructs m R Z :=
  (not_congr (weak_iff hm)).trans not_fits_iff

theorem no_strict_iff (hm : 3 ≤ m) :
    ¬(localStrictRates m R).Nonempty ↔ ∃ Z, Obstructs m R Z :=
  (not_congr (strict_iff hm)).trans not_fits_iff

end
end Mhd.Kyp.Hall.Model.Cycle.Physical.Affine.Adjoint

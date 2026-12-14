import Mhd.Kyp.Hall.Locality.PhysicalBudgetMode
import Mhd.Kyp.Hall.Locality.SampledScalar

/-!
# Maximum budget over the live grid

The same price applies to weak and strict tests. A finite weak
realization is required before comparing ratios on singular faces.
-/

namespace Mhd.Kyp.Hall.Model.Cycle.Physical.Affine.Design
noncomputable section

open Sampled Mhd.Certificates

variable {m R : ℕ} (D : Design R) {y t : ℝ}

def cost (y : ℝ) := max (D.first y).price (D.second y).price

theorem beats_iff_cost (hy : 0 < y) (ht : 0 < t) :
    D.Beats t y ↔ D.Passes y ∧ D.cost y < t := by
  have det (a b c : ℝ) : 0 < a*(y*c)-(2*y*b)^2 ↔ 4*y*b^2 < a*c := by
    conv_rhs => rw [← mul_lt_mul_iff_right₀ hy]
    constructor <;> intro h <;> linarith only [h]
  rw [Beats,RankOneBudget.interior_price _ ht,RankOneBudget.interior_price _ ht,cost,max_lt_iff]
  simp only [first,second,RankOneBudget.det,det,Passes,Test]
  tauto

/-- Check compatibility on singular faces before using the ratios. -/
def Fundable (m : ℕ) : Prop :=
  ∀ k, let y := gap (m := m) k
       D.Covers (max 1 (D.cost y)) y

theorem fundable_iff :
    D.Fundable m ↔ ∀ k, ∃ r, 0 < r ∧ D.Covers r (gap (m := m) k) := by
  constructor
  · exact fun h k => ⟨_,zero_lt_one.trans_le (le_max_left _ _),h k⟩
  intro h k
  obtain ⟨t,ht,ha,hb⟩ := h k
  have hp : 0 < max 1 (D.cost (gap (m := m) k)) := zero_lt_one.trans_le (le_max_left _ _)
  exact ⟨((D.first _).price_iff ht ha hp).mpr ((le_max_left _ _).trans (le_max_right _ _)),
    ((D.second _).price_iff ht hb hp).mpr ((le_max_right _ _).trans (le_max_right _ _))⟩

def peak (m : ℕ) (hm : 3 ≤ m) : ℝ :=
  Finset.univ.sup' ⟨⟨0,by omega⟩,Finset.mem_univ _⟩ (fun i => D.cost (gap (m := m) i))

theorem covers_iff_peak (hm : 3 ≤ m) (ht : 0 < t) :
    (∀ k, D.Covers t (gap (m := m) k)) ↔ D.Fundable m ∧ D.peak m hm ≤ t := by
  rw [fundable_iff,peak,Finset.sup'_le_iff]
  constructor
  · intro h
    refine ⟨fun k => ⟨t,ht,h k⟩,fun k _ => ?_⟩
    exact max_le (((D.first _).price_iff ht (h k).1 ht).mp (h k).1)
      (((D.second _).price_iff ht (h k).2 ht).mp (h k).2)
  rintro ⟨hf,hp⟩ k
  obtain ⟨r,hr,ha,hb⟩ := hf k
  obtain ⟨h₁,h₂⟩ := max_le_iff.mp (hp k (Finset.mem_univ _))
  exact ⟨((D.first _).price_iff hr ha ht).mpr h₁,((D.second _).price_iff hr hb ht).mpr h₂⟩

theorem beats_iff_peak (hm : 3 ≤ m) (ht : 0 < t) :
    (∀ k, D.Beats t (gap (m := m) k)) ↔
      (∀ k, D.Passes (gap (m := m) k)) ∧ D.peak m hm < t := by
  simp only [beats_iff_cost _ (gap_pos _) ht,peak,Finset.sup'_lt_iff,Finset.mem_univ,
    forall_const,forall_and]

end
end Mhd.Kyp.Hall.Model.Cycle.Physical.Affine.Design

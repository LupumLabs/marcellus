import Mhd.Kyp.Hall.Locality.CosineExchange

/-!
# Sampled tolerance and least passing degree

The live grid and its signed moment tests use no storage model.
The physical threshold specializes the strict tolerance to one sixth.
-/

namespace Mhd.Kyp.Hall.Model.Cycle.Sampled
noncomputable section

open Mhd.Kyp.Hall.Locality.CosineExchange
open Mhd.Certificates.Polynomial.SignedMoments
open Mhd.Certificates.Polynomial.SignedMoments.Exchange

variable {m d : ℕ}

def gap (k : Fin (m/2)) := (1-node m k)/2

theorem gap_pos (k : Fin (m/2)) : 0 < gap (m := m) k :=
  half_pos (sub_pos.mpr (node_lt_one k))

def PassesAt (m d : ℕ) (η : ℝ) : Prop :=
  ∃ a : Coeff d, value a 1 = 1 ∧ ∀ i, |value a (node m i)| < η

def Passes (m d : ℕ) : Prop := PassesAt m d (1/6)

def scalarDegree (m : ℕ) : ℕ := sInf {d | Passes m d}

theorem passes_iff (m d : ℕ) :
    Passes m d ↔ ∀ w, Moments d (node m) w → 6 < mass w := by
  constructor
  · rintro ⟨a,ha,h⟩ w hw
    linarith only [hw.strict_bound ha h]
  intro h
  apply (strict_sixth_iff m d).mpr
  intro s hs
  rw [← mass_rule_product]
  exact h _ (rule_moments (node_injective _) hs)

theorem full_degree (m : ℕ) : Passes m (m/2) := by
  apply (strict_sixth_iff _ _).mpr
  intro s hs
  have h := Finset.card_le_univ s
  rw [Fintype.card_fin] at h
  omega

theorem passes_min (m : ℕ) : Passes m (scalarDegree m) :=
  Nat.sInf_mem (show {d | Passes m d}.Nonempty from ⟨_,full_degree m⟩)

/-- A finite test for an upper bound on the least scalar degree. -/
theorem degree_le_iff (m d : ℕ) :
    scalarDegree m ≤ d ↔ ∀ s : Finset (Fin (m/2)), s.card = d+1 →
      6 < ∑ i ∈ s, |∏ j ∈ s.erase i, (1-node m j)/(node m i-node m j)| := by
  rw [← strict_sixth_iff]
  change scalarDegree m ≤ d ↔ Passes m d
  refine ⟨fun hd => (passes_iff _ _).mpr fun w hw =>
    (passes_iff _ _).mp (passes_min m) w (hw.weaken hd),fun hd => ?_⟩
  exact Nat.sInf_le (s := {e | Passes m e}) hd

end
end Mhd.Kyp.Hall.Model.Cycle.Sampled

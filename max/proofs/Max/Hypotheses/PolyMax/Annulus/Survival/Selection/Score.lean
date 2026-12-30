import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp

/-! # A logarithmic reward for large groups of passing signs -/

namespace Max.Hypotheses.PolyMax.Annulus.Survival.Selection

open Filter Topology Set
open scoped ComplexConjugate

set_option autoImplicit false
noncomputable section

open Finset
open scoped Classical

variable {m : ℕ} {ε : ℝ} {t : Fin m → ℝ} {s : Finset (Fin m)}

def mass (ε : ℝ) (s : Finset (Fin m)) : ℝ := s.card + ε*m

theorem mass_pos (hm : 0 < m) (he : 0 < ε) (s : Finset (Fin m)) :
    0 < mass ε s := by unfold mass; positivity

theorem card_le_mass (he : 0 < ε) (s : Finset (Fin m)) : (s.card:ℝ) ≤ mass ε s :=
  le_add_of_nonneg_right (by positivity)

/-- The extra mass keeps the empty choice finite. It also prevents
a small set of large deficits from moving the mean too far. -/
def gain (ε : ℝ) (t : Fin m → ℝ) (s : Finset (Fin m)) : ℝ :=
  Real.log (mass ε s / m) - (∑ i ∈ s, t i) / mass ε s

theorem gain_le (hm : 0 < m) (he : 0 < ε) (small : ε ≤ 1)
    (ht : ∀ i, 0 ≤ t i) (s : Finset (Fin m)) : gain ε t s ≤ 1 := by
  have h := mass_pos hm he s
  have cap : mass ε s / m ≤ 2 := by
    rw [div_le_iff₀ (by positivity : (0:ℝ) < m),two_mul]
    exact add_le_add (Nat.cast_le.mpr (card_finset_fin_le s))
      (mul_le_of_le_one_left (by positivity) small)
  unfold gain
  exact (sub_le_self _ (div_nonneg (sum_nonneg fun i _ => ht i) h.le)).trans
    ((Real.log_le_sub_one_of_pos (by positivity)).trans (by linarith))

theorem few (hm : 0 < m) (he : 0 < ε) (ht : ∀ i, 0 ≤ t i) (hs : (s.card:ℝ) ≤ ε*m) :
    gain ε t s ≤ Real.log (2*ε) := by
  have h := mass_pos hm he s
  unfold gain
  refine (sub_le_self _ (div_nonneg (sum_nonneg fun i _ => ht i) h.le)).trans
    (Real.log_le_log (by positivity) ?_)
  rw [div_le_iff₀ (by positivity : (0:ℝ) < m),mul_assoc,two_mul]
  exact add_le_add hs le_rfl

def Sparse (ε : ℝ) (t : Fin m → ℝ) : Prop :=
  (((univ.filter fun i => 1 ≤ t i).card : ℕ) : ℝ) ≤ ε/8 * m

/-- All deficits below one already give enough mass. -/
theorem Sparse.large (h : Sparse ε t) (hm : 0 < m) (he : 0 < ε) (small : ε ≤ 1) :
    ∃ s : Finset (Fin m), (∀ i ∈ s, t i ≤ 1) ∧ -2 ≤ gain ε t s := by
  let s := univ.filter fun i => ¬ 1 ≤ t i
  have ht : ∀ i ∈ s, t i ≤ 1 := fun _ hi => (not_le.mp (mem_filter.mp hi).2).le
  refine ⟨s,ht,?_⟩
  have card : (((univ.filter fun i => 1 ≤ t i).card:ℕ):ℝ) + s.card = m := by
    exact_mod_cast (card_filter_add_card_filter_not (s := univ) (fun i => 1 ≤ t i)).trans
      (by simp)
  have hmass := mass_pos hm he s
  have tot : (∑ i ∈ s, t i) / mass ε s ≤ 1 := by
    rw [div_le_iff₀ hmass,one_mul]
    refine le_trans ?_ (card_le_mass he s)
    simpa using sum_le_sum ht
  have half : (1:ℝ)/2 ≤ mass ε s / m := by
    rw [le_div_iff₀ (by positivity : (0:ℝ) < m)]
    unfold Sparse at h
    linarith only [card,h,card_le_mass he s,
      mul_le_of_le_one_left (Nat.cast_nonneg m : (0:ℝ) ≤ m) small,Nat.cast_nonneg (α := ℝ) m]
  have lo := Real.log_le_log (by norm_num : (0:ℝ) < 1/2) half
  rw [one_div,Real.log_inv] at lo
  unfold gain
  linarith [Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 2)]

end
end Max.Hypotheses.PolyMax.Annulus.Survival.Selection

import Max.Hypotheses.PolyMax.Scratch.Diagonal.JointThresholdDomain
import Max.Hypotheses.PolyMax.Scratch.Diagonal.JointPowerArea
import Max.Hypotheses.PolyMax.Scratch.Diagonal.JointCoulomb

/-! # All crossings of a relative field level have polynomial angular cost

At any level at least 2⁻⁽ᵈ⁺¹⁾ each site's entire positive level has
angular multiplicity at most 2¹⁶⁸ n³⁰ (d+1)⁶. One equilibrium and
one active charge suffice. The level need not be regular, the sites
need not be distinct, and no assumption on a reached set enters.
-/
namespace Max.Hypotheses.PolyMax.Scratch.Diagonal.JointThresholdArea

open Electrostatics Conditioned JointThresholdDomain JointDepth JointLimited JointProbe
open Resolution.SplitScale Set MeasureTheory
open scoped ENNReal

set_option autoImplicit false
noncomputable section

variable {n d : ℕ} {p : Fin n → Space} {q : Fin n → ℝ} {z : Space} {t : ℝ}

theorem two (active : ∃ j, q j ≠ 0) (root : Equilibrium p q z) : 2 ≤ n := by
  obtain ⟨i,hi⟩ := active
  by_contra! bad
  have hz := root.2
  rw [field, Finset.sum_eq_single i] at hz
  · exact (smul_ne_zero (div_ne_zero hi (pow_ne_zero 3 (dist_pos.mpr (root.1 i)).ne'))
      (sub_ne_zero.mpr (root.1 i))) hz
  · exact fun j _ ne => (ne (Fin.ext (by omega))).elim
  · simp

theorem terms (hn : 2 ≤ n) : Fintype.card (Fin n ⊕ Fin n) ≤ n^3 := by
  rw [Fintype.card_sum,Fintype.card_fin,← two_mul]
  exact (Nat.mul_le_mul_right n hn).trans
    (by rw [← sq]; exact Nat.pow_le_pow_right (by omega) (by decide))

variable [NeZero n]

theorem resolves (active : ∃ j, q j ≠ 0) (ht : 1/2^(d+1) ≤ t) {i : Fin n} {x : Space}
    (hx : x ∈ surface p q t i) {G : ℝ} (le : G ≤ gap p x * slope p q x) :
    4 * (1/2^(d+3)) * G ≤ field p q x 0 := by
  have hs := slope_pos active hx.1.1
  have e : field p q x 0 = t * dist x (p i) * slope p q x := sub_eq_zero.mp hx.2
  have a : 4 * (1/2^(d+3)) ≤ t := by
    refine le_trans ?_ ht
    rw [pow_add,pow_add]
    field_simp
    norm_num
  rw [e, mul_assoc t]
  apply le_trans (mul_le_mul_of_nonneg_left le (by positivity))
  exact mul_le_mul a (mul_le_mul_of_nonneg_right (nearest p x i) hs.le)
    (mul_pos (gap_pos hx.1.1) hs).le ((by positivity : (0:ℝ) ≤ 1/2^(d+1)).trans ht)

theorem charge (active : ∃ j, q j ≠ 0) (root : Equilibrium p q z)
    (ht : 1/2^(d+1) ≤ t) (i : Fin n) :
    RayApart.charge p q (surface p q t i) ≤ (JointDepth.budget n d : ℝ≥0∞) := by
  obtain ⟨A⟩ := atlas active root ((by positivity : (0:ℝ) < 1/2^(d+1)).trans_le ht) i
  have lim (D : ℕ) : Limited (surface p q t i) n D :=
    JointPowerArea.limited (above_open p q) (fun _ h => h.1)
      (JointThreshold.formula p q t i) le_rfl (terms (two active root)) A D
  obtain ⟨F,low,hit⟩ := JointCoulomb.models p q active (d+3)
  have e := JointTransfer.over (lim _) (p := p) (q := q) inter_subset_left A F low
    (by positivity : (0:ℝ) < 1/2^(d+3)) (by
      intro x hx _
      obtain ⟨f,E,fit,le⟩ := hit _ hx.1.1
      exact ⟨f,E,fit,resolves active ht hx le⟩)
  have a : Fintype.card (Fin n × Fin 3 × Bool) = 6*n := by simp; ring
  have b : Fintype.card (Fin 3 ⊕ Fin n ⊕ Fin n) = 3+2*n := by simp; ring
  rw [a,b] at e
  exact e.trans (Nat.cast_le.mpr (JointDepth.cost (NeZero.pos _) d))

end
end Max.Hypotheses.PolyMax.Scratch.Diagonal.JointThresholdArea

import Max.Hypotheses.PolyMax.Scratch.Diagonal.RayFoldLoss
import Mathlib.MeasureTheory.Integral.Lebesgue.Markov

/-! # Simultaneous strict tests on the remaining reached positions

Besides lying outside every eligible fold and support neighborhood,
the force there is small relative to both unsigned and signed scales.
All choices of a nearest label are covered, including distance ties.
The scales and all eligibility tests are fixed before selecting a ray.
-/

namespace Max.Hypotheses.PolyMax.Scratch.Diagonal.RayFoldHard

open Electrostatics Conditioned Resolution.SplitScale RayAtlas RaySplit RayClusterLoss
open RayFoldLoss Set MeasureTheory
open scoped ENNReal

set_option autoImplicit false
noncomputable section

variable {n L b : ℕ} [NeZero n] {p : Fin n → Space} {q : Fin n → ℝ}
  {x c : Space} {C D : ℝ} {s t : Finset (Fin n)}

def weight (L : ℕ) : ℝ≥0∞ := ((2^L:ℝ≥0∞)^2)⁻¹

def bought (p : Fin n → Space) (q : Fin n → ℝ) (L b : ℕ) (D : ℝ) :=
  paid p q L b D ∪ {x | weight L ≤ best p q x}

structure Hard (p : Fin n → Space) (q : Fin n → ℝ) (L b : ℕ) (D : ℝ)
    (x : Space) : Prop where
  away : x ∉ paid p q L b D
  fails : ¬RayFoldSignal.passes p q L x
  unsigned : 2^L * ‖field p q x‖ < gap p x * slope p q x
  signed : ∀ (i : Fin n) (s : Finset (Fin n)), Layout p x (p i) s →
    2^L * ‖field p q x‖ < RayDipoleFee.scale p q (p i) s x

theorem measurable (p : Fin n → Space) (q : Fin n → ℝ) (L b : ℕ) (D : ℝ) :
    MeasurableSet (bought p q L b D) :=
  ((RayFoldZone.isOpen ..).union (RayClusterZone.isOpen ..)).measurableSet.union
    (measurableSet_le measurable_const (RayClusterLoss.measurable ..))

omit [NeZero n] in
theorem unique (h : Layout p x c s) (g : Layout p x c t) : s = t := by
  have sub {u v : Finset (Fin n)} (a : Layout p x c u) (b : Layout p x c v) : u ⊆ v := by
    intro i hi
    by_contra hv
    exact (b.far i (Finset.mem_compl.mpr hv)).not_ge (a.near i hi)
  exact Finset.Subset.antisymm (sub h g) (sub g h)

theorem hard (legal : x ∈ Domain p q) (h : x ∉ bought p q L b D) :
    Hard p q L b D x := by
  have out : x ∉ paid p q L b D := fun hx => h (Or.inl hx)
  have bad : ¬ (ENNReal.ofReal ((2:ℝ)^L) ^ 2)⁻¹ ≤ best p q x := by
    rw [ENNReal.ofReal_pow (by norm_num : (0:ℝ) ≤ 2),ENNReal.ofReal_ofNat]
    exact fun hx => h (Or.inr hx)
  have one := one_le_pow₀ (n := L) (show (1:ℝ) ≤ 2 by norm_num)
  refine ⟨out,fun hx => out (Or.inl (RayFoldZone.includes hx b)),?_,?_⟩
  · by_contra! le
    apply bad
    apply le_trans _ (le_max_left ..)
    rw [RaySlopeWeight.weight,ENNReal.inv_le_inv]
    exact pow_le_pow_left₀ (by positivity) (ENNReal.ofReal_le_ofReal
      (max_le one ((div_le_iff₀ (RayDipoleFee.pos legal)).mpr le))) _
  intro i u hu
  by_contra! le
  obtain ⟨j,hj⟩ := RayLengths.layout (legal.1.1 i) hu.least
  rw [unique hu hj] at le
  exact bad (((RayDipoleFee.lower legal hj one (RayDipoleFee.compare.mp le)).trans
    (RayDipoleFee.at_le p q i j x)).trans (le_max_right ..))

end
end Max.Hypotheses.PolyMax.Scratch.Diagonal.RayFoldHard

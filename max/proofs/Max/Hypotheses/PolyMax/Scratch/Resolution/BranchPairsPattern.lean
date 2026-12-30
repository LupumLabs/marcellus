import Max.Hypotheses.PolyMax.Scratch.Resolution.BranchPairsLattice
import Max.Hypotheses.PolyMax.Scratch.Resolution.BranchPairsScale

/-! # Disjoint sign changes at a free collision scale

One neighborhood works for all positive t,h in it. The location
of each sampled zero is specified to any prescribed positive fraction
of h, and the normalized product tends to a strictly negative number.
-/

namespace Max.Hypotheses.PolyMax.Scratch.Resolution.BranchPairsPattern

open BranchPairsLattice BranchPairsScale Filter Topology

set_option autoImplicit false
noncomputable section

variable {m : ℕ} {ε h : ℝ}

def Signs (m : ℕ) (h ε : ℝ) (f : ℝ → ℝ) :=
  ∀ i : Spot m, f (h*(site i-ε)) * f (h*(site i+ε)) < 0

def Near (i : Spot m) (h ε z : ℝ) := |z - h*site i| < h*ε

theorem uniform (m : ℕ) (pos : 0 < ε) (small : ε < 1) :
    ∀ᶠ w : ℝ × ℝ in 𝓝 0, 0 < w.1 → 0 < w.2 → Signs m w.2 ε (axial m w.1 w.2) := by
  have one (i : Spot m) : ∀ᶠ w : ℝ × ℝ in 𝓝 0, 0 < w.1 → 0 < w.2 →
      axial m w.1 w.2 (w.2*(site i-ε)) * axial m w.1 w.2 (w.2*(site i+ε)) < 0 := by
    obtain ⟨R,cr,er,lr⟩ := scaled m (site i-ε)
    obtain ⟨S,cs,es,ls⟩ := scaled m (site i+ε)
    have neg : R 0 * S 0 < 0 := by rw [er,es]; exact cross i pos small
    have lt := (cr.continuousAt.mul cs.continuousAt).eventually (gt_mem_nhds neg)
    filter_upwards [lt,lr,ls] with w hw rs ss tp hp
    rw [rs,ss,mul_mul_mul_comm]
    exact mul_neg_of_pos_of_neg (by unfold size; positivity) hw
  filter_upwards [eventually_all.mpr one] with w hw tp hp i
  exact hw i tp hp

theorem room (hp : 0 < h) (small : ε < 1) {i : Spot m} {z : ℝ}
    (hz : Near i h ε z) : |z| < h*(2*(m:ℝ)+1) := by
  have lt : |z - h*site i| < h := lt_trans hz (by simpa using mul_lt_mul_of_pos_left small hp)
  have le := abs_sub_abs_le_abs_sub z (h*site i)
  rw [abs_mul,abs_of_pos hp] at le
  linarith only [lt,le,mul_le_mul_of_nonneg_left (bound i) hp.le]

theorem sparse (hp : 0 < h) {i j : Spot m} {z w : ℝ}
    (hi : Near i h ε z) (hj : Near j h ε w) (ne : i ≠ j) :
    (2-2*ε)*h < |z-w| := by
  have a := abs_sub_le (h*site i) z (h*site j)
  have b := abs_sub_le z w (h*site j)
  rw [← mul_sub,abs_mul,abs_of_pos hp,abs_sub_comm (h*site i)] at a
  unfold Near at hi hj
  linarith only [a,b,hi,hj,mul_le_mul_of_nonneg_left (gap ne) hp.le]

end
end Max.Hypotheses.PolyMax.Scratch.Resolution.BranchPairsPattern

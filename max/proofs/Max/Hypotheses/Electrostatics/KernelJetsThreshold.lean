import Max.Hypotheses.Electrostatics.KernelJetsContact
import Max.Hypotheses.Electrostatics.KernelJetsSymmetry
import Max.Hypotheses.Electrostatics.KernelJetsMeridian

/-! # Sharp quartic plus sextic separation on a strip and two meridians

The meridians together with the critical latitudes obstruct strict outer positivity.
Below it one pair works simultaneously for all longitudes, all extra
multiplicities and every positive inner radius at most one.
-/

namespace Max.Hypotheses.Electrostatics.SpherePolynomial.RepresentedKernel.Meridian

set_option autoImplicit false
noncomputable section

open JetControl Cubic
open scoped RealInnerProductSpace

open Critical

variable {s : ℝ}

/-- In addition to a uniform outer margin, keep the leading sign on all
potential singular zeros. Layer indices follow `Band.Layer`. -/
def StripPair (i j : ℕ) (s : ℝ) : Prop :=
  ∃ (g h : Ambient → ℝ) (b : ℝ), Band.Layer i g ∧ Band.Layer j h ∧ 0 < b ∧
    (∀ u : UnitNode Ambient, xy u.val = 0 ∨ u.val 2 ^ 2 ≤ s → b ≤ g u.val + h u.val) ∧
    (∀ u : UnitNode Ambient, u.val 2 ^ 2 = 1 ∨ u.val 2 ^ 2 ≤ s → 0 ≤ g u.val)

theorem symFour_layer (a b : ℝ) :
    Band.Layer 3 (fun u : Ambient => symFour a b (u 2 ^ 2) (R u)) := by
  have eq : (fun u : Ambient => symFour a b (u 2 ^ 2) (R u)) =
      ((a - 3*b)/19) • leading + b • H₄ := by
    funext u
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, leading, H₄, P₄, symFour]
    ring
  rw [eq]
  exact (leading_layer.smul _).add (H₄_layer.smul _)

theorem symSix_layer (c d : ℝ) :
    Band.Layer 5 (fun u : Ambient => symSix c d (u 2 ^ 2) (R u)) := by
  have eq : (fun u : Ambient => symSix c d (u 2 ^ 2) (R u)) =
      ((c+d)/7) • trailing + (-c/2) • H₆ := by
    funext u
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, trailing, H₆, P₆, symSix]
    ring
  rw [eq]
  exact (trailing_layer.smul _).add (H₆_layer.smul _)

theorem horizontal_bounds (u : UnitNode Ambient) :
    -((1-u.val 2 ^ 2)^2) ≤ R u.val ∧ R u.val ≤ (1-u.val 2 ^ 2)^2 := by
  rw [R_apply, show 1 - u.val 2 ^ 2 = u.val 0 ^ 2 + u.val 1 ^ 2 by linarith [sphere_eq u]]
  exact ⟨by nlinarith only [sq_nonneg (u.val 0 ^ 2 - u.val 1 ^ 2)],
    sub_le_self _ (by positivity)⟩

private theorem endpoints {a b c d t r ε : ℝ} (lo : -((1-t)^2) ≤ r)
    (hi : r ≤ (1-t)^2) (pos : ε ≤ axis a b c d t) (neg : ε ≤ diagonal a b c d t) :
    ε ≤ symFour a b t r + symSix c d t r := by
  unfold axis symFour symSix at pos
  unfold diagonal symFour symSix at neg
  unfold symFour symSix
  rcases le_total (b + d*(11*t-1)) 0 with h | h
  · linarith only [pos, mul_le_mul_of_nonpos_left hi h]
  · linarith only [neg, mul_le_mul_of_nonneg_left lo h]

theorem below_threshold (hs : 0 ≤ s) (below : s < threshold) : StripPair 3 5 s := by
  let ε := (threshold-s)/128
  let a := A contact ε
  let b := B contact ε
  let c := C contact ε
  let d := D contact ε
  have pos : 0 < ε := by unfold ε; linarith
  have small : ε ≤ 0.001 := by unfold ε; linarith [threshold_bounds.2]
  refine ⟨_, _, ε, symFour_layer a b, symSix_layer c d, pos, ?_, ?_⟩
  · intro u site
    have hm : ε ≤ axis a b c d (u.val 2 ^ 2) := by
      unfold a b c d
      rw [axis_value]
      exact le_add_of_nonneg_left (by positivity)
    rcases site with hz | ht
    · have eq : R u.val = (1-u.val 2^2)^2 := by
        change u.val 0 * u.val 1 = 0 at hz
        rcases mul_eq_zero.mp hz with h | h <;> simp [R, h]
      rw [eq]
      exact hm
    · exact endpoints (horizontal_bounds u).1 (horizontal_bounds u).2 hm
        (diagonal_bound (sq_nonneg _) ht below rfl)
  · rintro u (pole | ht)
    · have eq : R u.val = 0 := by
        have bounds := horizontal_bounds u
        rw [pole] at bounds
        linarith [bounds.1, bounds.2]
      simp only [symFour, pole, eq, mul_zero, add_zero]
      norm_num
      unfold a A
      obtain ⟨l,h⟩ := contact_bounds
      nlinarith [pow_le_pow_left₀ (by norm_num) l 2]
    · exact leading_bound (ht.trans below.le) (horizontal_bounds u).2 pos.le small

/-- Every single quartic in this closed interval obstructs strict
outer separation, even for tests without any assumed symmetry. -/
theorem latitude_obstruction (lo : threshold ≤ s) (hi : s ≤ 1/9)
    {g h : Ambient → ℝ} (hg : Band.Layer 3 g) (hh : Band.Layer 5 h) :
    ∃ u : UnitNode Ambient, xy u.val * (u.val 2 ^ 2 - s) = 0 ∧
      g u.val + h u.val ≤ 0 := by
  by_contra! pos
  obtain ⟨a,b,c,d,mer,diag⟩ := symmetry_signs hg hh
    (show 0 ≤ s by linarith [threshold_bounds.1]) (by linarith)
    (fun u site => pos u (mul_eq_zero.mpr (site.imp_right sub_eq_zero.mpr)))
  exact incompatible lo hi mer diag

theorem sharp_threshold (hs : 0 ≤ s) : StripPair 3 5 s ↔ s < threshold := by
  refine ⟨?_, below_threshold hs⟩
  rintro ⟨g,h,b,hg,hh,hb,sum,_⟩
  by_contra! high
  obtain ⟨u,zero,bad⟩ := latitude_obstruction (le_refl threshold)
    (by linarith [threshold_bounds.2]) hg hh
  exact bad.not_gt (hb.trans_le (sum u ((mul_eq_zero.mp zero).imp_right
    (fun he => (sub_eq_zero.mp he).le.trans high))))

/-- Exact rational decision test on the bracket, with equality excluded. -/
theorem strip_iff_transition (hs : 0 ≤ s) (hi : s ≤ 1/9) :
    StripPair 3 5 s ↔ 0 < transition s := by
  rw [sharp_threshold hs, ← threshold_root]
  exact (transition_decreasing.lt_iff_gt
    ⟨by linarith [threshold_bounds.1], by linarith [threshold_bounds.2]⟩ ⟨hs,hi⟩).symm

theorem StripPair.detect {i j : ℕ} (pair : StripPair i j s)
    {ι κ : Type*} [Fintype ι] [Fintype κ] {x : κ → UnitNode Ambient} {y : ι → UnitNode Ambient}
    {w : κ → ℝ} {v : ι → ℝ} {r : ℝ} {N n : ℕ} {F : Ambient → ℝ}
    (mom : TwoRadius x y w v r N) (order : i ≤ j) (budget : j < N)
    (hF : F ∈ space Ambient n) (strip : ∀ u : UnitNode Ambient, F u.val = 0 → u.val 2 ^ 2 ≤ s)
    (outer : ∀ i, 0 < w i → (xy * F) (x i).val = 0) :
    ∃ i, 0 < v i ∧ firstJet y (2+n) (restrict (mul_mem xy_mem hF)) i ≠ 0 := by
  obtain ⟨g,h,b,hg,hh,hb,sum,lead⟩ := pair
  exact detect_pair mom hg hh order budget hb hF
    (fun u site => sum u (site.imp_right (strip u)))
    (fun u site => lead u (site.imp_right (strip u))) outer

end
end Max.Hypotheses.Electrostatics.SpherePolynomial.RepresentedKernel.Meridian

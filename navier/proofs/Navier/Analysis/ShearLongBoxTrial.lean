import Navier.Analysis.ShearLongBoxGrowth

/-!
#. Sharpness and failure of cube growth estimates

A real field supported on six modes approaches the sharp uniform
constant at quadratic cost in the streamwise spacing h = 1/L. Its
transverse constant modes are indispensable. These are instantaneous
energy comparisons, with no implication for terminal optimality.
-/

namespace Navier.Shear.LongBox

set_option autoImplicit false
noncomputable section

def packet : Finset Wave :=
  {(1,0,0), (1,0,1), (1,0,-1), (-1,0,0), (-1,0,1), (-1,0,-1)}

def trial (h : ℝ) (k : Wave) : Mode :=
  if k ∈ packet then
    if k.2.2 = 0 then ⟨0,0,sharp + 1⟩ else ⟨-3,0,3 * h * k.1 * k.2.2⟩
  else ⟨0,0,0⟩

theorem trial_real (h : ℝ) (k : Wave) : trial h (-k) = trial h k := by
  have flip : ∀ j ∈ packet, -j ∈ packet := by decide
  have hk : -k ∈ packet ↔ k ∈ packet :=
    ⟨fun e => by simpa using flip _ e, flip _⟩
  simp [trial, hk]

theorem trial_domain (h : ℝ) : FormDomain h (trial h) where
  finite := by
    apply summable_of_ne_finset_zero (s := packet)
    intro k hk
    simp [cost, trial, hk, Mode.mass]
  solenoidal := by
    intro k
    by_cases hk : k ∈ packet
    · simp only [packet, Finset.mem_insert, Finset.mem_singleton] at hk
      rcases hk with rfl | rfl | rfl | rfl | rfl | rfl <;>
        norm_num [divergence, trial, packet] <;> ring
    simp [divergence, trial, hk]
  mean := by norm_num [trial, packet]

private theorem packet_sum (g : Wave → ℝ) (hg : ∀ k ∉ packet, g k = 0) :
    (∑' k, g k) = g (1,0,0) + (g (1,0,1) + (g (1,0,-1) +
      (g (-1,0,0) + (g (-1,0,1) + g (-1,0,-1))))) := by
  rw [tsum_eq_sum hg]
  unfold packet
  iterate 5 rw [Finset.sum_insert (by decide)]
  rw [Finset.sum_singleton]

theorem trial_mass (h : ℝ) :
    (∑' k, (trial h k).mass) = 2 * (sharp + 37 + 18 * h^2) := by
  rw [packet_sum _ (fun k hk => by simp [trial, hk, Mode.mass])]
  norm_num [trial, packet, Mode.mass]
  linarith only [sharp_eq]

private theorem trial_rate (h : ℝ) (k : Wave) :
    rate h (trial h) k = -waveSq h k * (trial h k).mass -
      Hill.pair (trial h k) (forcing h (trial h) k) := by
  have hd := (trial_domain h).solenoidal k
  unfold rate Hill.pair project
  unfold divergence at hd
  linear_combination (divergence h k (forcing h (trial h) k) / waveSq h k) * hd

private theorem force_eq (h : ℝ) (a b n : ℤ) :
    forcing h (trial h) (a,b,n) =
      let l := trial h (a,b,n-1)
      let r := trial h (a,b,n+1)
      ⟨6 * (h * a) * (l.u - r.u) + 6 * (l.w + r.w),
        6 * (h * a) * (l.v - r.v), 6 * (h * a) * (l.w - r.w)⟩ := rfl

theorem trial_deficit (h : ℝ) :
    sharp * (∑' k, (trial h k).mass) - (∑' k, rate h (trial h) k) =
      2 * h^2 * (19 * sharp + 55 + 18 * h^2) := by
  rw [trial_mass, packet_sum _ (fun k hk => by simp [rate, Hill.pair, trial, hk, Mode.mass])]
  simp only [trial_rate, force_eq, Hill.pair, waveSq, Mode.mass]
  norm_num [trial, packet]
  linear_combination (2 + 2 * h^2) * sharp_eq

theorem trial_lower (h : ℝ) :
    (sharp - 25 / 8 * h^2) * (∑' k, (trial h k).mass) ≤ ∑' k, rate h (trial h) k := by
  have hd := trial_deficit h
  have hs : sharp ≤ 19/5 := by nlinarith [sharp_lower, sharp_eq]
  rw [trial_mass] at hd ⊢
  linarith only [hd, mul_le_mul_of_nonneg_right hs (sq_nonneg h), sq_nonneg h, sq_nonneg (h^2)]

/-- The cube estimate 10/3 fails for every L ≥ 3, even on even real
coefficients with no imaginary part. -/
theorem cube_fails {h : ℝ} (hh : 0 < h) (hL : h ≤ 1/3) :
    10/3 * (∑' k, (trial h k).mass) < ∑' k, rate h (trial h) k := by
  apply lt_of_lt_of_le _ (trial_lower h)
  apply mul_lt_mul_of_pos_right
  · nlinarith [sharp_lower]
  rw [trial_mass]
  nlinarith [sharp_lower]

/-- Every proposed smaller uniform rate fails at arbitrarily small
positive physical spacing, on the same six labels. -/
theorem sharpness {c δ : ℝ} (hc : c < sharp) (hδ : 0 < δ) :
    ∃ h : ℝ, 0 < h ∧ h < δ ∧ h ≤ 1 ∧ FormDomain h (trial h) ∧
      (∀ k, trial h (-k) = trial h k) ∧
      c * (∑' k, (trial h k).mass) < ∑' k, rate h (trial h) k := by
  let h := min (δ / 2) (min 1 ((sharp - c) / 4))
  have hp : 0 < h := by unfold h; have := sub_pos.mpr hc; positivity
  obtain ⟨hu,hc'⟩ := le_min_iff.mp (show h ≤ min 1 ((sharp - c) / 4) from min_le_right _ _)
  refine ⟨h, hp, (min_le_left _ _).trans_lt (by linarith), hu,
    trial_domain h, trial_real h, lt_of_lt_of_le ?_ (trial_lower h)⟩
  apply mul_lt_mul_of_pos_right
  · nlinarith only [hc', hp, mul_le_mul_of_nonneg_right hu hp.le]
  rw [trial_mass]
  nlinarith [sharp_lower]

end
end Navier.Shear.LongBox

/-- info: 'Navier.Shear.LongBox.trial_deficit' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Shear.LongBox.trial_deficit

/-- info: 'Navier.Shear.LongBox.cube_fails' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Shear.LongBox.cube_fails

/-- info: 'Navier.Shear.LongBox.sharpness' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Shear.LongBox.sharpness

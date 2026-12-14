import Navier.Analysis.ShearHill
import Navier.Analysis.ShearUnitSectors

/-!
# A real mean-zero trial on the full lattice

Reflection reverses both the horizontal and the vertical index. The
projected equation pairs equally on the two copies of the trial.
-/

namespace Navier.Shear.Hill

set_option autoImplicit false
noncomputable section

def growthTrial : Wave → Mode
  | (a,b,n) => if a = 0 ∧ b^2 = 1 then unitTrial (b * n) else ⟨0,0,0⟩

theorem growth_trial_even (k : Wave) : growthTrial (-k) = growthTrial k := by
  obtain ⟨a,b,n⟩ := k
  simp [growthTrial]

theorem growth_trial_mean : growthTrial (0,0,0) = ⟨0,0,0⟩ := by simp [growthTrial]

private def row (n : ℤ) : Wave := (0,1,n)

private def rows : Finset Wave :=
  let s := Finset.Icc (-3 : ℤ) 3
  s.image row ∪ s.image fun n => -row n

private theorem unit_sign {b : ℤ} (h : b^2 = 1) : b = 1 ∨ b = -1 := by
  have : -1 ≤ b ∧ b ≤ 1 := by constructor <;> nlinarith
  have : b ≠ 0 := by rintro rfl; norm_num at h
  omega

private theorem off_rows (k : Wave) (hk : k ∉ rows) : growthTrial k = ⟨0,0,0⟩ := by
  obtain ⟨a,b,n⟩ := k
  rw [growthTrial]
  split_ifs with h
  · apply unit_trial_zero
    by_contra! inside
    apply hk
    obtain ⟨rfl,hb⟩ := h
    rcases unit_sign hb with rfl | rfl
    · exact Finset.mem_union_left _ (Finset.mem_image.mpr ⟨n, Finset.mem_Icc.mpr
        (by simpa using inside), rfl⟩)
    · exact Finset.mem_union_right _ (Finset.mem_image.mpr ⟨-n, Finset.mem_Icc.mpr
        (by simpa using inside), by simp [row]⟩)
  · rfl

theorem growth_trial_domain : FormDomain growthTrial := by
  constructor
  · apply summable_of_ne_finset_zero (s := rows)
    intro k hk
    simp [cost, off_rows k hk, Mode.mass]
  · rintro ⟨a,b,n⟩
    rw [growthTrial]
    split_ifs with h
    · obtain ⟨rfl,hb⟩ := h
      rcases unit_sign hb with rfl | rfl
      · simpa using unit_trial_div n
      · have div := unit_trial_div (-n)
        simp [Mode.dot] at div ⊢
        linarith only [div]
    · simp [Mode.dot]
  · rw [growth_trial_mean]

private theorem trial_sum (f : Wave → ℝ) (g : ℤ → ℝ)
    (zero : ∀ k, growthTrial k = ⟨0,0,0⟩ → f k = 0)
    (pos : ∀ n, f (row n) = g n) (neg : ∀ n, f (-row n) = g n) :
    (∑' k, f k) = 2 * ∑ n ∈ Finset.Icc (-3 : ℤ) 3, g n := by
  let s := Finset.Icc (-3 : ℤ) 3
  have disj : Disjoint (s.image row) (s.image fun n => -row n) := by
    rw [Finset.disjoint_left]
    intro k h₁ h₂
    obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp h₁
    obtain ⟨j,_,eq⟩ := Finset.mem_image.mp h₂
    norm_num [row] at eq
  have inj : Function.Injective row := fun _ _ eq => congrArg (fun k : Wave => k.2.2) eq
  have neg_inj : Function.Injective (fun n => -row n) := fun _ _ eq => inj (neg_injective eq)
  rw [tsum_eq_sum (s := rows) (fun k hk => zero k (off_rows k hk)), rows]
  rw [Finset.sum_union disj, Finset.sum_image inj.injOn, Finset.sum_image neg_inj.injOn]
  simp only [pos, neg, two_mul, s]

/-- The projection leaves the streamwise forcing unchanged when a = 0. -/
private theorem stream_rate (f : Wave → Mode) (b n : ℤ) :
    rate f (0,b,n) = -weight (0,b,n) * (f (0,b,n)).mass -
      6 * (f (0,b,n)).u * ((f (0,b,n-1)).w + (f (0,b,n+1)).w) := by
  simp [rate, pair, rhs, project, Mode.dot, Mode.mass]
  ring

theorem growth_trial_rate :
    (2876/1000 : ℝ) * (∑' k, (growthTrial k).mass) < ∑' k, rate growthTrial k := by
  have mass := trial_sum (fun k => (growthTrial k).mass) (fun n => (unitTrial n).mass)
    (by intro k hk; simp [hk, Mode.mass]) (by intro n; simp [row, growthTrial])
    (by intro n; simp [row, growthTrial])
  have prod := trial_sum (rate growthTrial) (fun n =>
      -weight (0,1,n) * (unitTrial n).mass -
        6 * (unitTrial n).u * ((unitTrial (n-1)).w + (unitTrial (n+1)).w))
    (by intro k hk; simp [rate, pair, hk]) (by intro n; simp [row, stream_rate, growthTrial])
    (by
      intro n
      simp [row, stream_rate, growthTrial, weight, show -(-n + 1) = n - 1 by omega, add_comm])
  rw [mass, prod]
  linarith only [unit_trial_rate]

/-- The uniform bound 2.876 fails already on real mean-zero data. -/
theorem growth_obstruction :
    ∃ f : Wave → Mode, FormDomain f ∧ (∀ k, f (-k) = f k) ∧ f (0,0,0) = ⟨0,0,0⟩ ∧
      (2876/1000 : ℝ) * (∑' k, (f k).mass) < ∑' k, rate f k :=
  ⟨growthTrial, growth_trial_domain, growth_trial_even, growth_trial_mean, growth_trial_rate⟩

end
end Navier.Shear.Hill

/-- info: 'Navier.Shear.Hill.growth_trial_even' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Shear.Hill.growth_trial_even

/-- info: 'Navier.Shear.Hill.growth_trial_mean' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Shear.Hill.growth_trial_mean

/-- info: 'Navier.Shear.Hill.growth_trial_domain' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Shear.Hill.growth_trial_domain

/-- info: 'Navier.Shear.Hill.growth_trial_rate' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Shear.Hill.growth_trial_rate

/-- info: 'Navier.Shear.Hill.growth_obstruction' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Shear.Hill.growth_obstruction

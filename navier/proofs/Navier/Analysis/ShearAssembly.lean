import Navier.Analysis.ShearAssemblyMatrix

/-!
# Signed finite matrices give a full-lattice Fourier certificate

The box contains the complete mean, whose coefficient is zero. Thus
neither endpoint of a step to the mean pays a crossing charge. Every
positive shift preserves the streamwise sector, so the five sector
estimates account for all interior edges. Only the exterior uses the
scalar diffusion floor.
-/

namespace Navier.Shear.Joint.Assembly

set_option autoImplicit false
noncomputable section

private theorem zero_mem : (0 : Wave) ∈ core := by decide

private theorem in_core {a : ℤ} (ha : a ∈ sectors) {k : Wave} (hk : k ∈ waves a) :
    k ∈ core := by
  obtain ⟨_, h, ht⟩ := (show k ≠ 0 ∧ k.1 = a ∧ k.2 ∈ transverse by
    simpa only [waves, Finset.mem_erase, Finset.mem_product, Finset.mem_singleton] using hk)
  exact Finset.mem_product.mpr ⟨h.symm ▸ ha, ht⟩

private theorem shift_inside {a : ℤ} (ha : a ∈ sectors) {k d : Wave} (hk : k ∈ waves a)
    (hd : d ∈ shifts) : k+d ∈ waves a ↔ k+d ≠ 0 ∧ k+d ∈ core := by
  have h : k.1 = a := Finset.mem_singleton.mp
    (Finset.mem_product.mp (Finset.mem_erase.mp hk).2).1
  have z : d.1 = 0 := by
    simp only [shifts, Finset.mem_insert, Finset.mem_singleton] at hd
    rcases hd with rfl | rfl | rfl | rfl <;> rfl
  simp only [waves, core, Finset.mem_erase, Finset.mem_product, Finset.mem_singleton,
    Prod.fst_add, z, add_zero, h, ha, true_and]

private def interior (D : Data) (a : ℤ) (q : Wave → Mode) (k d : Wave) :=
  if k+d ∈ waves a then (coeff D d : ℝ) * numerator d (q k) (q (k+d)) else 0

private theorem outgoing (D : Data) (f : Wave → Coeff)
    (h₀ : f 0 = (⟨0,0,0⟩, ⟨0,0,0⟩)) {a : ℤ} (ha : a ∈ sectors) {k d : Wave}
    (hk : k ∈ waves a) (hd : d ∈ shifts) :
    (scale:ℝ) * (if k+d ∈ core then joint (field D) shear (price D) d (f k) (f (k+d))
      else fee D d * mass (f k)) =
    interior D a (copy 0 f) k d + interior D a (copy 1 f) k d +
      (if k+d ∈ core then 0 else (charge D d : ℝ)) * mass (f k) := by
  simp only [interior, shift_inside ha hk hd]
  by_cases h : k+d ∈ core
  · simp only [h, if_true, and_true, zero_mul, add_zero]
    by_cases hz : k+d = 0
    · simp [hz, h₀, joint, edge, sym, Hill.pair, Mode.dot]
    · rw [if_pos hz, if_pos hz, gauge D f k d hd, mul_add]
  · simp only [h, and_false, if_false, zero_add, fee]
    have hs := scale_pos
    field_simp

private theorem row_eq (D : Data) (f : Wave → Coeff)
    (h₀ : f 0 = (⟨0,0,0⟩, ⟨0,0,0⟩)) {a : ℤ} (ha : a ∈ sectors) {k : Wave}
    (hk : k ∈ waves a) :
    (scale:ℝ) * row shifts core (field D) shear (price D) (fee D) f k =
      (∑ d ∈ shifts, interior D a (copy 0 f) k d) +
      (∑ d ∈ shifts, interior D a (copy 1 f) k d) +
      (∑ d ∈ shifts, (crossing D k d : ℝ)) * mass (f k) := by
  rw [row, Finset.mul_sum, Finset.sum_mul, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro d hd
  rw [mul_add, outgoing D f h₀ ha hk hd]
  simp only [crossing, Int.cast_add, Int.cast_ite, Int.cast_zero, add_mul, ← add_assoc]
  by_cases h : k-d ∈ core
  · simp [h]
  · simp only [if_neg h, fee]
    have hs := scale_pos
    field_simp

private def budget (D : Data) (k : Wave) :=
  2 * price D * weight k - (-(D.slope / (scale:ℝ)))

private theorem diagonal_eq (D : Data) (k : Wave) :
    (diagonal D k : ℝ) = (scale:ℝ) * budget D k - ∑ d ∈ shifts, (crossing D k d : ℝ) := by
  simp only [diagonal, Int.cast_sub, Int.cast_add, Int.cast_mul, Int.cast_sum, Int.cast_ofNat]
  congr 1
  have hs := scale_pos
  unfold budget price weight dot
  push_cast
  field_simp
  ring

private def surplus (D : Data) (f : Wave → Coeff) (k : Wave) :=
  budget D k * mass (f k) - row shifts core (field D) shear (price D) (fee D) f k

private theorem sector_bound (D : Data) (hc : Scalar D) (f : Wave → Coeff)
    (hf : ∀ k ∈ core, Admissible k (f k)) {a : ℤ} (ha : a ∈ sectors) (hp : PSD D a) :
    0 ≤ ∑ k ∈ waves a, surplus D f k := by
  have h₀ := (hf 0 zero_mem).2.2 rfl
  have p (s : ℤ) := sector D a hc hp (copy s f) (fun k hk =>
    copy_dot s f k (hf k (in_core ha hk)))
  have both := add_nonneg (p 0) (p 1)
  rw [← Finset.sum_add_distrib] at both
  apply nonneg_of_mul_nonneg_right _ scale_pos
  rw [Finset.mul_sum]
  refine both.trans_eq (Finset.sum_congr rfl fun k hk => ?_)
  rw [surplus, mul_sub, row_eq D f h₀ ha hk, diagonal_eq, ← copy_mass f k]
  unfold interior
  ring

private theorem matrix (D : Data) (hc : Scalar D) (hp : ∀ a ∈ sectors, PSD D a)
    (f : Wave → Coeff) (hf : ∀ k ∈ core, Admissible k (f k)) :
    ∑ k ∈ core, row shifts core (field D) shear (price D) (fee D) f k ≤
      ∑ k ∈ core, budget D k * mass (f k) := by
  have h₀ := (hf 0 zero_mem).2.2 rfl
  have hz : surplus D f 0 = 0 := by
    have zero (d : Wave) : joint (field D) shear (price D) d (f 0) (f (0+d)) = 0 := by
      simp [joint, edge, sym, h₀, Hill.pair, Mode.dot]
    simp only [surplus, row, zero]
    simp [h₀, mass, Mode.mass]
  rw [← sub_nonneg, ← Finset.sum_sub_distrib]
  change 0 ≤ ∑ k ∈ core, surplus D f k
  rw [core, Finset.sum_product]
  apply Finset.sum_nonneg
  intro a ha
  have h := sector_bound D hc f hf ha (hp a ha)
  rwa [waves, Finset.sum_erase _ hz, Finset.sum_product, Finset.sum_singleton] at h

theorem exterior_weight (k : Wave) (hk : k ∉ core) : 9 ≤ weight k := by
  obtain ⟨a,m,n⟩ := k
  have outside : a ≤ -3 ∨ 3 ≤ a ∨ m ≤ -4 ∨ 4 ≤ m ∨ n ≤ -4 ∨ 4 ≤ n := by
    simp only [core, sectors, transverse, Finset.mem_product, Finset.mem_insert,
      Finset.mem_singleton] at hk
    omega
  have h : (9 : ℤ) ≤ a^2 + m^2 + n^2 := by
    rcases outside with h | h | h | h | h | h <;> nlinarith
  unfold weight
  exact_mod_cast h

private theorem tail (D : Data) (hn : 0 ≤ D.w)
    (ht : 2 * (∑ d ∈ shifts, charge D d) ≤ D.slope + 18 * D.w)
    (k : Wave) (hk : k ∉ core) : 2 * (∑ d ∈ shifts, fee D d) ≤ budget D k := by
  have h : 2 * (∑ d ∈ shifts, (charge D d : ℝ)) ≤ (D.slope:ℝ) + 18 * D.w := by
    exact_mod_cast ht
  have hs := scale_pos
  have hw : 0 ≤ (D.w:ℝ) := by exact_mod_cast hn
  unfold fee budget price
  simp only [div_eq_mul_inv, ← Finset.sum_mul]
  field_simp
  linarith only [h, mul_le_mul_of_nonneg_left (exterior_weight k hk) hw]

/-- Four positive shifts with doubled coefficients represent both
orientations. The same charge is used at either endpoint of a crossing. -/
theorem certificate (D : Data) (hn : 0 ≤ D.w) (hc : Scalar D)
    (ht : 2 * (∑ d ∈ shifts, charge D d) ≤ D.slope + 18 * D.w)
    (hp : ∀ a ∈ sectors, PSD D a) :
    Certificate shifts core (field D) shear (price D) (-(D.slope / (scale:ℝ))) :=
  certificate_of_polarized (charges D hc) (tail D hn ht) (matrix D hc hp)

end
end Navier.Shear.Joint.Assembly

/-- info: 'Navier.Shear.Joint.Assembly.certificate' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Shear.Joint.Assembly.certificate

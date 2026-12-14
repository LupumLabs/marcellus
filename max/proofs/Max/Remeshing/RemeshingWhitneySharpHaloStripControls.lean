import Max.Remeshing.RemeshingWhitneySharpHaloStripSmooth

/-! # Sharp native controls at the split cap and far seam -/

namespace Max.RemeshingWhitneyWriteHaloStrip

open LinearMap (BilinForm)

noncomputable section
set_option autoImplicit false
variable {n : ℕ}

private theorem first_seam (n : ℕ) (top : Bool) : ∃ (o : Ordinary n) (j : Fin 3),
    (coarseIncidence (some o) j).1 = .inl (.vertical 0 top) ∧ 1 < level (some o) := by
  cases n with
  | zero =>
    cases top
    · exact ⟨.right false, 0, rfl, by decide⟩
    · exact ⟨.right true, 2, rfl, by decide⟩
  | succ n =>
    cases top
    · exact ⟨.column 0 false false, 2, rfl, by simp [level]⟩
    · exact ⟨.column 0 true false, 2, rfl, by simp [level]⟩

private theorem first_seam_values {r : ℕ} (small : r ≤ 1) {h : Coarse n} (lift : LiftsExterior r h) :
    h (.inl (.vertical 0 false)) = -(1/4) ∧ h (.inl (.vertical 0 true)) = 1/4 := by
  have copy (t : Bool) : h (.inl (.vertical 0 t)) = -p n (.inl (.vertical 0 t)) := by
    obtain ⟨o,j,eq,out⟩ := first_seam n t
    exact lift.2 _ _ _ eq (lt_of_le_of_lt small out)
  rw [copy, copy]
  norm_num [p, gradient, coarseEnds, commonEnds, potential, Fin.ext_iff]

/-- The two unconstrained left spoke values split into their mean and half-difference. -/
private theorem left_energy_closed (h : Coarse n) (closed : ∀ c, curl h c = 0) (w : ℝ)
    (bottom : h (.inl (.vertical 0 false)) = -w) (top : h (.inl (.vertical 0 true)) = w) :
    let u := h (.inl (.leftSpoke true))
    let v := h (.inl (.leftSpoke false))
    let m := (u+v)/2
    let d := (u-v)/2
    leftEnergy h = (91*m^2+132*m*w+74*w^2)/29 + (178/29)*d^2 := by
  have src := closed none
  have up := closed (some (.left true))
  have down := closed (some (.left false))
  norm_num [curl, Fin.sum_univ_three, coarseLocal, signed, coarseIncidence, ordinaryIncidence,
    Matrix.cons_val_two, bottom, top] at src up down
  have base : h (.inr ()) = h (.inl (.leftSpoke true)) - h (.inl (.leftSpoke false)) := by linarith
  have side (t : Bool) : h (.inl (.leftSide t)) = h (.inl (.leftSpoke t))-w := by
    cases t <;> linarith
  dsimp only
  norm_num [leftEnergy, cellEnergy_closed _ _ (closed _), coarseLocal, coarseIncidence, signed,
    ordinaryIncidence, coarseShape, shape, closedGram, Max.RemeshingWhitneyControls.realVec,
    Matrix.cons_val_two, base, side, bottom, top]
  ring

/-- The radius-zero map is physically forced to pay the entire projection energy. -/
theorem sharp_radius_zero (n : ℕ) : sharpExcess n 0 = 13/53 := by
  apply le_antisymm
  · apply (permitsBudget_iff_sharp ..).1
    rw [permitsBudget_iff_lift]
    refine ⟨-p n, (lifts_iff_variation ..).2 ?_, ?_⟩
    · rw [neg_add_cancel]
      exact Submodule.zero_mem _
    · rw [BilinForm.neg_left, BilinForm.neg_right, neg_neg, p_energy]
      norm_num
  · let h := bestLift n 0
    have lift : LiftsExterior 0 h := bestLift_lifts n 0
    have seam := first_seam_values (by decide : 0 ≤ 1) lift
    have left := left_energy_closed h lift.1 (1/4) seam.1 seam.2
    have spoke (t : Bool) : h (.inl (.leftSpoke t)) = -(1/2) := by
      have eq : ∃ j : Fin 3, (coarseIncidence (some (.left t : Ordinary n)) j).1 =
          .inl (.leftSpoke t) := by cases t; exact ⟨0,rfl⟩; exact ⟨2,rfl⟩
      obtain ⟨j,id⟩ := eq
      rw [lift.2 _ _ _ id (by decide : 0 < 1)]
      norm_num [p, gradient, coarseEnds, commonEnds, potential, Fin.ext_iff]
    have total := exterior_suffix_with_left (Nat.zero_le n) (by decide : 0 ≤ 2*0+1) lift
    rw [left, spoke, spoke, amplitude_zero] at total
    change _ ≤ (26/53)*coarseMass n h h
    linarith

/-- Radius one has the same sharp positive budget on every strip, including the length-zero cap. -/
theorem sharp_radius_one (n : ℕ) : sharpExcess n 1 = 33/371 := by
  apply le_antisymm
  · have upper := smooth_upper n 0
    norm_num at upper
    exact upper
  · let h := bestLift n 1
    have lift : LiftsExterior 1 h := bestLift_lifts n 1
    have seam := first_seam_values le_rfl lift
    have left := left_energy_closed h lift.1 (1/4) seam.1 seam.2
    let m := (h (.inl (.leftSpoke true))+h (.inl (.leftSpoke false)))/2
    let d := (h (.inl (.leftSpoke true))-h (.inl (.leftSpoke false)))/2
    change leftEnergy h = (91*m^2+132*m*(1/4)+74*(1/4)^2)/29 + (178/29)*d^2 at left
    have total := exterior_suffix_with_left (Nat.zero_le n) (by decide : 1 ≤ 2*0+1) lift
    rw [left, amplitude_zero] at total
    change _ ≤ (26/53)*coarseMass n h h
    nlinarith only [total, sq_nonneg (91*m+66/4), sq_nonneg d]

theorem radius_one_controls (n : ℕ) :
    ¬ PermitsBudget n 1 (32/371) ∧ PermitsBudget n 1 (33/371) ∧ PermitsBudget n 1 (34/371) := by
  simp only [permitsBudget_iff_sharp, sharp_radius_one]
  norm_num

/-- On the entire coarse curl kernel the squared dual norm of the stored far-edge row
is at most 3/4. One incident original cell supplies this bound uniformly in length. -/
theorem far_row_restricted (u : Coarse n) (closed : ∀ c, curl u c = 0) :
    (u (.inl (far n)))^2 ≤ (3/4)*coarseMass n u u := by
  have localBound : (4/3)*(u (.inl (far n)))^2 ≤ cellEnergy u (some .tip) := by
    rw [cellEnergy_closed _ _ (closed _)]
    norm_num [coarseLocal, coarseShape, shape, signed, coarseIncidence, ordinaryIncidence, far,
      Matrix.cons_val_two, closedGram, Max.RemeshingWhitneyControls.realVec]
    nlinarith only [sq_nonneg (4*u (.inl (.rightSpoke false)) + 3*u (.inl .rightBase))]
  have assembled : cellEnergy u (some .tip) ≤ coarseMass n u u := by
    rw [coarseMass_apply]
    exact Finset.single_le_sum (fun c _ => cellEnergy_nonneg c (closed c)) (Finset.mem_univ _)
  linarith

/-- Single-edge refusal certificate obtained by normalizing the original far dual-Gram gap. -/
theorem far_row_lower (r : ℕ) (below : r < 2*n+3) : 13/(1272*4^n) ≤ sharpExcess n r := by
  let h := bestLift n r
  have lift : LiftsExterior r h := bestLift_lifts n r
  have bound := far_row_restricted h lift.1
  rw [lift.2 (far n) (some .tip) 0 rfl below, neg_sq] at bound
  have row : p n (.inl (far n)) = -(1/2)*amplitude n := sub_zero _
  rw [row, mul_pow, amplitude_square] at bound
  change _ ≤ (26/53)*coarseMass n h h
  have eq : (13:ℝ)/(1272*4^n) = (26/53)*(4/3)*((-(1/2))^2*(1/(16*4^n))) := by ring
  rw [eq]
  linarith

/-- At even radius the two first triangles in the boundary column remain exterior. -/
private theorem first_pair_energy (i : Fin n) :
    cellEnergy (p n) (some (.column i true true)) + cellEnergy (p n) (some (.column i false true)) =
      (amplitude i.val)^2/2 := by
  rw [cellEnergy_closed _ _ (curl_p _), cellEnergy_closed _ _ (curl_p _)]
  norm_num [coarseLocal, coarseIncidence, ordinaryIncidence, signed, p, gradient, coarseEnds,
    commonEnds, potential, coarseShape, shape, closedGram, Max.RemeshingWhitneyControls.realVec,
    Matrix.cons_val_two, Fin.ext_iff, Fin.val_succ, amplitude_succ]
  ring

private theorem tip_energy : cellEnergy (p n) (some .tip) = (amplitude n)^2 := by
  rw [cellEnergy_closed _ _ (curl_p _)]
  norm_num [coarseLocal, coarseIncidence, ordinaryIncidence, signed, p, gradient, coarseEnds,
    commonEnds, potential, coarseShape, shape, closedGram, Max.RemeshingWhitneyControls.realVec,
    Matrix.cons_val_two]
  ring

/-- A fixed-length lower at every even radius before full coverage, including the terminal cap. -/
theorem even_lower (k : ℕ) (hk : k ≤ n) : 13/(424*4^k) ≤ sharpExcess n (2*k+2) := by
  let r := 2*k+2
  let h := bestLift n r
  have lift : LiftsExterior r h := bestLift_lifts n r
  have lower : (amplitude k)^2 ≤ coarseMass n h h := by
    by_cases last : k = n
    · have out : r < level (some (.tip : Ordinary n)) := by change 2*k+2 < 2*n+3; omega
      have copied := exterior_cell_energy lift .tip out
      rw [tip_energy] at copied
      rw [show (amplitude k)^2 = (amplitude n)^2 from congrArg (fun i => (amplitude i)^2) last,
        ← copied, coarseMass_apply]
      exact Finset.single_le_sum (fun c _ => cellEnergy_nonneg c (lift.1 c)) (Finset.mem_univ _)
    · have next : k+1 ≤ n := by omega
      let j : Fin n := ⟨k, by omega⟩
      let f := fun i : Fin n => if k+1 ≤ i.val then columnEnergy (p n) i else 0
      have pointwise (i : Fin n) :
          f i + (if i = j then (amplitude k)^2/2 else 0) ≤ columnEnergy h i := by
        by_cases inside : k+1 ≤ i.val
        · have neq : i ≠ j := by rintro rfl; change k+1 ≤ k at inside; omega
          have copied (t b : Bool) := exterior_cell_energy lift (.column i t b)
            (by cases b <;> simp [level, r] <;> omega)
          simp only [f, if_pos inside, if_neg neq, add_zero, columnEnergy, copied, le_refl]
        · rw [show f i = 0 from if_neg inside, zero_add]
          by_cases eq : i = j
          · subst i
            rw [if_pos rfl]
            have copied (t : Bool) := exterior_cell_energy lift (.column j t true)
              (by change 2*k+2 < 2*k+3; omega)
            have pair := first_pair_energy j
            change _ + _ = (amplitude k)^2/2 at pair
            unfold columnEnergy
            rw [copied, copied, ← pair]
            linarith only [cellEnergy_nonneg _ (lift.1 (some (.column j true false))),
              cellEnergy_nonneg _ (lift.1 (some (.column j false false)))]
          · rw [if_neg eq]
            exact columnEnergy_nonneg lift.1 i
      have sumBound := Finset.sum_le_sum (s := Finset.univ) (fun i _ => pointwise i)
      rw [Finset.sum_add_distrib, Finset.sum_ite_eq', if_pos (Finset.mem_univ j)] at sumBound
      have right : rightEnergy h = rightEnergy (p n) := by
        have cap (t : Bool) := exterior_cell_energy lift (.right t) (by change 2*k+2 < 2*n+2; omega)
        have tip := exterior_cell_energy lift .tip (by change 2*k+2 < 2*n+3; omega)
        simp only [rightEnergy, cap, tip]
      have tail := suffix_energy (k+1) next
      change (∑ i, f i) + rightEnergy (p n) = 2*(amplitude (k+1))^2 at tail
      rw [amplitude_succ] at tail
      rw [energy_partition, right]
      nlinarith only [sumBound, tail, leftEnergy_nonneg lift.1]
  rw [amplitude_square] at lower
  change _ ≤ (26/53)*coarseMass n h h
  calc
    13/(424*4^k) = (26/53)*(1/(16*4^k)) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left lower (by norm_num)

end
end Max.RemeshingWhitneyWriteHaloStrip

/-- info: 'Max.RemeshingWhitneyWriteHaloStrip.sharp_radius_one' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.RemeshingWhitneyWriteHaloStrip.sharp_radius_one

/-- info: 'Max.RemeshingWhitneyWriteHaloStrip.far_row_lower' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.RemeshingWhitneyWriteHaloStrip.far_row_lower

/-- info: 'Max.RemeshingWhitneyWriteHaloStrip.even_lower' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.RemeshingWhitneyWriteHaloStrip.even_lower

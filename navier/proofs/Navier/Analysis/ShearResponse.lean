import Navier.Analysis.ShearDesign
import Navier.Analysis.ShearPeak
import Navier.Analysis.ShearTime
import Navier.Analysis.ShearWitness

/-!
# Sharp physical-time shear response over all admissible Fourier evolutions

No assumption on the existence of an optimal trajectory is required. The
backward row gives its initial data and the finite packet realizes it.
-/

namespace Navier.Shear

open Real Set

set_option autoImplicit false
noncomputable section

variable {A T : ℝ}

theorem Evolves.readout {f : Field} (h : Evolves A f T) (hT : 0 ≤ T) :
    let x := exp (-T)
    (f T (0,1,1)).u = x^2 * (f 0 (0,1,1)).u - A/2 * (x-x^2) * (f 0 (0,1,0)).w -
      A/6 * (x^2-x^5) * (f 0 (0,1,2)).w := by
  let u := fun t => (f t (0,1,1)).u
  let v := fun t => A/12 * (f t (0,1,0)).w
  let w := fun t => A/12 * (f t (0,1,2)).w
  have hu (t) (ht : t ∈ Icc 0 T) : HasDerivAt u (-2 * u t - 6 * (v t + w t)) t := by
    convert! (h.equation t ht (0,1,1)).1 using 1
    norm_num [rhs, weight, project, u, v, w]
    ring
  have hv (t) (ht : t ∈ Icc 0 T) : HasDerivAt v (-v t) t := by
    convert! ((h.equation t ht (0,1,0)).2.2.const_mul (A/12)) using 1
    norm_num [rhs, weight, project, v]
  have hw (t) (ht : t ∈ Icc 0 T) : HasDerivAt w (-5 * w t) t := by
    convert! ((h.equation t ht (0,1,2)).2.2.const_mul (A/12)) using 1
    norm_num [rhs, weight, project, Mode.dot, w]
    ring
  change u T = _
  rw [streak_formula_Icc u v w hT hu hv hw]
  unfold u v w
  ring

private theorem row_bound (a b c u v w : ℝ) :
    (a*u - b*v - c*w)^2 ≤ (a^2 + b^2 + c^2/5) * (u^2 + v^2 + 5*w^2) := by
  linarith only [sq_nonneg (a*v+b*u), sq_nonneg (c*u+5*a*w), sq_nonneg (c*v-5*b*w)]

private theorem channel_bound {f : Field} (h : Evolves A f T) (ht : 0 ≤ T) :
    (f T (0,1,1)).u ^ 2 ≤ Design.gain A (exp (-T)) * seedCost f := by
  rw [h.readout ht]
  unfold Design.gain seedCost
  rw [show exp (-T) ^ 4 = (exp (-T) ^ 2)^2 by ring]
  exact row_bound _ _ _ _ _ _

theorem Admissible.bound {q : Flow} (h : Admissible A q T) :
    observed q T ≤ Design.gain A (exp (-T)) := by
  have pos : 0 ≤ Design.gain A (exp (-T)) := by unfold Design.gain; positivity
  refine (add_le_add (channel_bound h.realPart h.nonneg)
    (channel_bound h.imagPart h.nonneg)).trans ?_
  rw [← mul_add]
  exact mul_le_of_le_one_right pos h.budget

private theorem attain (a b c : ℝ) (ha : 0 < a) :
    ∃ u v w : ℝ, u^2 + v^2 + 5*w^2 ≤ 1 ∧ (a*u - b*v - c*w)^2 = a^2 + b^2 + c^2/5 := by
  let d := √(a^2 + b^2 + c^2/5)
  have hd : 0 < d := by unfold d; positivity
  have hs : d^2 = a^2 + b^2 + c^2/5 := sq_sqrt (by positivity)
  refine ⟨a/d, -b/d, -c/(5*d), le_of_eq ?_, ?_⟩
  · field_simp
    linarith
  · rw [← hs]
    congr 1
    field_simp
    linarith

/-- A maximum over actual evolutions, including all phases and all wave numbers. -/
theorem sharp (A : ℝ) (ht : 0 ≤ T) :
    IsGreatest {y | ∃ q, Admissible A q T ∧ observed q T = y} (Design.gain A (exp (-T))) := by
  let x := exp (-T)
  obtain ⟨u,v,w,cost,eq⟩ := attain (x^2) (A/2*(x-x^2)) (A/6*(x^2-x^5)) (by unfold x; positivity)
  constructor
  · refine ⟨packet A u v w, packet_admissible A u v w ht cost, ?_⟩
    rw [packet_observed, eq]
    unfold Design.gain x
    ring
  · rintro _ ⟨q,h,rfl⟩
    exact h.bound

theorem amplifies (A : ℝ) :
    (∃ t : ℝ, ∃ q, Admissible A q t ∧ 1 < observed q t) ↔ Design.critical < |A| := by
  rw [← Design.amplification_iff]
  constructor
  · rintro ⟨t,q,h,lt⟩
    have gt := lt.trans_le h.bound
    refine ⟨t, h.nonneg.lt_of_ne ?_, gt⟩
    rintro rfl
    norm_num [Design.gain] at gt
  · rintro ⟨t,ht,gt⟩
    obtain ⟨q,h,e⟩ := (sharp A ht.le).1
    exact ⟨t,q,h,by rwa [e]⟩

private theorem at_twelve (x : ℝ) : Design.gain 12 x = gainSq x := by
  unfold Design.gain gainSq
  ring

private theorem time_cell {t : ℝ}
    (h : exp (-t) ∈ Ioo 0.52293663821004 0.52293663821005) :
    t ∈ Ioo 0.64829497290 0.64829497291 := by
  have lo := abs_le.mp (exp_bound (x := -0.64829497290) (n := 15) (by norm_num) (by decide))
  have hi := abs_le.mp (exp_bound (x := -0.64829497291) (n := 15) (by norm_num) (by decide))
  norm_num [Finset.sum_range_succ, Nat.factorial] at lo hi
  constructor
  · apply lt_of_neg_lt_neg
    apply exp_lt_exp.mp
    linarith [h.2]
  · apply lt_of_neg_lt_neg
    apply exp_lt_exp.mp
    linarith [h.1]

/-- Sharp all-time envelope. The quadratic separation forces uniqueness of the
winning time even though phase rotations preserve the readout. -/
theorem benchmark :
    ∃ T : ℝ, T ∈ Ioo 0.64829497290 0.64829497291 ∧ exp (-T) ∈ Ioo 0.52293663821004 0.52293663821005 ∧
    ∃ q, Admissible 12 q T ∧ observed q T ∈ Ioo 2.359260612923 2.359260612924 ∧
      ∀ t f, Admissible 12 f t →
        observed f t + 2 * (exp (-t) - exp (-T))^2 ≤ observed q T := by
  obtain ⟨m,hm,hg,loss⟩ := peak
  have mp : 0 < m := by linarith [hm.1]
  have ht := neg_pos.mpr (log_neg mp (show m < 1 by linarith [hm.2]))
  obtain ⟨q,h,e⟩ := (sharp 12 ht.le).1
  rw [neg_neg, exp_log mp, at_twelve] at e
  have cell : exp (- -log m) ∈ Ioo 0.52293663821004 0.52293663821005 := by
    rwa [neg_neg, exp_log mp]
  refine ⟨-log m, time_cell cell, cell, q,h,by rwa [e], ?_⟩
  intro t f hf
  rw [neg_neg, exp_log mp, e]
  have b := hf.bound
  rw [at_twelve] at b
  exact (add_le_add_left b _).trans
    (loss _ ⟨(exp_pos _).le, exp_le_one_iff.mpr (neg_nonpos.mpr hf.nonneg)⟩)

/-- For supercritical shear all earlier and later admissible observations lose. -/
theorem supercritical_peak (h : Design.critical < |A|) :
    ∃ T : ℝ, -log Design.onset < T ∧ ∃ q, Admissible A q T ∧ 1 < observed q T ∧
      ∀ t f, Admissible A f t → t ≠ T → observed f t < observed q T := by
  obtain ⟨t,ht,amp,win⟩ := Design.winner_time h
  have pos := neg_pos.mpr (log_neg Design.onset_mem.1 Design.onset_mem.2)
  obtain ⟨q,hq,e⟩ := (sharp A (pos.trans ht).le).1
  refine ⟨t,ht,q,hq,by rwa [e], fun s f hf ne => ?_⟩
  rw [e]
  exact hf.bound.trans_lt (win s hf.nonneg ne)

/-- Exactly the two indicated times attain unit output at onset. -/
theorem onset_times (ha : |A| = Design.critical) (t : ℝ) :
    (∃ q, Admissible A q t ∧ 1 ≤ observed q t) ↔ t = 0 ∨ t = -log Design.onset := by
  constructor
  · rintro ⟨q,hq,amp⟩
    rcases hq.nonneg.eq_or_lt with eq | pos
    · exact Or.inl eq.symm
    right
    have lt := exp_lt_one_iff.mpr (neg_lt_zero.mpr pos)
    have eq : exp (-t) = Design.onset := by
      by_contra ne
      exact (Design.critical_strict ha ⟨(exp_pos _).le, lt⟩ ne).not_ge (amp.trans hq.bound)
    rw [← eq, log_exp, neg_neg]
  · intro h
    have ht : 0 ≤ t := by
      rcases h with rfl | rfl
      · exact le_rfl
      exact (neg_pos.mpr (log_neg Design.onset_mem.1 Design.onset_mem.2)).le
    obtain ⟨q,hq,e⟩ := (sharp A ht).1
    refine ⟨q,hq,?_⟩
    rw [e]
    rcases h with rfl | rfl
    · norm_num [Design.gain]
    rw [neg_neg, exp_log Design.onset_mem.1, Design.critical_tie ha]

end
end Navier.Shear

/-- info: 'Navier.Shear.Evolves.readout' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Shear.Evolves.readout

/-- info: 'Navier.Shear.Admissible.bound' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Shear.Admissible.bound

/-- info: 'Navier.Shear.sharp' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Shear.sharp

/-- info: 'Navier.Shear.amplifies' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Shear.amplifies

/-- info: 'Navier.Shear.benchmark' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Shear.benchmark

/-- info: 'Navier.Shear.supercritical_peak' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Shear.supercritical_peak

/-- info: 'Navier.Shear.onset_times' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Shear.onset_times

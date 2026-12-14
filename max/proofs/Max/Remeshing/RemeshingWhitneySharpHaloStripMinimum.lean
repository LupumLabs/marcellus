import Max.Remeshing.RemeshingWhitneySharpHaloStripGain

/-! # The attained sharp excess on each native strip and radius -/

namespace Max.RemeshingWhitneyWriteHaloStrip

open LinearMap (BilinForm)
open PassiveFeedback (IsMetric)
open RemeshingWriteHalo (riesz riesz_apply)

noncomputable section
set_option autoImplicit false
variable {n : ℕ}

private theorem curl_zero' (c : Cell n) : curl (0 : Coarse n) c = 0 := by
  simp [curl, coarseLocal, signed]

theorem curl_add' (u v : Coarse n) (c : Cell n) : curl (u+v) c = curl u c + curl v c := by
  simpa only [one_smul, one_mul] using curl_affine u v 1 c

theorem curl_smul' (u : Coarse n) (t : ℝ) (c : Cell n) : curl (t • u) c = t*curl u c := by
  simpa only [zero_add, curl_zero'] using curl_affine 0 u t c

theorem curl_sub' (u v : Coarse n) (c : Cell n) : curl (u-v) c = curl u c - curl v c := by
  simpa only [neg_one_smul, neg_one_mul, sub_eq_add_neg] using curl_affine u v (-1) c

/-- Homogeneous changes of a lift have zero curl and vanish on every forced exterior edge. -/
def variations (n r : ℕ) : Submodule ℝ (Coarse n) where
  carrier := {u | (∀ c, curl u c = 0) ∧
    ∀ (e : Common n) (c : Cell n) (j : Fin 3), (coarseIncidence c j).1 = .inl e →
      r < level c → u (.inl e) = 0}
  zero_mem' := ⟨curl_zero', fun _ _ _ _ _ => rfl⟩
  add_mem' := by
    rintro u v ⟨hu, eu⟩ ⟨hv, ev⟩
    exact ⟨fun c => by rw [curl_add', hu, hv, add_zero],
      fun e c j eq out => by simp only [Pi.add_apply, eu e c j eq out, ev e c j eq out, add_zero]⟩
  smul_mem' := by
    rintro t u ⟨hu, eu⟩
    exact ⟨fun c => by rw [curl_smul', hu, mul_zero],
      fun e c j eq out => by simp only [Pi.smul_apply, eu e c j eq out, smul_zero]⟩

theorem lifts_iff_variation (r : ℕ) (h : Coarse n) :
    LiftsExterior r h ↔ h+p n ∈ variations n r := by
  constructor
  · rintro ⟨closed, rows⟩
    exact ⟨fun c => by rw [curl_add', closed, curl_p, add_zero],
      fun e c j eq out => by rw [Pi.add_apply, rows e c j eq out, neg_add_cancel]⟩
  · rintro ⟨closed, rows⟩
    exact ⟨fun c => by simpa only [curl_add', curl_p, add_zero] using closed c,
      fun e c j eq out => eq_neg_of_add_eq_zero_left (rows e c j eq out)⟩

private theorem restricted_metric (W : Submodule ℝ (Coarse n)) : IsMetric ((coarseMass n).restrict W) :=
  ⟨⟨fun u v => (coarse_metric n).symm.eq (u : Coarse n) v⟩, fun u h => (coarse_metric n).pos (u : Coarse n)
    (fun zero => h (Subtype.ext zero))⟩

/-- One Riesz solve, only on closed coarse variations supported inside the allowed incidence mask. -/
def bestLift (n r : ℕ) : Coarse n :=
  let W := variations n r
  ((riesz (restricted_metric W) (((coarseMass n) (p n)).comp W.subtype)) : W).val - p n

theorem bestLift_lifts (n r : ℕ) : LiftsExterior r (bestLift n r) := by
  rw [lifts_iff_variation, bestLift, sub_add_cancel]
  exact Subtype.property _

theorem bestLift_orthogonal (r : ℕ) (v : variations n r) : coarseMass n (bestLift n r) v = 0 := by
  let W := variations n r
  let f := ((coarseMass n) (p n)).comp W.subtype
  rw [bestLift, BilinForm.sub_left, sub_eq_zero]
  exact riesz_apply (restricted_metric W) f v

theorem bestLift_pythagoras {r : ℕ} {h : Coarse n} (lift : LiftsExterior r h) :
    coarseMass n h h = coarseMass n (bestLift n r) (bestLift n r) +
      coarseMass n (h-bestLift n r) (h-bestLift n r) := by
  let a := bestLift n r
  have diff : h-a ∈ variations n r := by
    have sub := (variations n r).sub_mem ((lifts_iff_variation r h).1 lift)
      ((lifts_iff_variation r a).1 (bestLift_lifts n r))
    simpa only [add_sub_add_right_eq_sub] using sub
  have orth := bestLift_orthogonal r ⟨h-a, diff⟩
  change coarseMass n a (h-a) = 0 at orth
  rw [BilinForm.sub_right] at orth
  change _ = coarseMass n a a + coarseMass n (h-a) (h-a)
  rw [BilinForm.sub_left, BilinForm.sub_right, BilinForm.sub_right, (coarse_metric n).symm.eq h a]
  linarith

/-- Sharp physical squared-energy amplification minus one. -/
def sharpExcess (n r : ℕ) : ℝ := (26/53)*coarseMass n (bestLift n r) (bestLift n r)

theorem permitsBudget_iff_sharp (n r : ℕ) (ε : ℝ) : PermitsBudget n r ε ↔ sharpExcess n r ≤ ε := by
  rw [permitsBudget_iff_lift]
  constructor
  · rintro ⟨h, lift, bound⟩
    rw [bestLift_pythagoras lift] at bound
    unfold sharpExcess
    linarith only [bound, nativeEnergy_nonneg (coarse_metric n) (h-bestLift n r)]
  · exact fun bound => ⟨_, bestLift_lifts n r, bound⟩

theorem sharp_nonnegative (n r : ℕ) : 0 ≤ sharpExcess n r :=
  mul_nonneg (by norm_num) (nativeEnergy_nonneg (coarse_metric n) _)

theorem sharp_antitone (n : ℕ) : Antitone (sharpExcess n) := by
  intro r s le
  exact (permitsBudget_iff_sharp ..).1 (permitsBudget_mono le le_rfl
    ((permitsBudget_iff_sharp ..).2 (le_refl (sharpExcess n r))))

theorem sharp_zero_iff (n r : ℕ) : sharpExcess n r = 0 ↔ 2*n+3 ≤ r := by
  constructor
  · intro zero
    obtain ⟨R, _, curls, copies, bound⟩ := (permitsBudget_iff_sharp n r 0).2 zero.le
    apply (admitsRadius_iff n r).1
    exact ⟨R, fun x b => by simpa only [add_zero, one_mul] using bound x b, curls, copies⟩
  · intro all
    apply le_antisymm _ (sharp_nonnegative n r)
    apply (permitsBudget_iff_sharp ..).1
    exact ⟨project n, project_inject, curl_project, fun _ c _ _ out =>
      False.elim ((not_lt_of_ge ((level_bound c).trans all)) out),
      fun x b => by simpa only [add_zero, one_mul] using global_contractive x b⟩

theorem sharp_full_positive_before (n r : ℕ) (before : r < 2*n+3) : 0 < sharpExcess n r :=
  lt_of_le_of_ne (sharp_nonnegative n r) (fun zero => (Nat.not_le_of_lt before)
    ((sharp_zero_iff n r).1 zero.symm))

end
end Max.RemeshingWhitneyWriteHaloStrip

/-- info: 'Max.RemeshingWhitneyWriteHaloStrip.permitsBudget_iff_sharp' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.RemeshingWhitneyWriteHaloStrip.permitsBudget_iff_sharp

/-- info: 'Max.RemeshingWhitneyWriteHaloStrip.sharp_zero_iff' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.RemeshingWhitneyWriteHaloStrip.sharp_zero_iff

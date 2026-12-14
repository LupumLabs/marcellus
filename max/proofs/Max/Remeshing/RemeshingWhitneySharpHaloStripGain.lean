import Max.Remeshing.RemeshingWhitneyWriteHaloStrip

/-! # Rank-one sharp gain on the physically assembled Whitney strip

The two independent fine details generate a one-dimensional exterior discrepancy.
One original coarse closed cochain therefore decides a full-field squared gain budget.
-/

namespace Max.RemeshingWhitneyWriteHaloStrip

open LinearMap (BilinForm)
open PassiveFeedback (IsMetric)

noncomputable section
set_option autoImplicit false

variable {n : ℕ}

/-- In the unit-integral basis each equal-area oriented child receives half the parent flux. -/
def injectFlux (n : ℕ) : (Cell n → ℝ) →ₗ[ℝ] (FineCell n → ℝ) :=
  LinearMap.pi (Sum.elim (fun o => LinearMap.proj (some o))
    (fun _ => (1/2 : ℝ) • LinearMap.proj none))

theorem fluxSum_injectFlux (b : Cell n → ℝ) : fluxSum n (injectFlux n b) = b := by
  funext c
  cases c with
  | some o => rfl
  | none =>
    change (1/2)*b none+(1/2)*b none = b none
    ring

theorem injectFlux_isometry (b : Cell n → ℝ) : fineFluxEnergy (injectFlux n b) = coarseFluxEnergy b := by
  have eq := magnetic_defect (injectFlux n b)
  rw [fluxSum_injectFlux] at eq
  change _ - _ = ((1/2)*b none - (1/2)*b none)^2 at eq
  linarith

/-- The magnetic output is the signed sum of the original child fluxes. -/
def PhysicalBudget (R : Fine n →ₗ[ℝ] Coarse n) (ε : ℝ) : Prop :=
  ∀ x b, coarseMass n (R x) (R x) + coarseFluxEnergy (fluxSum n b) ≤
    (1 + ε) * (fineMass n x x + fineFluxEnergy b)

/-- All original edge inputs, all original circulations and every exterior incidence. -/
def PermitsBudget (n r : ℕ) (ε : ℝ) : Prop :=
  ∃ R : Fine n →ₗ[ℝ] Coarse n, (∀ u, R (inject n u) = u) ∧
    (∀ x c, curl (R x) c = fluxSum n (fineCurl x) c) ∧ CopiesOutside r R ∧ PhysicalBudget R ε

/-- The unit-amplitude exterior discrepancy in the original global edge directions. -/
def LiftsExterior (r : ℕ) (h : Coarse n) : Prop :=
  (∀ c, curl h c = 0) ∧
    ∀ (e : Common n) (c : Cell n) (j : Fin 3), (coarseIncidence c j).1 = .inl e →
      r < level c → h (.inl e) = -p n (.inl e)

/-- Unique minimum-energy normal detail with scalar forcing one. -/
def worstDetail (n : ℕ) : Fine n := normal n (21/13) (-3/13)

theorem beta_inject (u : Coarse n) : beta n (inject n u) = 0 := by
  norm_num [beta_source, inject, Matrix.cons_val_two]
  ring

theorem project_normal (a b : ℝ) : project n (normal n a b) = 0 := by
  rw [normal, map_sub, project_detail, project_inject, sub_self]

theorem worst_detail_data (n : ℕ) :
    project n (worstDetail n) = 0 ∧ beta n (worstDetail n) = 1 ∧
      fineMass n (worstDetail n) (worstDetail n) = 53/26 := by
  refine ⟨project_normal .., ?_, ?_⟩
  · rw [worstDetail, normal, map_sub, beta_inject, sub_zero, beta_source]
    norm_num [detail, Matrix.cons_val_two]
  · rw [worstDetail, normal_pair]
    norm_num

theorem worst_common (e : Common n) : worstDetail n (.inl e) = -p n (.inl e) := by
  norm_num [worstDetail, normal, detail, inject]

theorem nativeEnergy_nonneg {V : Type*} [AddCommGroup V] [Module ℝ V]
    {M : BilinForm ℝ V} (metric : IsMetric M) (v : V) : 0 ≤ M v v := by
  by_cases h : v = 0
  · simp [h]
  · exact (metric.pos _ h).le

theorem flux_energy_nonneg (b : FineCell n → ℝ) : 0 ≤ fineFluxEnergy b := by
  unfold fineFluxEnergy
  apply Finset.sum_nonneg
  intro c _
  rw [fine_flux_weight]
  cases c <;> simp <;> positivity

/-- Physical squared dual norm of the complete detail forcing and its exact slack. -/
theorem beta_schur (x : Fine n) :
    (26/53) * (fineMass n x x - coarseMass n (project n x) (project n x)) - (beta n x)^2 =
      (eta₁ n x + 7*eta₂ n x)^2 / 53 := by
  rw [electric_defect, beta_eq]
  ring

/-- A scalar forcing applied to one global coarse cochain. -/
def liftMap (h : Coarse n) : Fine n →ₗ[ℝ] Coarse n := project n + (beta n).smulRight h

theorem liftMap_inject (h u : Coarse n) : liftMap h (inject n u) = u := by
  change project n (inject n u) + beta n (inject n u) • h = u
  rw [project_inject, beta_inject, zero_smul, add_zero]

theorem curl_affine (u h : Coarse n) (t : ℝ) (c : Cell n) :
    curl (u + t • h) c = curl u c + t * curl h c := by
  have hloc (j : Fin 3) : coarseLocal (u + t • h) c j =
      coarseLocal u c j + t * coarseLocal h c j := by
    unfold coarseLocal signed
    split <;> simp [add_comm]
  simp only [curl, hloc, Finset.sum_add_distrib, Finset.mul_sum]

theorem liftMap_curl (h : Coarse n) (closed : ∀ c, curl h c = 0) (x : Fine n) (c : Cell n) :
    curl (liftMap h x) c = fluxSum n (fineCurl x) c := by
  change curl (project n x + beta n x • h) c = _
  rw [curl_affine, closed, mul_zero, add_zero, curl_project]

theorem liftMap_copies {r : ℕ} {h : Coarse n} (lift : LiftsExterior r h) :
    CopiesOutside r (liftMap h) := by
  intro e c j eq out x
  change project n x (.inl e) + beta n x * h (.inl e) = _
  rw [project_common, lift.2 e c j eq out]
  ring

theorem liftMap_bound (h : Coarse n) : PhysicalBudget (liftMap h) ((26/53) * coarseMass n h h) := by
  intro x b
  let u := project n x
  let H := coarseMass n h h
  let m := coarseMass n u h
  let U := coarseMass n u u
  let t := beta n x
  let F := fineMass n x x
  have cs : m^2 ≤ U*H := (coarseMass n).apply_sq_le_of_symm
    (nativeEnergy_nonneg (coarse_metric n)) (BilinForm.isSymm_iff.mp (coarse_metric n).symm) u h
  have hn : 0 ≤ H := nativeEnergy_nonneg (coarse_metric n) h
  have schur : 0 ≤ (26/53)*(F-U) - t^2 := by
    rw [beta_schur]
    positivity
  have electric : coarseMass n (liftMap h x) (liftMap h x) ≤ (1+(26/53)*H)*F := by
    change coarseMass n (u+t • h) (u+t • h) ≤ _
    simp only [BilinForm.add_left, BilinForm.add_right, BilinForm.smul_left, BilinForm.smul_right,
      (coarse_metric n).symm.eq h u]
    change U + t*m + t*(m+t*H) ≤ _
    nlinarith only [mul_nonneg (show 0 ≤ 1+(26/53)*H by positivity) schur,
      sq_nonneg ((26/53)*m-t), cs]
  have mag := magnetic_defect b
  have magExtra := mul_nonneg hn (flux_energy_nonneg b)
  change _ ≤ (1+(26/53)*H)*(F+_)
  nlinarith only [electric, mag, sq_nonneg (b (.inr true) - b (.inr false)), magExtra]

theorem electric_of_budget {R : Fine n →ₗ[ℝ] Coarse n} {ε : ℝ} (gain : PhysicalBudget R ε)
    (x : Fine n) : coarseMass n (R x) (R x) ≤ (1+ε) * fineMass n x x := by
  simpa [coarseFluxEnergy, fineFluxEnergy] using gain x 0

theorem budget_mono {R : Fine n →ₗ[ℝ] Coarse n} {ε δ : ℝ} (gain : PhysicalBudget R ε)
    (le : ε ≤ δ) : PhysicalBudget R δ := by
  intro x b
  exact (gain x b).trans (mul_le_mul_of_nonneg_right (by linarith)
    (add_nonneg (nativeEnergy_nonneg (fine_metric n) x) (flux_energy_nonneg b)))

/-- A fine input giving equality for the induced detail response of a linear retraction.
The input is zero when the induced response is zero. -/
theorem attaining_field {R : Fine n →ₗ[ℝ] Coarse n} (reproduces : ∀ u, R (inject n u) = u) :
    let h := R (worstDetail n)
    let H := coarseMass n h h
    let x := inject n h + ((26/53) * H) • worstDetail n
    fineMass n x x = H * (1 + (26/53)*H) ∧
      coarseMass n (R x) (R x) = (1+(26/53)*H)*fineMass n x x := by
  dsimp only
  let h := R (worstDetail n)
  let H := coarseMass n h h
  let t := (26/53)*H
  have orth := normal_orthogonal (n := n) (21/13) (-3/13) h
  change fineMass n (inject n h) (worstDetail n) = 0 at orth
  have energy : fineMass n (inject n h + t • worstDetail n) (inject n h + t • worstDetail n) =
      H*(1+t) := by
    simp only [BilinForm.add_left, BilinForm.add_right, BilinForm.smul_left, BilinForm.smul_right,
      (fine_metric n).symm.eq (worstDetail n) (inject n h), orth, inject_isometry,
      (worst_detail_data n).2.2]
    change H+t*0+t*(0+t*(53/26)) = _
    dsimp only [t]
    ring
  refine ⟨energy, ?_⟩
  change coarseMass n (R (inject n h + t • _)) (R (inject n h + t • _)) = (1+t)*_
  rw [energy, map_add, map_smul, reproduces]
  change coarseMass n (h+t • h) (h+t • h) = _
  simp only [BilinForm.add_left, BilinForm.add_right, BilinForm.smul_left, BilinForm.smul_right]
  change H+t*H+t*(H+t*H) = _
  ring

theorem induced_lift_cost {R : Fine n →ₗ[ℝ] Coarse n} {ε : ℝ}
    (reproduces : ∀ u, R (inject n u) = u) (gain : PhysicalBudget R ε) :
    (26/53) * coarseMass n (R (worstDetail n)) (R (worstDetail n)) ≤ ε := by
  let h := R (worstDetail n)
  let H := coarseMass n h h
  let t := (26/53)*H
  let x := inject n h + t • worstDetail n
  have result := attaining_field reproduces
  change fineMass n x x = H*(1+t) ∧ coarseMass n (R x) (R x) = (1+t)*fineMass n x x at result
  by_cases zero : h = 0
  · have bound := electric_of_budget gain (inject n (p n))
    rw [reproduces, inject_isometry, p_energy] at bound
    change (26/53)*coarseMass n h h ≤ _
    rw [zero, BilinForm.zero_left]
    linarith
  · have pos : 0 < H := (coarse_metric n).pos _ zero
    have positive : 0 < fineMass n x x := by rw [result.1]; dsimp [t]; positivity
    have bound := electric_of_budget gain x
    rw [result.2] at bound
    exact (add_le_add_iff_left 1).mp ((mul_le_mul_iff_left₀ positive).mp bound)

theorem liftMap_budget_iff (h : Coarse n) (ε : ℝ) :
    PhysicalBudget (liftMap h) ε ↔ (26/53)*coarseMass n h h ≤ ε := by
  refine ⟨fun bound => ?_, budget_mono (liftMap_bound h)⟩
  have induced := induced_lift_cost (liftMap_inject h) bound
  have resp : liftMap h (worstDetail n) = h := by
    change project n _ + beta n _ • h = _
    rw [(worst_detail_data n).1, (worst_detail_data n).2.1, one_smul, zero_add]
  rwa [resp] at induced

/-- The exact joint threshold is a single minimum-energy closed extension on coarse edges. -/
theorem permitsBudget_iff_lift (r : ℕ) (ε : ℝ) : PermitsBudget n r ε ↔
    ∃ h : Coarse n, LiftsExterior r h ∧ (26/53)*coarseMass n h h ≤ ε := by
  constructor
  · rintro ⟨R, reproduce, commute, copies, bound⟩
    refine ⟨R (worstDetail n), ⟨fun c => ?_, fun e c j eq out => ?_⟩,
      induced_lift_cost reproduce bound⟩
    · rw [commute, ← curl_project, (worst_detail_data n).1]
      simp [curl, coarseLocal, signed]
    · rw [copies e c j eq out, worst_common]
  · rintro ⟨h, lift, cost⟩
    exact ⟨liftMap h, liftMap_inject h, liftMap_curl h lift.1, liftMap_copies lift,
      (liftMap_budget_iff h ε).2 cost⟩

theorem permitsBudget_mono {r s : ℕ} {ε δ : ℝ} (radius : r ≤ s) (budget : ε ≤ δ)
    (pass : PermitsBudget n r ε) : PermitsBudget n s δ := by
  obtain ⟨R, rep, curls, copies, gain⟩ := pass
  exact ⟨R, rep, curls, fun e c j eq out => copies e c j eq (lt_of_le_of_lt radius out),
    budget_mono gain budget⟩

end
end Max.RemeshingWhitneyWriteHaloStrip

/-- info: 'Max.RemeshingWhitneyWriteHaloStrip.permitsBudget_iff_lift' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.RemeshingWhitneyWriteHaloStrip.permitsBudget_iff_lift

/-- info: 'Max.RemeshingWhitneyWriteHaloStrip.liftMap_budget_iff' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.RemeshingWhitneyWriteHaloStrip.liftMap_budget_iff

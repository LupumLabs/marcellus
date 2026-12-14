import Max.Contact.UnilateralFrictionTwoSite

/-! # Scalar solutions for two friction sites

A feasible pair with tangent separation has an exact scalar solution.
Coincident sites admit a scalar solution at a source wide enough for the
target cone. Force balance alone guarantees the existence of such a source.
-/

namespace Max.UnilateralFrictionTwoSiteScalar

open Matrix TransferRigidMotion UnilateralFrictionScatter UnilateralFrictionCertificate
  UnilateralFrictionSynthesis UnilateralFrictionTwoSite UnilateralWrenchEnergy

set_option autoImplicit false

theorem realPoint_injective : Function.Injective realPoint := by
  intro p q same
  funext i
  have h := congrFun same i
  change (p i : ℝ) = (q i : ℝ) at h
  exact_mod_cast h

/-- A real share on a rational line through distinct sites is rational. -/
theorem rational_share_of_line (p : Fin 2 → Vec3 ℚ) (q : Vec3 ℚ)
    (distinct : p 0 ≠ p 1) (a : ℝ)
    (line : realPoint q - realPoint (p 1) = a • (realPoint (p 0) - realPoint (p 1))) :
    ∃ α : ℚ, (α : ℝ) = a ∧ q - p 1 = α • (p 0 - p 1) := by
  have different : ∃ j, p 0 j ≠ p 1 j := by
    by_contra! same
    exact distinct (funext same)
  obtain ⟨j, hj⟩ := different
  let α := (q j - p 1 j) / (p 0 j - p 1 j)
  have denominator : (p 0 j : ℝ) - (p 1 j : ℝ) ≠ 0 :=
    sub_ne_zero.mpr (by exact_mod_cast hj)
  have coordinate (i : Fin 3) :
      (q i : ℝ) - (p 1 i : ℝ) = a * ((p 0 i : ℝ) - (p 1 i : ℝ)) :=
    congrFun line i
  have cast : (α : ℝ) = a := by
    simpa only [α, Rat.cast_div, Rat.cast_sub] using (div_eq_iff denominator).2 (coordinate j)
  refine ⟨α, cast, ?_⟩
  funext i
  have h := coordinate i
  rw [← cast] at h
  change q i - p 1 i = α * (p 0 i - p 1 i)
  exact_mod_cast h

private theorem mapsCone_smul_one {μ ν a : ℝ} (hμ : 0 ≤ μ) (ha : 0 ≤ a)
    (wide : 0 < a → μ ≤ ν) : MapsCone μ ν (a • (1 : Block ℝ)) := by
  rcases ha.eq_or_lt with zero | positive
  · rw [← zero, zero_smul]
    intro f _
    simp [InCone]
  · intro f hf
    rw [smul_mulVec, one_mulVec]
    refine ⟨mul_nonneg ha hf.1, ?_⟩
    change (a * f 1)^2 + (a * f 2)^2 ≤ (ν * (a * f 0))^2
    have widen : (μ * f 0)^2 ≤ (ν * f 0)^2 :=
      (sq_le_sq₀ (mul_nonneg hμ hf.1) (mul_nonneg (hμ.trans (wide positive)) hf.1)).mpr
        (mul_le_mul_of_nonneg_right (wide positive) hf.1)
    nlinarith only [mul_le_mul_of_nonneg_left (hf.2.trans widen) (sq_nonneg a)]

/-- A nonnegative scalar share is feasible if each source with a positive
share accepts the target cone. -/
theorem rational_scalar_two_site (μ : ℚ) (ν : Fin 2 → ℚ) (p : Fin 2 → Vec3 ℚ) (q : Vec3 ℚ)
    (hμ : 0 ≤ μ) (α : ℚ) (hα₀ : 0 ≤ α) (hα₁ : α ≤ 1)
    (line : q - p 1 = α • (p 0 - p 1))
    (wide₀ : 0 < α → μ ≤ ν 0) (wide₁ : α < 1 → μ ≤ ν 1) :
    ∃ R : Fin 2 → Block ℚ, Feasible (μ : ℝ) (fun i => (ν i : ℝ))
      (fun i => realPoint (p i)) (realPoint q) (fun i => realMatrix (R i)) := by
  let w : Fin 2 → ℚ := ![α, 1 - α]
  let R (i : Fin 2) := w i • (1 : Block ℚ)
  have cast (i : Fin 2) : realMatrix (R i) = (w i : ℝ) • (1 : Block ℝ) := by
    ext j k
    by_cases equal : j = k <;> simp [R, realMatrix, equal]
  have w₀ : (w 0 : ℝ) = (α : ℝ) := rfl
  have w₁ : (w 1 : ℝ) = 1 - (α : ℝ) := by simp [w]
  have total : ∑ i, (w i : ℝ) = 1 := by rw [Fin.sum_univ_two, w₀, w₁]; ring
  have centroid :
      realPoint q = (α : ℝ) • realPoint (p 0) + (1 - (α : ℝ)) • realPoint (p 1) := by
    funext i
    have h := congrFun line i
    change q i - p 1 i = α * (p 0 i - p 1 i) at h
    have hR : (q i : ℝ) - (p 1 i : ℝ) = (α : ℝ) * ((p 0 i : ℝ) - (p 1 i : ℝ)) := by
      exact_mod_cast h
    change (q i : ℝ) = (α : ℝ) * (p 0 i : ℝ) + (1 - (α : ℝ)) * (p 1 i : ℝ)
    linear_combination hR
  refine ⟨R, ?_, ?_, ?_⟩
  · simp only [ConservesResultant, cast, ← Finset.sum_smul, total, one_smul]
  · simp only [BalancesMoment, Fin.sum_univ_two, cast, w₀, w₁, Matrix.mul_smul, mul_one]
    ext j k
    fin_cases j <;> fin_cases k <;> simp [momentMatrix, centroid] <;> ring
  · have hμR : (0 : ℝ) ≤ (μ : ℝ) := by exact_mod_cast hμ
    intro i
    change MapsCone (μ : ℝ) (ν i) (realMatrix (R i))
    rw [cast]
    fin_cases i
    · change MapsCone (μ : ℝ) (ν 0) ((α : ℝ) • (1 : Block ℝ))
      refine mapsCone_smul_one hμR (by exact_mod_cast hα₀) (fun pos => ?_)
      exact_mod_cast wide₀ (by exact_mod_cast pos)
    · change MapsCone (μ : ℝ) (ν 1) ((w 1 : ℝ) • (1 : Block ℝ))
      rw [w₁]
      have le : (α : ℝ) ≤ 1 := by exact_mod_cast hα₁
      refine mapsCone_smul_one hμR (sub_nonneg.mpr le) (fun pos => ?_)
      exact_mod_cast wide₁ (by exact_mod_cast sub_pos.mp pos)

private theorem tangent_support {ν : ℝ} (hν : 0 ≤ ν) {g : Vec3 ℝ}
    (hg : InCone ν g) {u v : ℝ} (unit : u^2 + v^2 = 1) : u*g 1 + v*g 2 ≤ ν*g 0 := by
  have sq : (u*g 1 + v*g 2)^2 ≤ (ν*g 0)^2 := calc
    _ ≤ (u^2 + v^2) * ((g 1)^2 + (g 2)^2) := by nlinarith only [sq_nonneg (u*g 2 - v*g 1)]
    _ = (g 1)^2 + (g 2)^2 := by rw [unit, one_mul]
    _ ≤ _ := hg.2
  have bound := sq_le_sq.mp sq
  rw [abs_of_nonneg (mul_nonneg hν hg.1)] at bound
  exact (le_abs_self _).trans bound

/-- Two sources preserving force cannot both be strictly narrower than
the target cone. -/
theorem target_le_some_source (μ : ℝ) (ν : Fin 2 → ℝ) (hν : ∀ i, 0 ≤ ν i)
    {A : Fin 2 → Block ℝ} (force : ConservesResultant A)
    (maps : ∀ i, MapsCone μ (ν i) (A i)) : μ ≤ ν 0 ∨ μ ≤ ν 1 := by
  by_contra! smaller
  let f : Vec3 ℝ := ![1, μ, 0]
  have hf : InCone μ f := by simp [InCone, f, Matrix.cons_val_two]
  let g₀ := A 0 *ᵥ f
  let g₁ := A 1 *ᵥ f
  have balance : g₀ + g₁ = f := by
    simpa only [Fin.sum_univ_two, g₀, g₁] using (conservesResultant_iff A).mp force f
  have normal : g₀ 0 + g₁ 0 = 1 := congrFun balance 0
  have tangent : g₀ 1 + g₁ 1 = μ := congrFun balance 1
  have cone₀ : InCone (ν 0) g₀ := maps 0 f hf
  have cone₁ : InCone (ν 1) g₁ := maps 1 f hf
  have bound₀ : g₀ 1 ≤ ν 0*g₀ 0 := by
    simpa using tangent_support (hν 0) cone₀ (u := 1) (v := 0) (by norm_num)
  have bound₁ : g₁ 1 ≤ ν 1*g₁ 0 := by
    simpa using tangent_support (hν 1) cone₁ (u := 1) (v := 0) (by norm_num)
  let ω := max (ν 0) (ν 1)
  have hω : ω < μ := max_lt smaller.1 smaller.2
  apply hω.not_ge
  calc
    μ = g₀ 1 + g₁ 1 := tangent.symm
    _ ≤ ν 0*g₀ 0 + ν 1*g₁ 0 := add_le_add bound₀ bound₁
    _ ≤ ω*g₀ 0 + ω*g₁ 0 :=
      add_le_add (mul_le_mul_of_nonneg_right (le_max_left _ _) cone₀.1)
        (mul_le_mul_of_nonneg_right (le_max_right _ _) cone₁.1)
    _ = ω := by rw [← mul_add, normal, mul_one]

private theorem perpendicular_tangent (d : Vec3 ℝ) (hd : d ≠ 0) (d₀ : d 0 = 0) :
    ∃ u v : ℝ, u^2 + v^2 = 1 ∧ u*d 1 + v*d 2 = 0 := by
  let r := Real.sqrt ((d 1)^2 + (d 2)^2)
  have sq : r^2 = (d 1)^2 + (d 2)^2 := Real.sq_sqrt (by positivity)
  have nonzero : r ≠ 0 := by
    intro zero
    have sum : (d 1)^2 + (d 2)^2 = 0 := by simpa [zero] using sq.symm
    apply hd
    funext i
    fin_cases i
    · exact d₀
    · change d 1 = 0
      exact sq_eq_zero_iff.mp (by linarith only [sum, sq_nonneg (d 1), sq_nonneg (d 2)])
    · change d 2 = 0
      exact sq_eq_zero_iff.mp (by linarith only [sum, sq_nonneg (d 1), sq_nonneg (d 2)])
  refine ⟨-(d 2)/r, d 1/r, ?_, ?_⟩
  · field_simp [nonzero]
    nlinarith only [sq]
  · field_simp [nonzero]
    ring

/-- A load perpendicular to the site line retains both its scalar normal
share and its scalar projection in that tangent direction. -/
private theorem tangent_share {μ ν a : ℝ} (hν : 0 ≤ ν) (d w : Vec3 ℝ)
    (d₀ : d 0 = 0) {u v : ℝ} (unit : u^2 + v^2 = 1) (perpendicular : u*d 1 + v*d 2 = 0)
    (maps : MapsCone μ ν (lineBlock a d w)) : 0 ≤ a ∧ (0 < a → μ ≤ ν) := by
  let f : Vec3 ℝ := ![1, μ*u, μ*v]
  have hf : InCone μ f := by
    refine ⟨by norm_num [f], ?_⟩
    change (μ*u)^2 + (μ*v)^2 ≤ (μ*1)^2
    exact le_of_eq (by linear_combination μ^2 * unit)
  let r := w ⬝ᵥ f
  let g : Vec3 ℝ := a • f + r • d
  have cone : InCone ν g := by simpa only [g, r, lineBlock_apply] using maps f hf
  have normal : g 0 = a := by
    change a*1 + r*d 0 = a
    rw [d₀, mul_zero, add_zero, mul_one]
  have tangent : u*g 1 + v*g 2 = a*μ := calc
    _ = a*μ*(u^2 + v^2) + r*(u*d 1 + v*d 2) := by
      change u*(a*(μ*u) + r*d 1) + v*(a*(μ*v) + r*d 2) = _
      ring
    _ = _ := by rw [unit, perpendicular, mul_zero, add_zero, mul_one]
  refine ⟨by simpa only [normal] using cone.1, fun positive => ?_⟩
  have bound := tangent_support hν cone unit
  rw [normal, tangent, mul_comm a μ] at bound
  exact le_of_mul_le_mul_right bound positive

/-- Distinct sites with equal normal coordinate admit a rational scalar
solution whenever they admit a real solution. -/
theorem rational_tangent_two_site (μ : ℚ) (ν : Fin 2 → ℚ) (p : Fin 2 → Vec3 ℚ) (q : Vec3 ℚ)
    (hμ : 0 ≤ μ) (hν : ∀ i, 0 ≤ ν i) (distinct : p 0 ≠ p 1) (tangent : p 0 0 = p 1 0)
    (h : ∃ A, Feasible (μ : ℝ) (fun i => (ν i : ℝ)) (fun i => realPoint (p i)) (realPoint q) A) :
    ∃ R : Fin 2 → Block ℚ, Feasible (μ : ℝ) (fun i => (ν i : ℝ))
      (fun i => realPoint (p i)) (realPoint q) (fun i => realMatrix (R i)) := by
  let pR (i : Fin 2) := realPoint (p i)
  let d := pR 0 - pR 1
  have distinctR : pR 0 ≠ pR 1 := fun eq => distinct (realPoint_injective eq)
  have d₀ : d 0 = 0 := by
    change (p 0 0 : ℝ) - (p 1 0 : ℝ) = 0
    exact sub_eq_zero.mpr (by exact_mod_cast tangent)
  obtain ⟨u, v, unit, perpendicular⟩ := perpendicular_tangent d (sub_ne_zero.mpr distinctR) d₀
  obtain ⟨A, force, moment, maps⟩ := h
  obtain ⟨a, w, line, first, second⟩ :=
    (balances_iff_linePair pR (realPoint q) A distinctR).mp ⟨force, moment⟩
  have maps₀ : MapsCone (μ : ℝ) (ν 0) (lineBlock a d w) := by
    simpa only [d, first] using maps 0
  have maps₁ : MapsCone (μ : ℝ) (ν 1) (lineBlock (1-a) d (-w)) := by
    simpa only [d, second, first, complement_lineBlock] using maps 1
  have hνR (i : Fin 2) : (0 : ℝ) ≤ ν i := by exact_mod_cast hν i
  obtain ⟨a₀, wide₀⟩ := tangent_share (hνR 0) d w d₀ unit perpendicular maps₀
  obtain ⟨a₁, wide₁⟩ := tangent_share (hνR 1) d (-w) d₀ unit perpendicular maps₁
  obtain ⟨α, cast, lineQ⟩ := rational_share_of_line p q distinct a line
  rw [← cast] at a₀ a₁ wide₀ wide₁
  refine rational_scalar_two_site μ ν p q hμ α ?_ ?_ lineQ ?_ ?_
  · exact_mod_cast a₀
  · exact_mod_cast sub_nonneg.mp a₁
  · intro pos
    exact_mod_cast wide₀ (by exact_mod_cast pos)
  · intro lt
    have ltR : (α : ℝ) < 1 := by exact_mod_cast lt
    exact_mod_cast wide₁ (sub_pos.mpr ltR)

private theorem momentMatrix_injective {K : Type*} [Ring K] :
    Function.Injective (momentMatrix : Vec3 K → Block K) := by
  intro x y eq
  funext i
  fin_cases i
  · exact congrFun (congrFun eq 2) 1
  · exact congrFun (congrFun eq 0) 2
  · exact congrFun (congrFun eq 1) 0

/-- A feasible coincident pair lies at the target and can send the entire
load to a source that accepts the target cone. -/
theorem rational_coincident_two_site (μ : ℚ) (ν : Fin 2 → ℚ) (p : Fin 2 → Vec3 ℚ) (q : Vec3 ℚ)
    (hμ : 0 ≤ μ) (hν : ∀ i, 0 ≤ ν i) (coincident : p 0 = p 1)
    (h : ∃ A, Feasible (μ : ℝ) (fun i => (ν i : ℝ)) (fun i => realPoint (p i)) (realPoint q) A) :
    ∃ R : Fin 2 → Block ℚ, Feasible (μ : ℝ) (fun i => (ν i : ℝ))
      (fun i => realPoint (p i)) (realPoint q) (fun i => realMatrix (R i)) := by
  obtain ⟨A, force, moment, maps⟩ := h
  have q_at : q = p 1 := by
    change ∑ i, momentMatrix (realPoint (p i)) * A i = momentMatrix (realPoint q) at moment
    have sum : A 0 + A 1 = 1 := by
      simpa only [ConservesResultant, Fin.sum_univ_two] using force
    rw [Fin.sum_univ_two, coincident, ← Matrix.mul_add, sum, mul_one] at moment
    exact realPoint_injective (momentMatrix_injective moment.symm)
  have hνR (i : Fin 2) : (0 : ℝ) ≤ ν i := by exact_mod_cast hν i
  rcases target_le_some_source (μ : ℝ) (fun i => (ν i : ℝ)) hνR force maps with wide | wide
  · refine rational_scalar_two_site μ ν p q hμ 1 (by norm_num) le_rfl ?_ (fun _ => ?_) (by simp)
    · simp [q_at, coincident]
    · exact_mod_cast wide
  · refine rational_scalar_two_site μ ν p q hμ 0 le_rfl (by norm_num) ?_ (by simp) (fun _ => ?_)
    · simp [q_at]
    · exact_mod_cast wide

end Max.UnilateralFrictionTwoSiteScalar

/-- info: 'Max.UnilateralFrictionTwoSiteScalar.rational_share_of_line' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Max.UnilateralFrictionTwoSiteScalar.rational_share_of_line

/--
info: 'Max.UnilateralFrictionTwoSiteScalar.rational_scalar_two_site' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms Max.UnilateralFrictionTwoSiteScalar.rational_scalar_two_site

/-- info: 'Max.UnilateralFrictionTwoSiteScalar.target_le_some_source' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Max.UnilateralFrictionTwoSiteScalar.target_le_some_source

/--
info: 'Max.UnilateralFrictionTwoSiteScalar.rational_tangent_two_site' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms Max.UnilateralFrictionTwoSiteScalar.rational_tangent_two_site

/--
info: 'Max.UnilateralFrictionTwoSiteScalar.rational_coincident_two_site' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms Max.UnilateralFrictionTwoSiteScalar.rational_coincident_two_site

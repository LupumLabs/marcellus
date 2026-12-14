import Max.Remeshing.RemeshingWhitneyAnnulusTimeEdge

/-!
# Uniqueness of the admitted columns on the square-and-diamond annulus

The two original electric masses and signed incidence directories determine the
projection and the period-one harmonic representatives. The two observation
equations then determine different coarse writers on this mesh.
-/

namespace Max.RemeshingWhitneyAnnulusUniqueness

open Matrix RemeshingWhitneyAnnulusPeriod RemeshingWhitneyAnnulusTimeEdge
open RemeshingWhitneyControls (Mat pullback squaredEnergy squaredEnergy_pullback)

set_option autoImplicit false

private def rowDot : List ℚ → List ℚ → ℚ
  | a :: r, b :: x => a * b + rowDot r x
  | _, _ => 0

private theorem rowDot_ofFn {n : ℕ} (r x : Fin n → ℚ) :
    rowDot (List.ofFn r) (List.ofFn x) = r ⬝ᵥ x := by
  induction n with
  | zero => simp [rowDot, dotProduct]
  | succ n ih =>
    rw [List.ofFn_succ, List.ofFn_succ, rowDot, ih]
    exact (Fin.sum_univ_succ (fun i => r i * x i)).symm

private theorem rowDot_sub (a b x : List ℚ) (t : ℚ) (same : a.length = b.length) :
    rowDot (List.zipWith (fun u v => u - t * v) a b) x =
      rowDot a x - t * rowDot b x := by
  induction a generalizing b x with
  | nil => cases b <;> simp_all [rowDot]
  | cons u a ih =>
    cases b with
    | nil => simp at same
    | cons v b =>
      cases x with
      | nil => simp [rowDot]
      | cons w x =>
        simp only [List.length_cons, Nat.succ.injEq] at same
        simp only [List.zipWith_cons_cons, rowDot, ih b x same]
        ring

private theorem rowDot_of_zero (r x : List ℚ) (zeros : ∀ a ∈ x, a = 0) :
    rowDot r x = 0 := by
  induction x generalizing r with
  | nil => cases r <;> rfl
  | cons a x ih =>
    cases r with
    | nil => rfl
    | cons b r =>
      rw [rowDot, zeros a List.mem_cons_self, mul_zero, zero_add]
      exact ih r fun z hz => zeros z (List.mem_cons_of_mem _ hz)

private def eliminate (pivot row : List ℚ) : List ℚ :=
  let t := row.headD 0 / pivot.headD 0
  List.zipWith (fun u v => u - t * v) row.tail pivot.tail

/-- Each pivot eliminates the first remaining coordinate. Rows with zero
leading entry are eligible for subsequent pivots. -/
private def fullRank : ℕ → List (List ℚ) → Bool
  | 0, _ => true
  | n + 1, rows =>
    match rows.find? (fun r => r.headD 0 != 0) with
    | none => false
    | some pivot => fullRank n (rows.map (eliminate pivot))

private theorem fullRank_sound (x : List ℚ) (rows : List (List ℚ))
    (rank : fullRank x.length rows = true)
    (shape : ∀ r ∈ rows, r.length = x.length) (kernel : ∀ r ∈ rows, rowDot r x = 0) :
    ∀ a ∈ x, a = 0 := by
  induction x generalizing rows with
  | nil => simp
  | cons a x ih =>
    simp only [List.length_cons, fullRank] at rank
    cases found : rows.find? (fun r => r.headD 0 != 0) with
    | none => rw [found] at rank; contradiction
    | some pivot =>
      rw [found] at rank
      have member := List.mem_of_find?_eq_some found
      have nonzero : pivot.headD 0 ≠ 0 := by simpa using List.find?_some found
      cases pivot with
      | nil => simp at nonzero
      | cons p ps =>
        change p ≠ 0 at nonzero
        have pshape : ps.length = x.length := by simpa using shape _ member
        have pzero : p * a + rowDot ps x = 0 := kernel _ member
        have tailZeros : ∀ b ∈ x, b = 0 := by
          apply ih _ rank
          · intro r hr
            obtain ⟨s, hs, rfl⟩ := List.mem_map.mp hr
            have sizes := shape s hs
            cases s with
            | nil => simp at sizes
            | cons c s =>
              simp only [List.length_cons, Nat.succ.injEq] at sizes
              simp [eliminate, sizes, pshape]
          · intro r hr
            obtain ⟨s, hs, rfl⟩ := List.mem_map.mp hr
            have sizes := shape s hs
            cases s with
            | nil => simp at sizes
            | cons c s =>
              have szero : c * a + rowDot s x = 0 := kernel _ hs
              simp only [List.length_cons, Nat.succ.injEq] at sizes
              change rowDot (List.zipWith (fun u v => u - (c / p) * v) s ps) x = 0
              rw [rowDot_sub _ _ _ _ (sizes.trans pshape.symm)]
              field_simp
              linear_combination p * szero - c * pzero
        have headZero : a = 0 := by
          rw [rowDot_of_zero ps x tailZeros, add_zero] at pzero
          exact (mul_eq_zero.mp pzero).resolve_left nonzero
        simpa [headZero] using tailZeros

private theorem zero_of_rank {n : ℕ} (rows : List (Fin n → ℚ))
    (rank : fullRank n (rows.map List.ofFn) = true) (x : Fin n → ℚ)
    (kernel : ∀ r ∈ rows, r ⬝ᵥ x = 0) : x = 0 := by
  have zeros := fullRank_sound (List.ofFn x) (rows.map List.ofFn) (by simpa using rank)
    (by simp) (by
      intro r hr
      obtain ⟨s, hs, rfl⟩ := List.mem_map.mp hr
      exact (rowDot_ofFn s x).trans (kernel s hs))
  funext i
  exact zeros _ (List.mem_ofFn.mpr ⟨i, rfl⟩)

private def harmonicRows {e f v : ℕ} (C : Mat f e) (G : Mat e v) (M : Mat e e)
    (loopRow : Mat 1 e) : List (Fin e → ℚ) :=
  List.ofFn C ++ List.ofFn (Gᵀ * M) ++ [loopRow 0]

private theorem zero_of_harmonic_rank {e f v : ℕ} (C : Mat f e) (G : Mat e v)
    (M : Mat e e) (L : Mat 1 e)
    (rank : fullRank e ((harmonicRows C G M L).map List.ofFn) = true)
    (x : Fin e → ℚ) (curl : C *ᵥ x = 0) (gauss : (Gᵀ * M) *ᵥ x = 0)
    (period : (L *ᵥ x) 0 = 0) : x = 0 := by
  apply zero_of_rank _ rank
  intro r member
  simp only [harmonicRows, List.mem_append, List.mem_ofFn, List.mem_singleton] at member
  rcases member with (⟨i, rfl⟩ | ⟨j, rfl⟩) | rfl
  · exact congrFun curl i
  · exact congrFun gauss j
  · exact period

private theorem coarse_mass_rank :
    fullRank 16 ((List.ofFn coarseMass).map List.ofFn) = true := by
  rw [coarse_mass_entries]
  decide +kernel

private theorem coarse_harmonic_rank :
    fullRank 16 ((harmonicRows coarseCurl coarseGradient coarseMass period).map List.ofFn) = true := by
  rw [coarse_mass_entries]
  decide +kernel

private theorem fine_harmonic_rank :
    fullRank 18 ((harmonicRows fineCurl fineGradient fineMass finePeriod).map List.ofFn) = true := by
  rw [fine_mass_entries]
  decide +kernel

private theorem same_columns {e f v d : ℕ} (C : Mat f e) (G : Mat e v) (M : Mat e e)
    (L : Mat 1 e) (rank : fullRank e ((harmonicRows C G M L).map List.ofFn) = true)
    {X Y : Mat e d} (closed : C * X = C * Y)
    (gauss : (Gᵀ * M) * X = (Gᵀ * M) * Y) (period : L * X = L * Y) : X = Y := by
  ext i j
  have col : X.col j - Y.col j = 0 := by
    apply zero_of_harmonic_rank C G M L rank
    · rw [mulVec_sub, sub_eq_zero]
      exact congrArg (fun A => A.col j) closed
    · rw [mulVec_sub, sub_eq_zero]
      exact congrArg (fun A => A.col j) gauss
    · rw [mulVec_sub, Pi.sub_apply, sub_eq_zero]
      exact congrArg (fun A => A 0 j) period
  exact sub_eq_zero.mp (congrFun col i)

/-- The original mass projection fixes both submitted detail columns. -/
theorem projected_unique (Q : Mat 16 2) (mass : coarseMass * Q = injectᵀ * fineMass * detail) :
    Q = projected := by
  have same := mass.trans projected_residual.symm
  ext i j
  have kernel : coarseMass *ᵥ (Q.col j - projected.col j) = 0 := by
    rw [mulVec_sub, sub_eq_zero]
    exact congrArg (fun A => A.col j) same
  have zero := zero_of_rank _ coarse_mass_rank _ (by
    intro r hr
    obtain ⟨k, rfl⟩ := List.mem_ofFn.mp hr
    exact congrFun kernel k)
  exact sub_eq_zero.mp (congrFun zero i)

private theorem transpose_gauss {n v : ℕ} {G : Mat n v} {M : Mat n n} {H : Mat n 1}
    (symm : Mᵀ = M) (gauss : Hᵀ * M * G = 0) : Gᵀ * M * H = 0 := by
  simpa only [transpose_mul, transpose_transpose, symm, transpose_zero, Matrix.mul_assoc]
    using congrArg Matrix.transpose gauss

private theorem coarse_symm : coarseMassᵀ = coarseMass := by rw [coarse_mass_entries]; decide +kernel

private theorem fine_symm : fineMassᵀ = fineMass := by rw [fine_mass_entries]; decide +kernel

private theorem coarse_gauss : coarseGradientᵀ * coarseMass * coarseHarmonic = 0 :=
  transpose_gauss coarse_symm harmonic_representatives.2.2.1

private theorem fine_gauss : fineGradientᵀ * fineMass * fineHarmonic = 0 :=
  transpose_gauss fine_symm harmonic_representatives.2.2.2.2.2.2.1

/-- The coarse Rust directory has eight vertices. The assembled directory also
contains the prospective midpoint, with a zero column in its coarse gradient. -/
def registeredCoarseGradient : Mat 16 8 := of fun e v => coarseGradient e v.castSucc

theorem coarse_gauss_iff_registered {d : ℕ} (image : Mat 16 d) :
    coarseGradientᵀ * image = 0 ↔ registeredCoarseGradientᵀ * image = 0 := by
  constructor
  · intro checked
    ext i j
    exact congrArg (fun A => A i.castSucc j) checked
  · intro checked
    ext i j
    refine Fin.lastCases ?_ (fun v => ?_) i
    · have absent : ∀ e, coarseGradient e 8 = 0 := by decide +kernel
      simp [Matrix.mul_apply, transpose_apply, absent]
    · exact congrArg (fun A => A v j) checked

/-- Curl, Gauss and unit counterclockwise period fix the coarse representative. -/
theorem coarse_harmonic_unique (h : Mat 16 1) (closed : coarseCurl * h = 0)
    (gauss : coarseGradientᵀ * coarseMass * h = 0) (unit : period * h = 1) :
    h = coarseHarmonic :=
  same_columns _ _ _ _ coarse_harmonic_rank (closed.trans harmonic_representatives.1.symm)
    (gauss.trans coarse_gauss.symm) (unit.trans harmonic_representatives.2.1.symm)

/-- Curl, Gauss and unit counterclockwise period fix the fine representative. -/
theorem fine_harmonic_unique (h : Mat 18 1) (closed : fineCurl * h = 0)
    (gauss : fineGradientᵀ * fineMass * h = 0) (unit : finePeriod * h = 1) :
    h = fineHarmonic :=
  same_columns _ _ _ _ fine_harmonic_rank (closed.trans harmonic_representatives.2.2.2.2.1.symm)
    (gauss.trans fine_gauss.symm) (unit.trans harmonic_representatives.2.2.2.2.2.1.symm)

/-- The normalized mass pairing returned by harmonic admission on each mesh. -/
def normalizedRow {n : ℕ} (M : Mat n n) (h : Mat n 1) : Mat 1 n :=
  (squaredEnergy M (h.col 0))⁻¹ • (M * h)ᵀ

theorem normalizedRow_apply {n : ℕ} (M : Mat n n) (h : Mat n 1) (e : Fin n) :
    normalizedRow M h 0 e = (M *ᵥ h.col 0) e / (h.col 0 ⬝ᵥ (M *ᵥ h.col 0)) := by
  rw [div_eq_inv_mul]
  rfl

theorem coarse_harmonic_row (h : Mat 16 1) (closed : coarseCurl * h = 0)
    (gauss : coarseGradientᵀ * coarseMass * h = 0) (unit : period * h = 1) :
    normalizedRow coarseMass h = coarseAmplitude := by
  rw [coarse_harmonic_unique h closed gauss unit, normalizedRow, harmonic_representatives.2.2.2.1,
    transpose_mul, coarse_symm, coarse_amplitude_mass_row, smul_smul,
    inv_mul_cancel₀ (by decide +kernel), one_smul]

theorem fine_harmonic_row (h : Mat 18 1) (closed : fineCurl * h = 0)
    (gauss : fineGradientᵀ * fineMass * h = 0) (unit : finePeriod * h = 1) :
    normalizedRow fineMass h = fineAmplitude := by
  rw [fine_harmonic_unique h closed gauss unit, normalizedRow, harmonic_representatives.2.2.2.2.2.2.2,
    transpose_mul, fine_symm, fine_amplitude_mass_row, smul_smul,
    inv_mul_cancel₀ (by decide +kernel), one_smul]

private def canonicalColumns (row : Mat 1 2) : Mat 16 2 := projected + coarseHarmonic * row

private theorem writer_columns (row : Mat 1 2) :
    writer row = agglomerate + canonicalColumns row * extract := by
  simp only [writer, coarsen, canonicalColumns, Matrix.add_mul, add_assoc]

private theorem writer_details (row : Mat 1 2) : writer row * detail = canonicalColumns row := by
  rw [writer_columns, Matrix.add_mul, detail_coordinates.2.1, Matrix.mul_assoc,
    detail_coordinates.2.2.2.1, Matrix.mul_one, zero_add]

private theorem written_observation {row : Mat 1 2} {L : Mat 1 16} {Lf : Mat 1 18}
    (witness : L * writer row = Lf) : L * canonicalColumns row = Lf * detail := by
  rw [← writer_details, ← Matrix.mul_assoc, witness]

private theorem column_gates (row : Mat 1 2) (Q T : Mat 16 2)
    (projection : coarseMass * Q = injectᵀ * fineMass * detail)
    (closed : coarseCurl * T = 0) (gauss : (coarseGradientᵀ * coarseMass) * (T - Q) = 0) :
    coarseCurl * T = coarseCurl * canonicalColumns row ∧
      (coarseGradientᵀ * coarseMass) * T = (coarseGradientᵀ * coarseMass) * canonicalColumns row := by
  rw [projected_unique Q projection, Matrix.mul_sub, sub_eq_zero] at gauss
  constructor
  · rw [closed, canonicalColumns, Matrix.mul_add, ← Matrix.mul_assoc, harmonic_representatives.1,
      Matrix.zero_mul, projected_curl, add_zero]
  · rw [gauss, canonicalColumns, Matrix.mul_add, ← Matrix.mul_assoc, coarse_gauss, Matrix.zero_mul,
      add_zero]

/-- The admitted signed loop equations determine the full correction table and coarse return. -/
theorem loop_writer_unique (Q T : Mat 16 2)
    (projection : coarseMass * Q = injectᵀ * fineMass * detail)
    (closed : coarseCurl * T = 0) (gauss : (coarseGradientᵀ * coarseMass) * (T - Q) = 0)
    (obs : period * T = finePeriod * detail) :
    T = projected + coarseHarmonic * rawDetailRow ∧ agglomerate + T * extract = rawWriter := by
  obtain ⟨curlEq, gaussEq⟩ := column_gates rawDetailRow Q T projection closed gauss
  have T_eq := same_columns _ _ _ _ coarse_harmonic_rank curlEq gaussEq
    (obs.trans (written_observation raw_writer_period).symm)
  exact ⟨T_eq, by rw [T_eq, rawWriter, writer_columns]⟩

/-- The admitted harmonic equations determine the full correction table and coarse return. -/
theorem harmonic_writer_unique (Q T : Mat 16 2)
    (projection : coarseMass * Q = injectᵀ * fineMass * detail)
    (closed : coarseCurl * T = 0) (gauss : (coarseGradientᵀ * coarseMass) * (T - Q) = 0)
    (obs : coarseAmplitude * T = fineAmplitude * detail) :
    T = projected + coarseHarmonic * harmonicDetailRow ∧
      agglomerate + T * extract = harmonicWriter := by
  let Y := canonicalColumns harmonicDetailRow
  obtain ⟨curlEq, gaussEq⟩ := column_gates harmonicDetailRow Q T projection closed gauss
  have ampEq : coarseAmplitude * T = coarseAmplitude * Y :=
    obs.trans (written_observation harmonic_writer_amplitude).symm
  have periodEq : period * T = period * Y := by
    ext i j
    have curlZero : coarseCurl *ᵥ (T.col j - Y.col j) = 0 := by
      rw [mulVec_sub, sub_eq_zero]
      exact congrArg (fun A => A.col j) curlEq
    have amplitude := coarse_period_on_closed curlZero
    rw [mulVec_sub, mulVec_sub] at amplitude
    have ampCol : coarseAmplitude *ᵥ T.col j = coarseAmplitude *ᵥ Y.col j :=
      congrArg (fun A => A.col j) ampEq
    rw [ampCol, sub_self] at amplitude
    exact congrFun (sub_eq_zero.mp amplitude.symm) i
  have T_eq := same_columns _ _ _ _ coarse_harmonic_rank curlEq gaussEq periodEq
  exact ⟨T_eq, by rw [T_eq, harmonicWriter, writer_columns]⟩

/-- The symmetric two-detail slack in the original-mass admission check. -/
def submittedSlack (Q T : Mat 16 2) (ε : ℚ) : Mat 2 2 :=
  ε • (pullback detail fineMass - pullback Q coarseMass) - pullback (T - Q) coarseMass

private theorem schur_metric :
    pullback detail fineMass - pullback projected coarseMass = detailMetric := by
  rw [coarse_mass_entries, fine_mass_entries]
  decide +kernel

private theorem column_penalty (row : Mat 1 2) (d : Fin 2 → ℚ) :
    squaredEnergy (pullback (coarseHarmonic * row) coarseMass) d =
      coarseHarmonicEnergy * ((row *ᵥ d) 0) ^ 2 := by
  let t := (row *ᵥ d) 0
  have vector : coarseHarmonic *ᵥ (row *ᵥ d) = t • coarseHarmonic.col 0 := by
    funext e
    simp [mulVec, dotProduct, t, mul_comm]
  have scale : squaredEnergy coarseMass (t • coarseHarmonic.col 0) =
      t ^ 2 * squaredEnergy coarseMass (coarseHarmonic.col 0) := by
    simp only [squaredEnergy, mulVec_smul, smul_dotProduct, dotProduct_smul, smul_eq_mul]
    ring
  rw [squaredEnergy_pullback, ← mulVec_mulVec, vector, scale, harmonic_representatives.2.2.2.1]
  exact mul_comm _ _

private theorem excess_at_contact {row : Mat 1 2} {minimum ε : ℚ} {Q T : Mat 16 2}
    (projection : Q = projected) (columns : T = projected + coarseHarmonic * row)
    (slack : (submittedSlack Q T ε).PosSemidef) (d : Fin 2 → ℚ)
    (positive : 0 < squaredEnergy detailMetric d)
    (contact : coarseHarmonicEnergy * ((row *ᵥ d) 0) ^ 2 =
      minimum * squaredEnergy detailMetric d) : minimum ≤ ε := by
  have bound : 0 ≤ squaredEnergy (submittedSlack Q T ε) d := by
    simpa only [squaredEnergy, star_trivial] using slack.dotProduct_mulVec_nonneg d
  rw [submittedSlack, projection, columns, add_sub_cancel_left, schur_metric] at bound
  have expansion : squaredEnergy (ε • detailMetric - pullback (coarseHarmonic * row) coarseMass) d =
      ε * squaredEnergy detailMetric d - squaredEnergy (pullback (coarseHarmonic * row) coarseMass) d := by
    simp only [squaredEnergy, sub_mulVec, smul_mulVec, dotProduct_sub, dotProduct_smul, smul_eq_mul]
  rw [expansion, column_penalty, contact, sub_nonneg] at bound
  exact (mul_le_mul_iff_left₀ positive).mp bound

/-- The signed-loop return needs at least its assembled excess on detail `(13, 7)`. -/
theorem loop_excess_le (Q T : Mat 16 2) (ε : ℚ)
    (projection : coarseMass * Q = injectᵀ * fineMass * detail)
    (closed : coarseCurl * T = 0) (gauss : (coarseGradientᵀ * coarseMass) * (T - Q) = 0)
    (obs : period * T = finePeriod * detail) (slack : (submittedSlack Q T ε).PosSemidef) :
    rawExcess ≤ ε :=
  excess_at_contact (projected_unique Q projection) (loop_writer_unique Q T projection closed gauss obs).1
    slack ![13, 7] (by decide +kernel) (by decide +kernel)

/-- The harmonic-amplitude return needs at least its assembled excess on detail `(1, 1)`. -/
theorem harmonic_excess_le (Q T : Mat 16 2) (ε : ℚ)
    (projection : coarseMass * Q = injectᵀ * fineMass * detail)
    (closed : coarseCurl * T = 0) (gauss : (coarseGradientᵀ * coarseMass) * (T - Q) = 0)
    (obs : coarseAmplitude * T = fineAmplitude * detail) (slack : (submittedSlack Q T ε).PosSemidef) :
    harmonicExcess ≤ ε :=
  excess_at_contact (projected_unique Q projection) (harmonic_writer_unique Q T projection closed gauss obs).1
    slack ![1, 1] (by decide +kernel) (by decide +kernel)

private def injectState (u : State 16 8) : State 18 9 :=
  ⟨inject *ᵥ u.electric, injectFlux *ᵥ u.magnetic⟩

private theorem zero_step (u : State 18 9) : VacuumMidpoint 0 u u := by simp [VacuumMidpoint]

-- On an isometric, exactly reproduced input the bound reads E ≤ (1 + rawExcess) E.
-- The zero-duration midpoint specializes the assembled inequality to a static write.
private theorem coarse_energy_nonnegative (u : State 16 8) : 0 ≤ coarseSquaredEnergy u := by
  have reproduces : applyWriter rawDetailRow (injectState u) = u := by
    cases u
    simp [applyWriter, injectState, mulVec_mulVec, writer_reproduces, magnetic_assembly.2.1]
  have isometry : fineSquaredEnergy (injectState u) = coarseSquaredEnergy u := by
    simp only [fineSquaredEnergy, coarseSquaredEnergy, injectState, ← squaredEnergy_pullback,
      injection_isometry, magnetic_assembly.1]
  have bound := (vacuum_time_edge_gains (zero_step (injectState u))).1
  rw [reproduces, isometry, add_mul, one_mul, le_add_iff_nonneg_right] at bound
  exact nonneg_of_mul_nonneg_right bound (by decide +kernel)

theorem fine_energy_nonnegative (u : State 18 9) : 0 ≤ fineSquaredEnergy u := by
  have bound := (vacuum_time_edge_gains (zero_step u)).1
  exact nonneg_of_mul_nonneg_right ((coarse_energy_nonnegative _).trans bound) (by decide +kernel)

/-- The mass, curl, Gauss and two-detail budget equations shared by the two returns. -/
structure ColumnChecks (Q T : Mat 16 2) (ε : ℚ) : Prop where
  projection : coarseMass * Q = injectᵀ * fineMass * detail
  closed : coarseCurl * T = 0
  gauss : (coarseGradientᵀ * coarseMass) * (T - Q) = 0
  slack : (submittedSlack Q T ε).PosSemidef

/-- Apply the submitted correction to the two details and sum the oriented child fluxes. -/
def applyColumns (T : Mat 16 2) (u : State 18 9) : State 16 8 :=
  ⟨(agglomerate + T * extract) *ᵥ u.electric, sumFlux *ᵥ u.magnetic⟩

/-- Physical conclusions common to the two admitted observation rows. -/
structure ReturnLaws (before after : State 18 9) (out : State 16 8) (ε : ℚ) : Prop where
  midpointEnergy : fineSquaredEnergy after = fineSquaredEnergy before
  curl : coarseCurl *ᵥ out.electric = sumFlux *ᵥ (fineCurl *ᵥ after.electric)
  flux : out.magnetic = sumFlux *ᵥ after.magnetic
  arrivalGauss : (coarseGradientᵀ * coarseMass) *ᵥ out.electric =
    ((fineGradient * nodalInjection)ᵀ * fineMass) *ᵥ after.electric
  incomingGauss : (coarseGradientᵀ * coarseMass) *ᵥ out.electric =
    ((fineGradient * nodalInjection)ᵀ * fineMass) *ᵥ before.electric
  gain : coarseSquaredEnergy out ≤ (1 + ε) * fineSquaredEnergy before

private theorem return_laws {row : Mat 1 2} {h ε minimum : ℚ} {before after : State 18 9}
    (step : VacuumMidpoint h before after) (budget : minimum ≤ ε)
    (bound : coarseSquaredEnergy (applyWriter row after) ≤ (1 + minimum) * fineSquaredEnergy before) :
    ReturnLaws before after (applyWriter row after) ε := by
  obtain ⟨curl, flux, gauss⟩ := writer_observations row after
  exact ⟨vacuum_midpoint_energy step, curl, flux, gauss, writer_time_gauss row step,
    bound.trans (mul_le_mul_of_nonneg_right (add_le_add le_rfl budget) (fine_energy_nonnegative before))⟩

/-- A literal loop return preserves the evolved fine circulation through coarsening. -/
theorem loop_time_edge {Q T : Mat 16 2} {ε h : ℚ} {before after : State 18 9}
    (checks : ColumnChecks Q T ε) (obs : period * T = finePeriod * detail)
    (step : VacuumMidpoint h before after) :
    ReturnLaws before after (applyColumns T after) ε ∧
      period *ᵥ (applyColumns T after).electric = finePeriod *ᵥ after.electric := by
  have writerEq := (loop_writer_unique Q T checks.projection checks.closed checks.gauss obs).2
  have written : applyColumns T after = applyWriter rawDetailRow after := by
    simp only [applyColumns, writerEq, applyWriter, rawWriter]
  rw [written]
  refine ⟨return_laws step (loop_excess_le Q T ε checks.projection checks.closed checks.gauss obs
    checks.slack) (vacuum_time_edge_gains step).1, ?_⟩
  change period *ᵥ (rawWriter *ᵥ after.electric) = _
  rw [mulVec_mulVec, raw_writer_period]

/-- A harmonic return preserves the mass-normalized amplitude across both stages. -/
theorem harmonic_time_edge {Q T : Mat 16 2} {ε h : ℚ} {before after : State 18 9}
    (checks : ColumnChecks Q T ε) (obs : coarseAmplitude * T = fineAmplitude * detail)
    (step : VacuumMidpoint h before after) :
    ReturnLaws before after (applyColumns T after) ε ∧
      coarseAmplitude *ᵥ (applyColumns T after).electric = fineAmplitude *ᵥ after.electric ∧
      fineAmplitude *ᵥ after.electric = fineAmplitude *ᵥ before.electric := by
  have writerEq := (harmonic_writer_unique Q T checks.projection checks.closed checks.gauss obs).2
  have written : applyColumns T after = applyWriter harmonicDetailRow after := by
    simp only [applyColumns, writerEq, applyWriter, harmonicWriter]
  rw [written]
  refine ⟨return_laws step (harmonic_excess_le Q T ε checks.projection checks.closed checks.gauss obs
    checks.slack) (vacuum_time_edge_gains step).2, ?_, vacuum_midpoint_amplitude step⟩
  change coarseAmplitude *ᵥ (harmonicWriter *ᵥ after.electric) = _
  rw [mulVec_mulVec, harmonic_writer_amplitude]

end Max.RemeshingWhitneyAnnulusUniqueness

/-- info: 'Max.RemeshingWhitneyAnnulusUniqueness.projected_unique' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.RemeshingWhitneyAnnulusUniqueness.projected_unique

/-- info: 'Max.RemeshingWhitneyAnnulusUniqueness.coarse_harmonic_unique' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.RemeshingWhitneyAnnulusUniqueness.coarse_harmonic_unique

/-- info: 'Max.RemeshingWhitneyAnnulusUniqueness.fine_harmonic_unique' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.RemeshingWhitneyAnnulusUniqueness.fine_harmonic_unique

/-- info: 'Max.RemeshingWhitneyAnnulusUniqueness.coarse_harmonic_row' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.RemeshingWhitneyAnnulusUniqueness.coarse_harmonic_row

/-- info: 'Max.RemeshingWhitneyAnnulusUniqueness.fine_harmonic_row' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.RemeshingWhitneyAnnulusUniqueness.fine_harmonic_row

/-- info: 'Max.RemeshingWhitneyAnnulusUniqueness.loop_writer_unique' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.RemeshingWhitneyAnnulusUniqueness.loop_writer_unique

/-- info: 'Max.RemeshingWhitneyAnnulusUniqueness.harmonic_writer_unique' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.RemeshingWhitneyAnnulusUniqueness.harmonic_writer_unique

/-- info: 'Max.RemeshingWhitneyAnnulusUniqueness.loop_excess_le' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.RemeshingWhitneyAnnulusUniqueness.loop_excess_le

/-- info: 'Max.RemeshingWhitneyAnnulusUniqueness.harmonic_excess_le' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.RemeshingWhitneyAnnulusUniqueness.harmonic_excess_le

/-- info: 'Max.RemeshingWhitneyAnnulusUniqueness.fine_energy_nonnegative' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.RemeshingWhitneyAnnulusUniqueness.fine_energy_nonnegative

/-- info: 'Max.RemeshingWhitneyAnnulusUniqueness.loop_time_edge' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.RemeshingWhitneyAnnulusUniqueness.loop_time_edge

/-- info: 'Max.RemeshingWhitneyAnnulusUniqueness.harmonic_time_edge' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.RemeshingWhitneyAnnulusUniqueness.harmonic_time_edge

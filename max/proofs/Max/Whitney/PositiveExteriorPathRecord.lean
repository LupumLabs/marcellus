import Max.Whitney.PositiveExteriorPathTail

/-! One physical prefix record for completions of different ambient lengths. -/

namespace Max.PositiveExteriorPath

set_option autoImplicit false
noncomputable section

/-- The edge and weak words specify complete retained rows. The last switch specifies the
physical active column reached through the halo. -/
structure PrefixRecord (h : ℕ) where
  swapped : Fin (h + 1) → Bool
  edge : Fin h → ℝ
  weak : Fin h → ℝ

namespace PrefixRecord

variable {h n : ℕ} [NeZero n]

/-- Physical column or row embedding by vertex and original port name. -/
def includePrefix {k : ℕ} (enough : k ≤ n) : Coord k ↪ Coord n where
  toFun i := (Fin.castLE enough i.1, i.2)
  inj' := fun _ _ eq => Prod.ext (Fin.ext (congrArg (fun i : Coord n => i.1.val) eq))
    (congrArg (fun i : Coord n => i.2) eq)

/-- The whole observed prefix, including unused dummy and weak rows. -/
def observation (proper : h < n) : State n →ₗ[ℝ] State h :=
  LinearMap.funLeft ℝ ℝ (includePrefix (Nat.le_of_lt proper))

/-- State coverage extends through the halo vertex. -/
def halo (proper : h < n) : State n →ₗ[ℝ] State (h + 1) :=
  LinearMap.funLeft ℝ ℝ (includePrefix proper)

structure Fits (R : PrefixRecord h) (F : Path n) (proper : h < n) : Prop where
  switches : ∀ i : Fin (h + 1), R.swapped i = F.swapped (Fin.castLE proper i)
  edges : ∀ i : Fin h, R.edge i = coeff F i.val
  weakWords : ∀ i : Fin h, R.weak i = F.weak (Fin.castLE (Nat.le_of_lt proper) i)

omit [NeZero n] in
def physical (R : PrefixRecord h) (j : Fin (h + 1)) (p : Port) : Port :=
  if R.swapped j then exchange p else p

theorem physical_eq (R : PrefixRecord h) (F : Path n) (proper : h < n)
    (agree : R.Fits F proper) (j : Fin (h + 1)) (p : Port) :
    R.physical j p = port F (Fin.castLE proper j) p := by
  simp [physical, port, agree.switches j]

omit [NeZero n] in
def localDefect (R : PrefixRecord h) : State (h + 1) →ₗ[ℝ] State h :=
  LinearMap.pi fun i => match R.physical i.1.castSucc i.2 with
    | .a => LinearMap.proj (i.1.castSucc, R.physical i.1.castSucc .a) -
        R.edge i.1 • LinearMap.proj (i.1.succ, R.physical i.1.succ .a)
    | .b => LinearMap.proj (i.1.castSucc, .b)
    | .c => R.weak i.1 • LinearMap.proj (i.1.castSucc, R.physical i.1.castSucc .c)

/-- Complete retained rows agree on the full original state, including zero columns
outside the halo. -/
theorem defect_matches (R : PrefixRecord h) (F : Path n) (proper : h < n)
    (agree : R.Fits F proper) :
    (observation proper).comp (defect F) = R.localDefect.comp (halo proper) := by
  apply LinearMap.ext
  intro x
  funext ⟨i, p⟩
  let j : Fin n := Fin.castLE (Nat.le_of_lt proper) i
  have same : Fin.castLE proper i.castSucc = j := Fin.ext rfl
  have nextInside : i.val + 1 < n := by omega
  have next : Fin.castLE proper i.succ = (⟨i.val + 1, nextInside⟩ : Fin n) := Fin.ext rfl
  have here (p : Port) : R.physical i.castSucc p = port F j p := by
    rw [physical_eq R F proper agree, same]
  have there (p : Port) :
      R.physical i.succ p = port F ⟨i.val + 1, nextInside⟩ p := by
    rw [physical_eq R F proper agree, next]
  change defect F x (j, p) = R.localDefect (halo proper x) (i, p)
  simp only [defect, LinearMap.pi_apply, localDefect, here, agree.weakWords]
  cases hp : port F j p <;>
    simp [halo, LinearMap.funLeft, includePrefix, j, there, reader, nextInside, next, agree.edges i]

omit [NeZero n] in
def coefficient (R : PrefixRecord h) (j : ℕ) : ℝ :=
  if hj : j < h then R.edge ⟨j, hj⟩ else 0

omit [NeZero n] in
def activeReader (R : PrefixRecord h) (j : ℕ) : State h →ₗ[ℝ] ℝ :=
  if hj : j < h then LinearMap.proj (⟨j, hj⟩, R.physical (⟨j, hj⟩ : Fin h).castSucc .a) else 0

omit [NeZero n] in
/-- All weights are determined by the finite record before choosing a completion. -/
def localFactor (R : PrefixRecord h) : State h →ₗ[ℝ] ℝ :=
  (1 / 2 : ℝ) • ∑ j ∈ Finset.range h,
    (∏ k ∈ Finset.range j, R.coefficient k) • R.activeReader j

theorem factor_matches (R : PrefixRecord h) (F : Path n) (proper : h < n)
    (agree : R.Fits F proper) :
    R.localFactor.comp (observation proper) = factor F h := by
  apply LinearMap.ext
  intro r
  simp only [localFactor, LinearMap.comp_apply, LinearMap.smul_apply, smul_eq_mul,
    LinearMap.sum_apply, factor_apply]
  congr 1
  apply Finset.sum_congr rfl
  intro j hj
  have jh := Finset.mem_range.mp hj
  have jn : j < n := jh.trans proper
  have weights : (∏ k ∈ Finset.range j, R.coefficient k) = alpha F j := by
    apply Finset.prod_congr rfl
    intro k hk
    have kh := (Finset.mem_range.mp hk).trans jh
    simpa [coefficient, kh] using agree.edges ⟨k, kh⟩
  rw [weights]
  congr 1
  have names := physical_eq R F proper agree (⟨j, jh⟩ : Fin h).castSucc .a
  have indexEq : Fin.castLE proper (⟨j, jh⟩ : Fin h).castSucc = (⟨j, jn⟩ : Fin n) :=
    Fin.ext rfl
  rw [indexEq] at names
  simp [activeReader, jh, observation, LinearMap.funLeft, includePrefix,
    show read F r j .a = r (⟨j, jn⟩, port F ⟨j, jn⟩ .a) from read_fin F r ⟨j, jn⟩ .a]
  exact congrArg (fun p => r (⟨j, jn⟩, p)) names

/-- Equal recorded original residual observations give equal predictions across layouts. -/
theorem same_prediction {m : ℕ} [NeZero m] (R : PrefixRecord h)
    (F : Path n) (G : Path m) (pF : h < n) (pG : h < m)
    (f : R.Fits F pF) (g : R.Fits G pG) (x : State n) (y : State m)
    (observed : observation pF x = observation pG y) :
    factor F h x = factor G h y := by
  rw [← factor_matches R F pF f, ← factor_matches R G pG g]
  exact congrArg R.localFactor observed

/-- The model evidence can change while the factor and gain remain fixed by the record. -/
theorem common_tail (R : PrefixRecord h) (F : Path n) (proper : h < n) (agree : R.Fits F proper) :
    LocalResidualTarget.HasTail PassiveExteriorFamily.euclidean PassiveExteriorFamily.scalarMetric
      (defect F) target (mask h) (R.localFactor.comp (observation proper)) ((1 / 4 : ℝ)^h / 3) := by
  rw [factor_matches R F proper agree]
  exact tail_of_gain_le F h (tailGain_bound F h)

end PrefixRecord
end
end Max.PositiveExteriorPath

/-- info: 'Max.PositiveExteriorPath.PrefixRecord.defect_matches' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.PositiveExteriorPath.PrefixRecord.defect_matches

/-- info: 'Max.PositiveExteriorPath.PrefixRecord.common_tail' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.PositiveExteriorPath.PrefixRecord.common_tail

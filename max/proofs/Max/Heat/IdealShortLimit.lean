import Max.Heat.SteadyResistanceUpdate
import Mathlib.LinearAlgebra.Dual.Lemmas

/-! A zero resistance can leave a balanced current direction undetermined.
The same direction detects an incompatible drive when it does nonzero work. -/

namespace Max.IdealShortLimit

open CurrentCertificate (Circuit finiteSum)
open SteadyDriveResponse (Balanced driveWork)
open SteadyResistanceUpdate (resistance withResistance resistance_pos
  resistance_withResistance weightedInner_replay_of_balanced)
open scoped BigOperators

set_option autoImplicit false

variable {cells electrodes faces : Nat}

/-- Outside the declared short set, the original resistances remain physical. -/
def idealResistance (c : Circuit cells electrodes faces) (shorted : Finset (Fin faces))
    (f : Fin faces) : ℚ :=
  if f ∈ shorted then 0 else resistance c f

structure Regularization {faces : Nat} (shorted : Finset (Fin faces)) where
  shortResistance : {f : Fin faces // f ∈ shorted} → ℚ
  positive : ∀ f, 0 < shortResistance f

def Regularization.added {shorted : Finset (Fin faces)} (s : Regularization shorted)
    (f : Fin faces) : ℚ :=
  if h : f ∈ shorted then s.shortResistance ⟨f, h⟩ else 0

theorem Regularization.added_nonneg {shorted : Finset (Fin faces)} (s : Regularization shorted)
    (f : Fin faces) : 0 ≤ s.added f := by
  unfold added
  split
  · exact (s.positive _).le
  · exact le_rfl

def Regularization.circuit {shorted : Finset (Fin faces)} (s : Regularization shorted)
    (c : Circuit cells electrodes faces) : Circuit cells electrodes faces :=
  withResistance c (idealResistance c shorted + s.added) (fun f => by
    by_cases h : f ∈ shorted
    · simpa [idealResistance, added, h] using s.positive ⟨f, h⟩
    · simpa [idealResistance, added, h] using resistance_pos c f)

theorem Regularization.circuit_resistance {shorted : Finset (Fin faces)} (s : Regularization shorted)
    (c : Circuit cells electrodes faces) (f : Fin faces) :
    resistance (s.circuit c) f = idealResistance c shorted f + s.added f := by
  rw [circuit, resistance_withResistance, Pi.add_apply]

def resistancePair (w i j : Fin faces → ℚ) : ℚ :=
  ∑ f, w f * i f * j f

def resistanceEnergy (w i : Fin faces → ℚ) : ℚ :=
  ∑ f, w f * (i f) ^ 2

private theorem resistancePair_comm (w i j : Fin faces → ℚ) :
    resistancePair w i j = resistancePair w j i := by
  apply Finset.sum_congr rfl
  intro f _
  ring

private theorem resistancePair_add_left (w i j k : Fin faces → ℚ) :
    resistancePair w (i + j) k = resistancePair w i k + resistancePair w j k := by
  simp [resistancePair, Pi.add_apply, mul_add, add_mul, Finset.sum_add_distrib]

private theorem finiteSum_eq_sum {n : Nat} (f : Fin n → ℚ) :
    finiteSum f = ∑ i, f i := List.sum_ofFn

theorem resistanceEnergy_nonneg {w : Fin faces → ℚ} (hw : ∀ f, 0 ≤ w f)
    (i : Fin faces → ℚ) : 0 ≤ resistanceEnergy w i :=
  Finset.sum_nonneg (fun f _ => mul_nonneg (hw f) (sq_nonneg _))

private theorem idealResistance_nonneg (c : Circuit cells electrodes faces)
    (shorted : Finset (Fin faces)) (f : Fin faces) : 0 ≤ idealResistance c shorted f := by
  unfold idealResistance
  split
  · exact le_rfl
  · exact (resistance_pos c f).le

structure ShortDirection (c : Circuit cells electrodes faces) (shorted : Finset (Fin faces))
    (j : Fin faces → ℚ) : Prop where
  balanced : Balanced c j
  zeroOutside : ∀ f ∉ shorted, j f = 0

private theorem ShortDirection.idealPair_eq_zero {c : Circuit cells electrodes faces}
    {shorted : Finset (Fin faces)} {j : Fin faces → ℚ}
    (hj : ShortDirection c shorted j) (i : Fin faces → ℚ) :
    resistancePair (idealResistance c shorted) i j = 0 := by
  apply Finset.sum_eq_zero
  intro f _
  by_cases h : f ∈ shorted
  · simp [idealResistance, h]
  · simp [hj.zeroOutside f h]

/-- The ideal constitutive law tested on the balanced currents of the original circuit. -/
structure IdealSteady (c : Circuit cells electrodes faces) (shorted : Finset (Fin faces))
    (i : Fin faces → ℚ) : Prop where
  feasible : c.Feasible i
  work : ∀ j, Balanced c j →
    resistancePair (idealResistance c shorted) i j = driveWork c.offset j

def Compatible (c : Circuit cells electrodes faces) (shorted : Finset (Fin faces)) : Prop :=
  ∀ j, ShortDirection c shorted j → driveWork c.offset j = 0

theorem IdealSteady.compatible {c : Circuit cells electrodes faces}
    {shorted : Finset (Fin faces)} {i : Fin faces → ℚ}
    (hi : IdealSteady c shorted i) : Compatible c shorted :=
  fun j hj => (hi.work j hj.balanced).symm.trans (hj.idealPair_eq_zero i)

private theorem balanced_sub {c : Circuit cells electrodes faces} {i j : Fin faces → ℚ}
    (hi : c.Feasible i) (hj : c.Feasible j) : Balanced c (i - j) := by
  intro v
  rw [c.outflow_sub_current, Pi.sub_apply, hi v, hj v, sub_self]

private theorem zeroOutside_of_zeroEnergy {c : Circuit cells electrodes faces}
    {shorted : Finset (Fin faces)} {j : Fin faces → ℚ}
    (h : resistanceEnergy (idealResistance c shorted) j = 0) :
    ∀ f ∉ shorted, j f = 0 := by
  intro f hf
  have hTerms := (Finset.sum_eq_zero_iff_of_nonneg (fun e (_ : e ∈ Finset.univ) =>
    mul_nonneg (idealResistance_nonneg c shorted e) (sq_nonneg (j e)))).mp h
  have hTerm : resistance c f * (j f) ^ 2 = 0 := by
    simpa [idealResistance, hf] using hTerms f (Finset.mem_univ f)
  exact sq_eq_zero_iff.mp ((mul_eq_zero.mp hTerm).resolve_left (resistance_pos c f).ne')

/-- The undetermined ideal currents are confined to balanced directions on the short set. -/
theorem IdealSteady.sub_shortDirection {c : Circuit cells electrodes faces}
    {shorted : Finset (Fin faces)} {i j : Fin faces → ℚ}
    (hi : IdealSteady c shorted i) (hj : IdealSteady c shorted j) :
    ShortDirection c shorted (i - j) := by
  have hBalanced := balanced_sub hi.feasible hj.feasible
  refine ⟨hBalanced, zeroOutside_of_zeroEnergy (c := c) ?_⟩
  have hPair := sub_eq_zero.mpr ((hi.work _ hBalanced).trans (hj.work _ hBalanced).symm)
  convert hPair using 1
  simp only [resistanceEnergy, resistancePair, ← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro f _
  simp only [Pi.sub_apply]
  ring

private def incidenceMap (c : Circuit cells electrodes faces) :
    (Fin faces → ℚ) →ₗ[ℚ] (Fin cells → ℚ) :=
  (Matrix.of c.incidence).mulVecLin

private theorem incidenceMap_apply (c : Circuit cells electrodes faces) (i : Fin faces → ℚ) :
    incidenceMap c i = c.outflow i := by
  funext v
  simp [incidenceMap, Circuit.outflow, finiteSum_eq_sum, Matrix.mulVec, dotProduct]

private def balanceSpace (c : Circuit cells electrodes faces) : Submodule ℚ (Fin faces → ℚ) :=
  (incidenceMap c).ker

private theorem mem_balanceSpace {c : Circuit cells electrodes faces} {j : Fin faces → ℚ} :
    j ∈ balanceSpace c ↔ Balanced c j := by
  rw [balanceSpace, LinearMap.mem_ker, incidenceMap_apply]
  exact ⟨fun h v => congrFun h v, fun h => funext h⟩

private theorem feasible_add_balanced {c : Circuit cells electrodes faces} {i j : Fin faces → ℚ}
    (hi : c.Feasible i) (hj : Balanced c j) : c.Feasible (i + j) := by
  intro v
  have hOut := congrFun ((incidenceMap c).map_add i j) v
  simpa [incidenceMap_apply, Pi.add_apply, hi v, hj v] using hOut

/-- Any balanced short direction can be added while retaining the same physical equations. -/
theorem IdealSteady.add_shortDirection {c : Circuit cells electrodes faces}
    {shorted : Finset (Fin faces)} {i j : Fin faces → ℚ}
    (hi : IdealSteady c shorted i) (hj : ShortDirection c shorted j) :
    IdealSteady c shorted (i + j) where
  feasible := feasible_add_balanced hi.feasible hj.balanced
  work k hk := by
    rw [resistancePair_add_left, resistancePair_comm _ j k, hj.idealPair_eq_zero,
      add_zero, hi.work k hk]

/-- When an ideal steady current exists, a linear readout is unique exactly when
it vanishes on every short direction. -/
theorem target_unique_iff {c : Circuit cells electrodes faces} {shorted : Finset (Fin faces)}
    {base : Fin faces → ℚ} (hBase : IdealSteady c shorted base)
    (target : (Fin faces → ℚ) →ₗ[ℚ] ℚ) :
    (∀ i, IdealSteady c shorted i → target i = target base) ↔
      ∀ j, ShortDirection c shorted j → target j = 0 := by
  constructor
  · intro h j hj
    have hRead := h _ (hBase.add_shortDirection hj)
    rw [map_add] at hRead
    linarith
  · intro h i hi
    exact sub_eq_zero.mp ((map_sub target i base).symm.trans (h _ (hi.sub_shortDirection hBase)))

private def pairRow (w i : Fin faces → ℚ) : Module.Dual ℚ (Fin faces → ℚ) :=
  ∑ f, (w f * i f) • LinearMap.proj f

private theorem pairRow_apply (w i j : Fin faces → ℚ) :
    pairRow w i j = resistancePair w i j := by
  simp [pairRow, resistancePair]

private theorem dual_apply_eq_sum {n : Nat} (p : Module.Dual ℚ (Fin n → ℚ)) (x : Fin n → ℚ) :
    p x = ∑ v, p (Pi.single v 1) * x v := by
  have hDecompose : (∑ v, x v • Pi.single v (1 : ℚ)) = x := by
    funext v
    simp [Finset.sum_apply, Pi.single_apply, mul_ite]
  calc
    _ = p (∑ v, x v • Pi.single v (1 : ℚ)) := congrArg p hDecompose.symm
    _ = _ := by simp [map_sum, mul_comm]

/-- An ideal current can be replayed by checking the original cell and face equations. -/
theorem idealSteady_iff_replay {c : Circuit cells electrodes faces}
    {shorted : Finset (Fin faces)} {i : Fin faces → ℚ} :
    IdealSteady c shorted i ↔ c.Feasible i ∧ ∃ p : Fin cells → ℚ,
      ∀ f, idealResistance c shorted f * i f = c.gradient p f + c.offset f := by
  constructor
  · intro hi
    let drop : Fin faces → ℚ := fun f => idealResistance c shorted f * i f - c.offset f
    let residual := pairRow 1 drop
    have hResidual (j : Fin faces → ℚ) :
        residual j = resistancePair (idealResistance c shorted) i j - driveWork c.offset j := by
      simp [residual, pairRow_apply, resistancePair, driveWork, drop, finiteSum_eq_sum,
        sub_mul, Finset.sum_sub_distrib]
    have hRange : residual ∈ (incidenceMap c).dualMap.range := by
      rw [LinearMap.range_dualMap_eq_dualAnnihilator_ker, Submodule.mem_dualAnnihilator]
      intro j hKernel
      have hBalanced : Balanced c j := mem_balanceSpace.mp hKernel
      rw [hResidual, hi.work j hBalanced, sub_self]
    obtain ⟨dual, hDual⟩ := hRange
    let p : Fin cells → ℚ := fun v => dual (Pi.single v 1)
    refine ⟨hi.feasible, p, ?_⟩
    intro f
    have hCoordinate : drop f = c.gradient p f := by
      calc
        _ = residual (Pi.single f 1) := by
          simp [residual, pairRow_apply, resistancePair, Pi.single_apply, mul_ite, eq_comm]
        _ = dual (incidenceMap c (Pi.single f 1)) :=
          (LinearMap.congr_fun hDual (Pi.single f 1)).symm
        _ = _ := by
          rw [dual_apply_eq_sum, c.gradient_eq_incidence_sum, finiteSum_eq_sum]
          apply Finset.sum_congr rfl
          intro v _
          simp [p, incidenceMap_apply, Circuit.outflow, finiteSum_eq_sum,
            Pi.single_apply, mul_ite, eq_comm]
    exact sub_eq_iff_eq_add.mp hCoordinate
  · rintro ⟨hFeasible, p, hp⟩
    refine ⟨hFeasible, ?_⟩
    intro j hj
    have hGreen : finiteSum (fun f => c.gradient p f * j f) = 0 := by
      have hRows (v : Fin cells) : c.outflow j v = 0 := hj v
      rw [c.green p j]
      simp [finiteSum_eq_sum, hRows]
    simp only [resistancePair, hp, add_mul, Finset.sum_add_distrib, driveWork, finiteSum_eq_sum]
    rw [finiteSum_eq_sum] at hGreen
    rw [hGreen, zero_add]

private def balancedForm (c : Circuit cells electrodes faces) (w : Fin faces → ℚ) :
    balanceSpace c →ₗ[ℚ] Module.Dual ℚ (balanceSpace c) where
  toFun u := (pairRow w u.val).comp (balanceSpace c).subtype
  map_add' u v := by
    ext j
    simp only [LinearMap.comp_apply, Submodule.subtype_apply, pairRow_apply,
      Submodule.coe_add, resistancePair_add_left, LinearMap.add_apply]
  map_smul' a u := by
    ext j
    simp only [LinearMap.comp_apply, Submodule.subtype_apply, pairRow_apply, resistancePair,
      Submodule.coe_smul, Pi.smul_apply, smul_eq_mul, LinearMap.smul_apply, RingHom.id_apply,
      Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro f _
    ring

private theorem balancedForm_apply (c : Circuit cells electrodes faces) (w : Fin faces → ℚ)
    (u v : balanceSpace c) : balancedForm c w u v = resistancePair w u.val v.val :=
  pairRow_apply _ _ _

/-- Given feasible ports, the ideal current exists exactly when short directions do zero work. -/
theorem exists_idealSteady_iff {c : Circuit cells electrodes faces} {shorted : Finset (Fin faces)}
    {base : Fin faces → ℚ} (hBase : c.Feasible base) :
    (∃ i, IdealSteady c shorted i) ↔ Compatible c shorted := by
  constructor
  · rintro ⟨i, hi⟩
    exact hi.compatible
  · intro compatible
    let w := idealResistance c shorted
    let form := balancedForm c w
    let load := (pairRow 1 c.offset - pairRow w base).comp (balanceSpace c).subtype
    have load_apply (v : balanceSpace c) :
        load v = driveWork c.offset v.val - resistancePair w base v.val := by
      simp [load, pairRow_apply, resistancePair, driveWork, finiteSum_eq_sum]
    have loadInRange : load ∈ form.dualMap.range := by
      rw [LinearMap.range_dualMap_eq_dualAnnihilator_ker, Submodule.mem_dualAnnihilator]
      intro v hv
      have hSelf := LinearMap.congr_fun (LinearMap.mem_ker.mp hv) v
      have hZero : resistanceEnergy w v.val = 0 := by
        simpa [form, balancedForm_apply, resistancePair, resistanceEnergy, pow_two, mul_assoc]
          using hSelf
      have direction : ShortDirection c shorted v.val :=
        ⟨mem_balanceSpace.mp v.property, zeroOutside_of_zeroEnergy (c := c) hZero⟩
      rw [load_apply, compatible _ direction, direction.idealPair_eq_zero base, sub_self]
    obtain ⟨functional, hFunctional⟩ := loadInRange
    let correction := (Module.evalEquiv ℚ (balanceSpace c)).symm functional
    have hCorrection (v : balanceSpace c) : resistancePair w correction.val v.val = load v := by
      calc
        _ = form v correction := by
          rw [balancedForm_apply]
          exact resistancePair_comm _ _ _
        _ = functional (form v) := Module.apply_evalEquiv_symm_apply ℚ (balanceSpace c) _ _
        _ = _ := LinearMap.congr_fun hFunctional v
    refine ⟨base + correction.val, ⟨feasible_add_balanced hBase (mem_balanceSpace.mp correction.property),
      ?_⟩⟩
    intro j hj
    let v : balanceSpace c := ⟨j, mem_balanceSpace.mpr hj⟩
    have hWork := (hCorrection v).trans (load_apply v)
    change resistancePair w correction.val j = driveWork c.offset j - resistancePair w base j at hWork
    change resistancePair w (base + correction.val) j = _
    rw [resistancePair_add_left, hWork]
    ring

private theorem Regularization.pair_eq_weightedInner {shorted : Finset (Fin faces)}
    (s : Regularization shorted) (c : Circuit cells electrodes faces) (i j : Fin faces → ℚ) :
    resistancePair (idealResistance c shorted + s.added) i j = (s.circuit c).weightedInner i j := by
  simp only [resistancePair, Circuit.weightedInner, finiteSum_eq_sum]
  apply Finset.sum_congr rfl
  intro f _
  rw [div_eq_mul_inv, ← resistance, s.circuit_resistance, Pi.add_apply]
  ring

private theorem Regularization.replay_pair {shorted : Finset (Fin faces)}
    (s : Regularization shorted) (c : Circuit cells electrodes faces) (p : Fin cells → ℚ)
    {j : Fin faces → ℚ} (hj : Balanced c j) :
    resistancePair (idealResistance c shorted + s.added) ((s.circuit c).replay p) j =
      driveWork c.offset j := by
  rw [s.pair_eq_weightedInner]
  exact weightedInner_replay_of_balanced (s.circuit c) p hj

/-- The comparison is exact for separate positive resistances on the shorted faces. -/
theorem completed_square {c : Circuit cells electrodes faces} {shorted : Finset (Fin faces)}
    (s : Regularization shorted) {i : Fin faces → ℚ} (hi : IdealSteady c shorted i)
    {p : Fin cells → ℚ} (hp : (s.circuit c).Steady p) :
    let d := (s.circuit c).replay p - i
    resistanceEnergy (idealResistance c shorted) d +
      resistanceEnergy s.added (d + (1 / 2 : ℚ) • i) =
        (1 / 4 : ℚ) * resistanceEnergy s.added i := by
  let x := (s.circuit c).replay p
  let d := x - i
  have hBalanced : Balanced c d := balanced_sub hp hi.feasible
  have hPair : resistancePair (idealResistance c shorted + s.added) x d =
      resistancePair (idealResistance c shorted) i d :=
    (s.replay_pair c p hBalanced).trans (hi.work _ hBalanced).symm
  change resistanceEnergy (idealResistance c shorted) d +
    resistanceEnergy s.added (d + (1 / 2 : ℚ) • i) = _
  calc
    _ = resistancePair (idealResistance c shorted + s.added) x d -
          resistancePair (idealResistance c shorted) i d +
          (1 / 4 : ℚ) * resistanceEnergy s.added i := by
        simp only [resistanceEnergy, resistancePair, ← Finset.sum_sub_distrib, Finset.mul_sum,
          ← Finset.sum_add_distrib]
        apply Finset.sum_congr rfl
        intro f _
        simp only [d, Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
        ring
    _ = _ := by rw [hPair, sub_self, zero_add]

theorem retained_energy_le {c : Circuit cells electrodes faces} {shorted : Finset (Fin faces)}
    (s : Regularization shorted) {i : Fin faces → ℚ} (hi : IdealSteady c shorted i)
    {p : Fin cells → ℚ} (hp : (s.circuit c).Steady p) :
    resistanceEnergy (idealResistance c shorted) ((s.circuit c).replay p - i) ≤
      (1 / 4 : ℚ) * resistanceEnergy s.added i := by
  rw [← completed_square s hi hp]
  exact le_add_of_nonneg_right (resistanceEnergy_nonneg s.added_nonneg _)

private theorem Regularization.heat_shortDirection {c : Circuit cells electrodes faces}
    {shorted : Finset (Fin faces)} (s : Regularization shorted) {j : Fin faces → ℚ}
    (hj : ShortDirection c shorted j) : (s.circuit c).heat j = resistanceEnergy s.added j := by
  simp only [Circuit.heat, Circuit.faceHeat, resistanceEnergy, finiteSum_eq_sum]
  apply Finset.sum_congr rfl
  intro f _
  rw [div_eq_mul_inv, ← resistance, s.circuit_resistance]
  by_cases h : f ∈ shorted
  · rw [idealResistance, if_pos h, zero_add, mul_comm]
  · simp [hj.zeroOutside f h]

/-- Work on a short direction forces a reciprocal heat cost for every regularized replay. -/
theorem powered_short_heat {c : Circuit cells electrodes faces} {shorted : Finset (Fin faces)}
    (s : Regularization shorted) (p : Fin cells → ℚ) {j : Fin faces → ℚ}
    (hj : ShortDirection c shorted j) :
    (driveWork c.offset j) ^ 2 ≤
      (s.circuit c).heat ((s.circuit c).replay p) * resistanceEnergy s.added j := by
  rw [← s.replay_pair c p hj.balanced, s.pair_eq_weightedInner, ← s.heat_shortDirection hj]
  exact (s.circuit c).weightedInner_sq_le_heat_mul _ _

end Max.IdealShortLimit

/-- info: 'Max.IdealShortLimit.idealSteady_iff_replay' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.IdealShortLimit.idealSteady_iff_replay

/-- info: 'Max.IdealShortLimit.exists_idealSteady_iff' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.IdealShortLimit.exists_idealSteady_iff

/-- info: 'Max.IdealShortLimit.target_unique_iff' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.IdealShortLimit.target_unique_iff

/-- info: 'Max.IdealShortLimit.retained_energy_le' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.IdealShortLimit.retained_energy_le

/-- info: 'Max.IdealShortLimit.powered_short_heat' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.IdealShortLimit.powered_short_heat

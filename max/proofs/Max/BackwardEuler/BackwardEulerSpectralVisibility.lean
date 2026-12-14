import Max.BackwardEuler.BackwardEulerPointwiseMixture

/-! # Visible spectral moments and additive Euler deadlines

A one-step certificate consists of a nonnegative exponential sum and a minorant
of time times that sum. Combining two certificates produces a signed test on the
physical duration triangle. Only its nonzero collected coefficients require mixed
moment identities, and normalization always supplies the pair of zero rates.
-/

namespace Max.BackwardEulerCoupled

open Matrix
open scoped InnerProductSpace NNReal

set_option autoImplicit false
noncomputable section

variable {I J K L : Type*} [Fintype I] [Fintype J] [Fintype K] [Fintype L]

/-- The exact-flow multiplier at rate `a` and physical time `s`. -/
def laplaceValue (a s : ℝ≥0) : ℝ := Real.exp (-((s : ℝ) * a))

/-- The backward Euler multiplier at rate `a` and step length `h`. -/
def resolventValue (a h : ℝ≥0) : ℝ := (1 + (h : ℝ) * a)⁻¹

/-- Evaluation of signed coefficients in the one-step exponential span. -/
def spectralSum (a : I → ℝ≥0) (c : I → ℝ) (s : ℝ≥0) : ℝ :=
  ∑ i, c i * laplaceValue (a i) s

/-- The Euler target functional on the same coefficient list. -/
def eulerFunctional (a : I → ℝ≥0) (h : ℝ≥0) (c : I → ℝ) : ℝ :=
  ∑ i, c i * resolventValue (a i) h

/-- A physical-time lower certificate at the proposed one-step deadline `T`. -/
structure TimeMinorant (a : I → ℝ≥0) (h : ℝ≥0) (T : ℝ) where
  weight : I → ℝ
  minorant : I → ℝ
  weight_nonneg : ∀ s, 0 ≤ spectralSum a weight s
  le_time_weight : ∀ s, spectralSum a minorant s ≤ (s : ℝ) * spectralSum a weight s
  target_pos : 0 < eulerFunctional a h weight
  target_eq : eulerFunctional a h minorant = T * eulerFunctional a h weight

variable {a : I → ℝ≥0} {b : J → ℝ≥0} {h₁ h₂ : ℝ≥0} {T₁ T₂ : ℝ}

/-- Coefficient of a rate pair after collecting all three terms of the separator. -/
def tensorCoeff (P : TimeMinorant a h₁ T₁) (Q : TimeMinorant b h₂ T₂) (H : ℝ)
    (i : I) (j : J) : ℝ :=
  H * P.weight i * Q.weight j - P.minorant i * Q.weight j - P.weight i * Q.minorant j

/-- The mixed Laplace moment of one joint finite law at physical rates `r,s`. -/
def mixedLaplace (w : K → ℝ) (t : K → ℝ≥0 × ℝ≥0) (r s : ℝ≥0) : ℝ :=
  ∑ k, w k * (laplaceValue r (t k).1 * laplaceValue s (t k).2)

private def tensorPairing (C : I → J → ℝ) (f : I → ℝ) (g : J → ℝ) : ℝ :=
  ∑ p : I × J, C p.1 p.2 * (f p.1 * g p.2)

private theorem tensorPairing_eq (P : TimeMinorant a h₁ T₁) (Q : TimeMinorant b h₂ T₂)
    (H : ℝ) (f : I → ℝ) (g : J → ℝ) :
    tensorPairing (tensorCoeff P Q H) f g =
      H * (∑ i, P.weight i * f i) * (∑ j, Q.weight j * g j) -
      (∑ i, P.minorant i * f i) * (∑ j, Q.weight j * g j) -
      (∑ i, P.weight i * f i) * (∑ j, Q.minorant j * g j) := by
  rw [tensorPairing, Fintype.sum_prod_type]
  calc
    _ = ∑ i, ∑ j,
        (H * (P.weight i * f i) * (Q.weight j * g j) -
         (P.minorant i * f i) * (Q.weight j * g j) -
         (P.weight i * f i) * (Q.minorant j * g j)) := by
      apply Finset.sum_congr rfl
      intro i _
      apply Finset.sum_congr rfl
      intro j _
      unfold tensorCoeff
      ring
    _ = _ := by simp only [Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.sum_mul]

private theorem tensorPairing_nonneg (P : TimeMinorant a h₁ T₁) (Q : TimeMinorant b h₂ T₂)
    {H : ℝ} (t : ℝ≥0 × ℝ≥0) (ht : (t.1 : ℝ) + t.2 ≤ H) :
    0 ≤ tensorPairing (tensorCoeff P Q H) (fun i => laplaceValue (a i) t.1)
      (fun j => laplaceValue (b j) t.2) := by
  rw [tensorPairing_eq]
  let w₁ := spectralSum a P.weight t.1
  let w₂ := spectralSum b Q.weight t.2
  let v₁ := spectralSum a P.minorant t.1
  let v₂ := spectralSum b Q.minorant t.2
  change 0 ≤ H * w₁ * w₂ - v₁ * w₂ - w₁ * v₂
  have split : H * w₁ * w₂ - v₁ * w₂ - w₁ * v₂ =
      (H - ((t.1 : ℝ) + t.2)) * w₁ * w₂ +
      ((t.1 : ℝ) * w₁ - v₁) * w₂ + w₁ * ((t.2 : ℝ) * w₂ - v₂) := by ring
  rw [split]
  exact add_nonneg (add_nonneg
    (mul_nonneg (mul_nonneg (sub_nonneg.mpr ht) (P.weight_nonneg _)) (Q.weight_nonneg _))
    (mul_nonneg (sub_nonneg.mpr (P.le_time_weight _)) (Q.weight_nonneg _)))
    (mul_nonneg (P.weight_nonneg _) (sub_nonneg.mpr (Q.le_time_weight _)))

/-- A normalized nonnegative finite law under the coupled deadline must satisfy
`T₁ + T₂ ≤ H` if it matches the moments used by the collected separator. The
product test is automatic when both rates vanish. -/
theorem add_le_of_visible_moments (P : TimeMinorant a h₁ T₁) (Q : TimeMinorant b h₂ T₂)
    {H : ℝ} (w : K → ℝ) (t : K → ℝ≥0 × ℝ≥0) (hw : ∀ k, 0 ≤ w k)
    (mass : ∑ k, w k = 1) (deadline : ∀ k, 0 < w k → ((t k).1 : ℝ) + (t k).2 ≤ H)
    (moments : ∀ i j, tensorCoeff P Q H i j ≠ 0 → (a i = 0 ∧ b j = 0) ∨
      mixedLaplace w t (a i) (b j) = resolventValue (a i) h₁ * resolventValue (b j) h₂) :
    T₁ + T₂ ≤ H := by
  let C := tensorCoeff P Q H
  have integral : (∑ k, w k * tensorPairing C (fun i => laplaceValue (a i) (t k).1)
      (fun j => laplaceValue (b j) (t k).2)) =
      tensorPairing C (fun i => resolventValue (a i) h₁) (fun j => resolventValue (b j) h₂) := by
    unfold tensorPairing
    simp only [Finset.mul_sum]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    rintro ⟨i, j⟩ _
    simp only [mul_left_comm (w _) (C _ _), ← Finset.mul_sum]
    change C i j * mixedLaplace w t (a i) (b j) = _
    by_cases hz : C i j = 0
    · simp only [hz, zero_mul]
    rcases moments i j hz with ⟨ha, hb⟩ | he
    · simp [ha, hb, mixedLaplace, laplaceValue, resolventValue, mass]
    · rw [he]
  have pos : 0 ≤ tensorPairing C (fun i => resolventValue (a i) h₁)
      (fun j => resolventValue (b j) h₂) := by
    rw [← integral]
    apply Finset.sum_nonneg
    intro k _
    rcases (hw k).eq_or_lt with hz | hk
    · simp only [← hz, zero_mul, le_rfl]
    · exact mul_nonneg (hw k) (tensorPairing_nonneg P Q _ (deadline k hk))
  rw [show C = tensorCoeff P Q H from rfl, tensorPairing_eq] at pos
  change 0 ≤ H * eulerFunctional a h₁ P.weight * eulerFunctional b h₂ Q.weight -
    eulerFunctional a h₁ P.minorant * eulerFunctional b h₂ Q.weight -
    eulerFunctional a h₁ P.weight * eulerFunctional b h₂ Q.minorant at pos
  rw [P.target_eq, Q.target_eq] at pos
  have final : 0 ≤ (H - (T₁ + T₂)) * (eulerFunctional a h₁ P.weight * eulerFunctional b h₂ Q.weight) := by
    convert pos using 1
    ring
  exact sub_nonneg.mp ((mul_nonneg_iff_of_pos_right (mul_pos P.target_pos Q.target_pos)).1 final)

/-- The highest-highest rate pair can be omitted whenever the two one-step
weight coefficients there vanish. The proof works at any pair with this property. -/
theorem add_le_of_moments_except_weight_zero_pair (P : TimeMinorant a h₁ T₁)
    (Q : TimeMinorant b h₂ T₂) {H : ℝ} (i₀ : I) (j₀ : J)
    (hi : P.weight i₀ = 0) (hj : Q.weight j₀ = 0)
    (w : K → ℝ) (t : K → ℝ≥0 × ℝ≥0) (hw : ∀ k, 0 ≤ w k) (mass : ∑ k, w k = 1)
    (deadline : ∀ k, 0 < w k → ((t k).1 : ℝ) + (t k).2 ≤ H)
    (moments : ∀ i j, i ≠ i₀ ∨ j ≠ j₀ → (a i = 0 ∧ b j = 0) ∨
      mixedLaplace w t (a i) (b j) = resolventValue (a i) h₁ * resolventValue (b j) h₂) :
    T₁ + T₂ ≤ H := by
  apply add_le_of_visible_moments P Q w t hw mass deadline
  intro i j hn
  apply moments
  by_contra! eq
  rcases eq with ⟨rfl, rfl⟩
  exact hn (by simp [tensorCoeff, hi, hj])

/-- An operator mixture supplies every needed rate pair for which some pair of
eigenvectors with those rates overlaps. The certificate rates may be indexed
independently of the physical eigenbases. -/
theorem add_le_of_mem_totalTimeHull_of_visible_minorants {ι : Type*} [Fintype ι] [DecidableEq ι]
    {A B : Matrix ι ι ℝ} (hA : A.PosSemidef) (hB : B.PosSemidef)
    (U V : OrthonormalBasis ι ℝ (EuclideanSpace ℝ ι)) (r s : ι → ℝ≥0)
    (eu : ∀ i, A.toEuclideanLin (U i) = (r i : ℝ) • U i)
    (ev : ∀ j, B.toEuclideanLin (V j) = (s j : ℝ) • V j)
    (P : TimeMinorant a h₁ T₁) (Q : TimeMinorant b h₂ T₂) {H : ℝ}
    (visible : ∀ i j, tensorCoeff P Q H i j ≠ 0 → (a i = 0 ∧ b j = 0) ∨
      ∃ l m, r l = a i ∧ s m = b j ∧ ⟪V m, U l⟫_ℝ ≠ 0)
    (feasible : eulerPair A B (h₁, h₂) ∈ totalTimeHull A B H) : T₁ + T₂ ≤ H := by
  obtain ⟨N, inst, w, t, hw, mass, bound, eq⟩ := mem_totalTimeHull_iff.mp feasible
  have moments := (mixture_iff_spectral_moments hA hB U V r s eu ev (h₁, h₂) w t).1 eq
  apply add_le_of_visible_moments P Q w t hw mass (fun k _ => bound k)
  intro i j hn
  rcases visible i j hn with hz | ⟨l, m, hl, hm, overlap⟩
  · exact Or.inl hz
  · right
    rw [← hl, ← hm]
    exact moments l m overlap

/-- A normalized finite one-step rule attaining all listed Euler moments by `T`. -/
structure SpectralRule (a : I → ℝ≥0) (h : ℝ≥0) (T : ℝ) (K : Type*) [Fintype K] where
  weight : K → ℝ
  time : K → ℝ≥0
  nonneg : ∀ k, 0 ≤ weight k
  mass : ∑ k, weight k = 1
  deadline : ∀ k, (time k : ℝ) ≤ T
  exactMoment : ∀ i, ∑ k, weight k * laplaceValue (a i) (time k) = resolventValue (a i) h

/-- Independent products of supplied one-step rules attain the sum deadline
for the chronological Euler operator with arbitrary nonnegative rates. -/
theorem eulerPair_mem_totalTimeHull_of_marginal_rules {ι : Type*} [Fintype ι] [DecidableEq ι]
    {A B : Matrix ι ι ℝ} (hA : A.PosSemidef) (hB : B.PosSemidef)
    (U V : OrthonormalBasis ι ℝ (EuclideanSpace ℝ ι)) (r s : ι → ℝ≥0)
    (eu : ∀ i, A.toEuclideanLin (U i) = (r i : ℝ) • U i)
    (ev : ∀ j, B.toEuclideanLin (V j) = (s j : ℝ) • V j)
    (P : SpectralRule r h₁ T₁ K) (Q : SpectralRule s h₂ T₂ L) :
    eulerPair A B (h₁, h₂) ∈ totalTimeHull A B (T₁ + T₂) := by
  let w := fun k : K × L => P.weight k.1 * Q.weight k.2
  let t := fun k : K × L => (P.time k.1, Q.time k.2)
  apply mem_convexHull_of_exists_fintype w (fun k => exactPair A B (t k))
    (fun k => mul_nonneg (P.nonneg _) (Q.nonneg _))
  · simp [w, Fintype.sum_prod_type, ← Finset.mul_sum, P.mass, Q.mass]
  · exact fun k => ⟨t k, add_le_add (P.deadline _) (Q.deadline _), rfl⟩
  · apply (mixture_iff_spectral_moments hA hB U V r s eu ev (h₁, h₂) w t).2
    intro i j _
    change mixedLaplace w t (r i) (s j) = resolventValue (r i) h₁ * resolventValue (s j) h₂
    rw [← P.exactMoment i, ← Q.exactMoment j, Finset.sum_mul_sum, mixedLaplace, Fintype.sum_prod_type]
    apply Finset.sum_congr rfl
    intro k _
    apply Finset.sum_congr rfl
    intro l _
    dsimp [w, t]
    ring

/-- The target functional is evaluation by any submitted exact one-step rule. -/
theorem SpectralRule.eulerFunctional_eq_sum {I K : Type*} [Fintype I] [Fintype K]
    {a : I → ℝ≥0} {h : ℝ≥0} {T : ℝ} (R : SpectralRule a h T K) (c : I → ℝ) :
    eulerFunctional a h c = ∑ k, R.weight k * spectralSum a c (R.time k) := by
  simp only [eulerFunctional, spectralSum, ← R.exactMoment, Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro k _
  apply Finset.sum_congr rfl
  intro i _
  ring

/-- Every rule reproducing all of a time minorant's one-step rates has at least
its certified deadline. -/
theorem TimeMinorant.le_rule_deadline {I K : Type*} [Fintype I] [Fintype K]
    {a : I → ℝ≥0} {h : ℝ≥0} {T H : ℝ} (P : TimeMinorant a h T) (R : SpectralRule a h H K) :
    T ≤ H := by
  apply (mul_le_mul_iff_of_pos_right P.target_pos).1
  rw [← P.target_eq, R.eulerFunctional_eq_sum, R.eulerFunctional_eq_sum, Finset.mul_sum]
  apply Finset.sum_le_sum
  intro k _
  calc
    _ ≤ R.weight k * (H * spectralSum a P.weight (R.time k)) :=
      mul_le_mul_of_nonneg_left ((P.le_time_weight _).trans
        (mul_le_mul_of_nonneg_right (R.deadline k) (P.weight_nonneg _))) (R.nonneg k)
    _ = _ := by ring

namespace SparseQuartic

/-- The missing cubic prevents multiplying an arbitrary quadratic weight by the base. -/
def degrees : Fin 4 → ℕ := ![0, 1, 2, 4]

def rates (i : Fin 4) : ℝ≥0 := degrees i

private def nodeSum : ℝ := Real.sqrt (16 / 15)

private def nodeGap : ℝ := Real.sqrt ((nodeSum - 1) ^ 2 + 1 / 3)

/-- Smaller base of the two-node unit-step rule for rates `0,1,2,4`. -/
def terminalBase : ℝ := (nodeSum - nodeGap) / 2

private def earlierBase : ℝ := (nodeSum + nodeGap) / 2

private theorem nodes : 0 < terminalBase ∧ terminalBase < 1 / 2 ∧
    1 / 2 < earlierBase ∧ earlierBase < 1 ∧
    terminalBase * earlierBase = nodeSum / 2 - 1 / 3 ∧
    terminalBase + earlierBase = nodeSum ∧ nodeSum ^ 2 = 16 / 15 := by
  have sn : 0 ≤ nodeSum := Real.sqrt_nonneg _
  have ss : nodeSum ^ 2 = 16 / 15 := Real.sq_sqrt (by norm_num)
  have s₁ : 1 < nodeSum := (sq_lt_sq₀ (by norm_num) sn).1 (by rw [ss]; norm_num)
  have s₂ : nodeSum < 11 / 10 := (sq_lt_sq₀ sn (by norm_num)).1 (by rw [ss]; norm_num)
  have dn : 0 ≤ nodeGap := Real.sqrt_nonneg _
  have ds : nodeGap ^ 2 = (nodeSum - 1) ^ 2 + 1 / 3 := Real.sq_sqrt (by positivity)
  have small : (nodeSum - 1) ^ 2 ≤ (1 / 10) ^ 2 :=
    (sq_le_sq₀ (sub_nonneg.mpr s₁.le) (by norm_num)).2 (by linarith)
  have d₁ : 1 / 2 < nodeGap := (sq_lt_sq₀ (by norm_num) dn).1
    (by nlinarith only [ds, sq_nonneg (nodeSum - 1)])
  have d₂ : nodeGap < 4 / 5 := (sq_lt_sq₀ dn (by norm_num)).1 (by linarith only [ds, small])
  refine ⟨?_, ?_, ?_, ?_, ?_, by unfold terminalBase earlierBase; ring, ss⟩ <;>
    dsimp only [terminalBase, earlierBase] <;>
    nlinarith only [s₁, s₂, d₁, d₂, ds]

private def terminalMass : ℝ := (earlierBase - 1 / 2) / (earlierBase - terminalBase)

private theorem masses : 0 < terminalMass ∧ terminalMass < 1 := by
  obtain ⟨_, hα, hr, _⟩ := nodes
  have den := sub_pos.mpr (hα.trans hr)
  exact ⟨div_pos (sub_pos.mpr hr) den,
    (div_lt_iff₀ den).2 (by linarith only [hα])⟩

private theorem baseMoment (i : Fin 4) :
    terminalMass * terminalBase ^ degrees i + (1 - terminalMass) * earlierBase ^ degrees i =
      (1 + (degrees i : ℝ))⁻¹ := by
  obtain ⟨_, hα, hr, _, prod, sum, sumSq⟩ := nodes
  let M (n : ℕ) := terminalMass * terminalBase ^ n + (1 - terminalMass) * earlierBase ^ n
  have m₀ : M 0 = 1 := by simp [M]
  have m₁ : M 1 = 1 / 2 := by
    unfold M terminalMass
    field_simp [sub_ne_zero.mpr (hα.trans hr).ne']
    ring
  have recurrence (n : ℕ) : M (n + 2) = nodeSum * M (n + 1) - (nodeSum / 2 - 1 / 3) * M n := by
    rw [← prod, ← sum]
    unfold M
    simp only [pow_add, pow_one]
    ring
  have m₂ : M 2 = 1 / 3 := by
    have h := recurrence 0
    change M 2 = nodeSum * M 1 - (nodeSum / 2 - 1 / 3) * M 0 at h
    rw [m₁, m₀] at h
    linarith
  have m₃ : M 3 = nodeSum / 12 + 1 / 6 := by
    have h := recurrence 1
    change M 3 = nodeSum * M 2 - (nodeSum / 2 - 1 / 3) * M 1 at h
    rw [m₂, m₁] at h
    linarith
  have m₄ : M 4 = 1 / 5 := by
    have h := recurrence 2
    change M 4 = nodeSum * M 3 - (nodeSum / 2 - 1 / 3) * M 2 at h
    rw [m₃, m₂] at h
    nlinarith only [h, sumSq]
  change M (degrees i) = (1 + (degrees i : ℝ))⁻¹
  fin_cases i
  · simpa [degrees] using m₀
  · norm_num [degrees, m₁]
  · norm_num [degrees, m₂]
  · norm_num [degrees, m₄]

private def base : Fin 2 → ℝ := ![terminalBase, earlierBase]

private theorem base_mem (k : Fin 2) : base k ∈ Set.Ioc 0 1 := by
  obtain ⟨ha, ha', hr, hr', _⟩ := nodes
  fin_cases k
  · exact ⟨ha, by change terminalBase ≤ 1; linarith only [ha']⟩
  · exact ⟨by change 0 < earlierBase; linarith only [hr], hr'.le⟩

private def time (k : Fin 2) : ℝ≥0 := nodeTime (β := 1) zero_lt_one (base k) (base_mem k)

private theorem time_decay (k : Fin 2) : decay (time k) = base k := by
  simpa only [time, decay, scaledDecay, mul_one] using
    scaledDecay_nodeTime (β := 1) zero_lt_one (base k) (base_mem k)

private theorem laplace_degree (i : Fin 4) (t : ℝ≥0) :
    laplaceValue (rates i) t = decay t ^ degrees i := by
  rw [decay, ← Real.exp_nat_mul]
  apply congrArg Real.exp
  change -((t : ℝ) * (degrees i : ℝ)) = _
  ring

/-- The explicit two-node rule attains the physical time `-log terminalBase`. -/
def rule : SpectralRule rates 1 (-Real.log terminalBase) (Fin 2) where
  weight := ![terminalMass, 1 - terminalMass]
  time := time
  nonneg k := by
    fin_cases k
    · exact masses.1.le
    · exact sub_nonneg.mpr masses.2.le
  mass := by simp [Fin.sum_univ_two]
  deadline k := by
    change -Real.log (base k) / 1 ≤ -Real.log terminalBase
    rw [div_one, neg_le_neg_iff]
    apply Real.log_le_log nodes.1
    fin_cases k
    · exact le_rfl
    · exact (nodes.2.1.trans nodes.2.2.1).le
  exactMoment i := by
    rw [Fin.sum_univ_two, laplace_degree, laplace_degree, time_decay, time_decay]
    simpa only [base, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_fin_one, resolventValue, NNReal.coe_one, one_mul,
      rates, NNReal.coe_natCast] using baseMoment i

private def value (d : Fin 4 → ℝ) (x : ℝ) : ℝ :=
  d 0 + d 1 * x + d 2 * x ^ 2 + d 3 * x ^ 4

private theorem sum_eq_value (d : Fin 4 → ℝ) (t : ℝ≥0) :
    spectralSum rates d t = value d (decay t) := by
  simp only [spectralSum, Fin.sum_univ_four, laplace_degree]
  change d 0 * decay t ^ 0 + d 1 * decay t ^ 1 + d 2 * decay t ^ 2 + d 3 * decay t ^ 4 = _
  simp [value]

private theorem target_eq_value (d : Fin 4 → ℝ) : eulerFunctional rates 1 d =
    terminalMass * value d terminalBase + (1 - terminalMass) * value d earlierBase := by
  rw [rule.eulerFunctional_eq_sum, Fin.sum_univ_two]
  change terminalMass * spectralSum rates d (time 0) + (1 - terminalMass) * spectralSum rates d (time 1) = _
  rw [sum_eq_value, sum_eq_value, time_decay, time_decay]
  rfl

private def weightCoeffs : Fin 4 → ℝ := ![earlierBase ^ 2, -2 * earlierBase, 1, 0]

private def curvature : ℝ := (2 * terminalBase * (terminalBase + earlierBase))⁻¹

private def intercept : ℝ := -Real.log terminalBase +
  curvature * (terminalBase ^ 2 + 2 * earlierBase * terminalBase)

private def minorantCoeffs : Fin 4 → ℝ := ![intercept * earlierBase ^ 2,
  -2 * earlierBase * intercept - 2 * earlierBase ^ 3 * curvature,
  intercept + 3 * earlierBase ^ 2 * curvature, -curvature]

private theorem weight_value (x : ℝ) : value weightCoeffs x = (x - earlierBase) ^ 2 := by
  simp [value, weightCoeffs]
  ring

private theorem minorant_value (x : ℝ) : value minorantCoeffs x =
    (x - earlierBase) ^ 2 * (intercept - curvature * (x ^ 2 + 2 * earlierBase * x)) := by
  simp [value, minorantCoeffs]
  ring

private theorem tangent (x : ℝ) : intercept - curvature * (x ^ 2 + 2 * earlierBase * x) =
    -Real.log terminalBase - (x - terminalBase) / terminalBase - curvature * (x - terminalBase) ^ 2 := by
  have ha := nodes.1
  have hr : 0 < earlierBase := by linarith only [nodes.2.2.1]
  unfold intercept curvature
  field_simp [ha.ne', (add_pos ha hr).ne']
  ring

private theorem quotient_le (x : ℝ) (hx : 0 < x) :
    intercept - curvature * (x ^ 2 + 2 * earlierBase * x) ≤ -Real.log x := by
  have ha := nodes.1
  have hr : 0 < earlierBase := by linarith only [nodes.2.2.1]
  have hc : 0 ≤ curvature := inv_nonneg.mpr (mul_nonneg (by positivity) (add_pos ha hr).le)
  have logBound := Real.log_le_sub_one_of_pos (div_pos hx ha)
  rw [Real.log_div hx.ne' ha.ne'] at logBound
  rw [tangent, sub_div, div_self ha.ne']
  linarith only [logBound, mul_nonneg hc (sq_nonneg (x - terminalBase))]

/-- A global physical-time certificate whose weight has zero coefficient at
rate four. Its weight is the squared distance to the earlier base node.
The quadratic below the logarithmic tangent cancels the missing cubic term
after multiplication by that weight. -/
def certificate : TimeMinorant rates 1 (-Real.log terminalBase) where
  weight := weightCoeffs
  minorant := minorantCoeffs
  weight_nonneg t := by rw [sum_eq_value, weight_value]; exact sq_nonneg _
  le_time_weight t := by
    rw [sum_eq_value, sum_eq_value, weight_value, minorant_value]
    calc
      _ ≤ (decay t - earlierBase) ^ 2 * -Real.log (decay t) :=
        mul_le_mul_of_nonneg_left (quotient_le _ (Real.exp_pos _)) (sq_nonneg _)
      _ = _ := by simp [decay, mul_comm]
  target_pos := by
    rw [target_eq_value, weight_value, weight_value]
    simp only [sub_self, zero_pow (by decide : 2 ≠ 0), mul_zero, add_zero]
    exact mul_pos masses.1 (sq_pos_of_ne_zero (sub_ne_zero.mpr (nodes.2.1.trans nodes.2.2.1).ne))
  target_eq := by
    rw [target_eq_value, target_eq_value, minorant_value, minorant_value,
      weight_value, weight_value, tangent]
    simp only [sub_self, zero_pow (by decide : 2 ≠ 0), zero_div, sub_zero, mul_zero,
      zero_mul, add_zero]
    ring

@[simp] theorem certificate_top_weight : certificate.weight 3 = 0 := rfl

/-- The exact minimum physical deadline for the sparse unit-step moment list. -/
theorem exists_rule_iff (H : ℝ) :
    (∃ (K : Type) (_ : Fintype K), Nonempty (SpectralRule rates 1 H K)) ↔
      -Real.log terminalBase ≤ H := by
  constructor
  · rintro ⟨K, inst, ⟨R⟩⟩
    exact certificate.le_rule_deadline R
  · intro h
    exact ⟨Fin 2, inferInstance, ⟨⟨rule.weight, rule.time, rule.nonneg, rule.mass,
      fun k => (rule.deadline k).trans h, rule.exactMoment⟩⟩⟩

end SparseQuartic

/-- info: 'Max.BackwardEulerCoupled.add_le_of_visible_moments' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms add_le_of_visible_moments

/-- info: 'Max.BackwardEulerCoupled.add_le_of_moments_except_weight_zero_pair' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms add_le_of_moments_except_weight_zero_pair

/-- info: 'Max.BackwardEulerCoupled.add_le_of_mem_totalTimeHull_of_visible_minorants' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms add_le_of_mem_totalTimeHull_of_visible_minorants

/-- info: 'Max.BackwardEulerCoupled.eulerPair_mem_totalTimeHull_of_marginal_rules' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms eulerPair_mem_totalTimeHull_of_marginal_rules

/-- info: 'Max.BackwardEulerCoupled.SparseQuartic.exists_rule_iff' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SparseQuartic.exists_rule_iff

end

end Max.BackwardEulerCoupled

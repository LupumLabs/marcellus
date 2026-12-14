import Max.Whitney.WorkCurlBudget
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Tactic.FieldSimp

/-! Exact integer certificates for a squared curl budget.
The work matrix and its data use the same row clearing. The weighted curl
factor has its own common positive denominator. Fields in the conclusions
have arbitrary real coefficients, including on the curl kernel. -/

namespace Max.CurlBudgetCertificate

set_option autoImplicit false

open LinearMap (BilinForm)

variable {J K I : Type*}

/-- The integer action of the supplied rows. -/
def intRows [Fintype K] (A : I → K → ℤ) (x : K → ℤ) (i : I) : ℤ :=
  ∑ k, A i k * x k

/-- Numerator of the diagonal curl energy of an integral image. -/
def intEnergy [Fintype I] (w : I → ℕ) (r : I → ℤ) : ℤ :=
  ∑ i, (w i : ℤ) * r i ^ 2

/-- Signed pairing of integral work multipliers with the supplied data. -/
def intPairing [Fintype J] (y b : J → ℤ) : ℤ := ∑ j, y j * b j

/-- Every column must satisfy the unscaled adjoint equation. -/
def Columns [Fintype I] [Fintype J] (T : J → K → ℤ) (C : I → K → ℤ)
    (w : I → ℕ) (r : I → ℤ) (y : J → ℤ) : Prop :=
  ∀ k, (∑ i, C i k * ((w i : ℤ) * r i)) = ∑ j, T j k * y j

/-- Denominator-free checks for a feasible field with squared curl at most ν/δ. -/
structure Primal [Fintype K] [Fintype I] (T : J → K → ℤ) (b : J → ℤ)
    (C : I → K → ℤ) (w : I → ℕ) (m ν δ : ℕ) (x : K → ℤ) (d : ℕ) (p : I → ℤ) : Prop where
  metric_pos : 0 < m
  budget_pos : 0 < δ
  target_pos : 0 < d
  work : ∀ j, intRows T x j = (d : ℤ) * b j
  image : ∀ i, intRows C x i = p i
  bound : intEnergy w p * (δ : ℤ) ≤ (ν : ℤ) * (d : ℤ) ^ 2 * (m : ℤ)

/-- Denominator-free checks for a strict lower bound on every feasible field. -/
structure Adjoint [Fintype K] [Fintype I] [Fintype J] (T : J → K → ℤ) (b : J → ℤ)
    (C : I → K → ℤ) (w : I → ℕ) (m ν δ : ℕ) (q : K → ℤ) (r : I → ℤ) (y : J → ℤ) : Prop where
  metric_pos : 0 < m
  budget_pos : 0 < δ
  image : ∀ i, intRows C q i = r i
  columns : Columns T C w r y
  positive : 0 < intEnergy w r
  strict : (ν : ℤ) * (m : ℤ) * intEnergy w r < intPairing y b ^ 2 * (δ : ℤ)

/-- Real field represented by signed numerators and a shared denominator. -/
noncomputable def represented (x : K → ℤ) (d : ℕ) (k : K) : ℝ := (x k : ℝ) / d

private noncomputable def row [Fintype K] (a : K → ℤ) : (K → ℝ) →ₗ[ℝ] ℝ :=
  ∑ k, (a k : ℝ) • LinearMap.proj (R := ℝ) (φ := fun _ : K => ℝ) k

private theorem row_apply [Fintype K] (a : K → ℤ) (v : K → ℝ) :
    row a v = ∑ k, (a k : ℝ) * v k := by
  simp [row, LinearMap.sum_apply]

/-- Real linear action of all the supplied integer rows. -/
noncomputable def realRows [Fintype K] (A : I → K → ℤ) : (K → ℝ) →ₗ[ℝ] (I → ℝ) :=
  LinearMap.pi fun i => row (A i)

theorem realRows_apply [Fintype K] (A : I → K → ℤ) (v : K → ℝ) (i : I) :
    realRows A v i = ∑ k, (A i k : ℝ) * v k := row_apply _ _

/-- The target realizes every supplied work equation over the reals. -/
def Feasible [Fintype K] (T : J → K → ℤ) (b : J → ℤ) (v : K → ℝ) : Prop :=
  realRows T v = fun j => (b j : ℝ)

/-- Squared curl in the represented physical metric. -/
noncomputable def squaredCurl [Fintype I] [Fintype K] (C : I → K → ℤ) (w : I → ℕ)
    (m : ℕ) (v : K → ℝ) : ℝ := (∑ i, (w i : ℝ) * realRows C v i ^ 2) / m

private theorem realRows_represented [Fintype K] (A : I → K → ℤ) (x : K → ℤ) (d : ℕ) (i : I) :
    realRows A (represented x d) i = (intRows A x i : ℝ) / d := by
  simp only [realRows_apply, represented, ← mul_div_assoc, ← Finset.sum_div,
    intRows, Int.cast_sum, Int.cast_mul]

private theorem represented_energy [Fintype I] (w : I → ℕ) (p : I → ℤ) (d : ℕ) :
    (∑ i, (w i : ℝ) * ((p i : ℝ) / d) ^ 2) = (intEnergy w p : ℝ) / (d : ℝ) ^ 2 := by
  simp only [div_pow, ← mul_div_assoc, ← Finset.sum_div, intEnergy, Int.cast_sum,
    Int.cast_mul, Int.cast_natCast, Int.cast_pow]

variable {T : J → K → ℤ} {b : J → ℤ} {C : I → K → ℤ} {w : I → ℕ} {m ν δ : ℕ}
  {x q : K → ℤ} {d : ℕ} {p r : I → ℤ} {y : J → ℤ}

/-- The supplied primal field realizes all work data and attains the non-strict budget. -/
theorem primal_sound [Fintype I] [Fintype K] (cert : Primal T b C w m ν δ x d p) :
    Feasible T b (represented x d) ∧ squaredCurl C w m (represented x d) ≤ (ν : ℝ) / δ := by
  have hd : 0 < (d : ℝ) := by exact_mod_cast cert.target_pos
  have hm : 0 < (m : ℝ) := by exact_mod_cast cert.metric_pos
  have hδ : 0 < (δ : ℝ) := by exact_mod_cast cert.budget_pos
  constructor
  · funext j
    rw [realRows_represented, cert.work, Int.cast_mul, Int.cast_natCast]
    field_simp
  · simp only [squaredCurl, realRows_represented, cert.image, represented_energy, div_div]
    rw [div_le_div_iff₀ (mul_pos (sq_pos_of_pos hd) hm) hδ]
    exact_mod_cast (by simpa only [mul_assoc] using cert.bound :
      intEnergy w p * (δ : ℤ) ≤ (ν : ℤ) * ((d : ℤ) ^ 2 * (m : ℤ)))

/-- The diagonal bilinear form on real curl coordinates, scaled by the metric denominator. -/
noncomputable def metric [Fintype I] (w : I → ℕ) (m : ℕ) : BilinForm ℝ (I → ℝ) :=
  (m : ℝ)⁻¹ • ∑ i, (w i : ℝ) • (LinearMap.mul ℝ ℝ).compl₁₂
    (LinearMap.proj (R := ℝ) (φ := fun _ : I => ℝ) i)
    (LinearMap.proj (R := ℝ) (φ := fun _ : I => ℝ) i)

theorem metric_apply [Fintype I] (w : I → ℕ) (m : ℕ) (u v : I → ℝ) :
    metric w m u v = (∑ i, (w i : ℝ) * (u i * v i)) / m := by
  simp [metric, div_eq_inv_mul]

theorem metric_psd [Fintype I] (w : I → ℕ) (m : ℕ) : (metric w m).IsPosSemidef := by
  refine ⟨⟨fun u v => ?_⟩, ⟨fun v => ?_⟩⟩
  · simp only [metric_apply, mul_comm (u _) (v _)]
  · rw [metric_apply]
    exact div_nonneg (Finset.sum_nonneg fun i _ => mul_nonneg (Nat.cast_nonneg _) (mul_self_nonneg _))
      (Nat.cast_nonneg _)

/-- The physical work multiplier includes the same denominator as the metric. -/
noncomputable def multiplier [Fintype J] (y : J → ℤ) (m : ℕ) : (J → ℝ) →ₗ[ℝ] ℝ :=
  (m : ℝ)⁻¹ • row y

theorem multiplier_apply [Fintype J] (y : J → ℤ) (m : ℕ) (u : J → ℝ) :
    multiplier y m u = (∑ j, (y j : ℝ) * u j) / m := by
  simp [multiplier, row_apply, div_eq_inv_mul]

private theorem realRows_cast [Fintype K] (A : I → K → ℤ) (q : K → ℤ) (i : I) :
    realRows A (fun k => (q k : ℝ)) i = (intRows A q i : ℝ) := by
  simp [realRows_apply, intRows]

private theorem realRows_basis [Fintype K] (A : I → K → ℤ) (k : K) (i : I) :
    realRows A (Pi.basisFun ℝ K k) i = (A i k : ℝ) := by
  classical
  simp [realRows_apply, Pi.basisFun_apply, Pi.single_apply, mul_ite]

/-- The checked columns establish physical equilibrium for the represented curl lift. -/
theorem adjoint_equilibrated [Fintype I] [Fintype J] [Fintype K]
    (cert : Adjoint T b C w m ν δ q r y) :
    WorkCurlBudget.Equilibrated (metric w m) (realRows C) (realRows T)
      (realRows C fun k => (q k : ℝ)) (multiplier y m) := by
  apply (WorkCurlBudget.equilibrated_iff_on_basis (Pi.basisFun ℝ K)).2
  intro k
  simp only [metric_apply, multiplier_apply, realRows_basis, realRows_cast, cert.image]
  congr 1
  simpa only [Int.cast_sum, Int.cast_mul, Int.cast_natCast, mul_comm, mul_left_comm, mul_assoc]
    using congrArg (fun z : ℤ => (z : ℝ)) (cert.columns k)

/-- Every real target realizing the original work data strictly exceeds the squared budget. -/
theorem adjoint_sound [Fintype I] [Fintype J] [Fintype K] (cert : Adjoint T b C w m ν δ q r y)
    {v : K → ℝ} (hv : Feasible T b v) : (ν : ℝ) / δ < squaredCurl C w m v := by
  have hm : 0 < (m : ℝ) := by exact_mod_cast cert.metric_pos
  have hδ : 0 < (δ : ℝ) := by exact_mod_cast cert.budget_pos
  have he : 0 < (intEnergy w r : ℝ) := by exact_mod_cast cert.positive
  have hstrict : (ν : ℝ) * m * (intEnergy w r : ℝ) < (intPairing y b : ℝ) ^ 2 * δ := by
    exact_mod_cast cert.strict
  have lower := WorkCurlBudget.lower_product (metric_psd w m) (adjoint_equilibrated cert) hv
  have normalized : ((intPairing y b : ℝ) / m) ^ 2 ≤
      ((intEnergy w r : ℝ) / m) * squaredCurl C w m v := by
    simpa only [WorkCurlBudget.energy, metric_apply, multiplier_apply, realRows_cast, cert.image,
      squaredCurl, intEnergy, intPairing, Int.cast_sum, Int.cast_mul, Int.cast_pow, Int.cast_natCast,
      ← sq] using lower
  have strict : (ν : ℝ) / δ * ((intEnergy w r : ℝ) / m) < ((intPairing y b : ℝ) / m) ^ 2 := by
    rw [div_mul_div_comm, div_pow, div_lt_div_iff₀ (mul_pos hδ hm) (sq_pos_of_pos hm)]
    calc
      _ = ((ν : ℝ) * m * (intEnergy w r : ℝ)) * m := by ring
      _ < ((intPairing y b : ℝ) ^ 2 * δ) * m := mul_lt_mul_of_pos_right hstrict hm
      _ = _ := by ring
  exact lt_of_mul_lt_mul_right
    (strict.trans_le (by simpa only [mul_comm ((intEnergy w r : ℝ) / m)] using normalized))
    (div_pos he hm).le

/-- An external physical Gram represents the supplied metric factor on all target fields. -/
def GramBinding [Fintype I] [Fintype K] (G : BilinForm ℝ (K → ℝ)) (C : I → K → ℤ)
    (w : I → ℕ) (m : ℕ) : Prop := ∀ v, G v v = squaredCurl C w m v

/-- Equality of the original Gram entries with the factored entries binds the metric
on arbitrary real fields. -/
theorem gramBinding_of_entries [Fintype I] [Fintype K] {G : BilinForm ℝ (K → ℝ)}
    (entries : ∀ k l, G (Pi.basisFun ℝ K k) (Pi.basisFun ℝ K l) =
      (∑ i, (w i : ℝ) * ((C i k : ℝ) * (C i l : ℝ))) / m) : GramBinding G C w m := by
  have h : G = (metric w m).compl₁₂ (realRows C) (realRows C) := by
    apply LinearMap.BilinForm.ext_basis (Pi.basisFun ℝ K)
    intro k l
    simpa only [LinearMap.compl₁₂_apply, metric_apply, realRows_basis] using entries k l
  intro v
  simp only [h, LinearMap.compl₁₂_apply, metric_apply, squaredCurl, sq]

theorem primal_sound_of_gram [Fintype I] [Fintype K] {G : BilinForm ℝ (K → ℝ)}
    (binding : GramBinding G C w m) (cert : Primal T b C w m ν δ x d p) :
    Feasible T b (represented x d) ∧ G (represented x d) (represented x d) ≤ (ν : ℝ) / δ := by
  rw [binding]
  exact primal_sound cert

theorem adjoint_sound_of_gram [Fintype I] [Fintype J] [Fintype K] {G : BilinForm ℝ (K → ℝ)}
    (binding : GramBinding G C w m) (cert : Adjoint T b C w m ν δ q r y)
    {v : K → ℝ} (hv : Feasible T b v) : (ν : ℝ) / δ < G v v := by
  rw [binding]
  exact adjoint_sound cert hv

end Max.CurlBudgetCertificate

/-- info: 'Max.CurlBudgetCertificate.primal_sound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Max.CurlBudgetCertificate.primal_sound

/-- info: 'Max.CurlBudgetCertificate.adjoint_equilibrated' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Max.CurlBudgetCertificate.adjoint_equilibrated

/-- info: 'Max.CurlBudgetCertificate.adjoint_sound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Max.CurlBudgetCertificate.adjoint_sound

/-- info: 'Max.CurlBudgetCertificate.gramBinding_of_entries' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Max.CurlBudgetCertificate.gramBinding_of_entries

/-- info: 'Max.CurlBudgetCertificate.primal_sound_of_gram' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Max.CurlBudgetCertificate.primal_sound_of_gram

/-- info: 'Max.CurlBudgetCertificate.adjoint_sound_of_gram' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Max.CurlBudgetCertificate.adjoint_sound_of_gram

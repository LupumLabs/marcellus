import Max.Hypotheses.Electrostatics.RepresentedKernel

/-! # A common test for the two angular supports

Two bounded diagonal polynomials have a product of controlled area.
As a consequence, an exact rule must exhibit a large change under
radial extension on a single nonnegative polynomial vanishing on both
angular supports. Here extension is applied to the entire product.
-/

namespace Max.Hypotheses.Electrostatics.SpherePolynomial.RepresentedKernel

set_option autoImplicit false
noncomputable section

open MeasureTheory Module

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V]
  {ι κ : Type*} [Fintype ι] [Fintype κ] {j q : ℕ}

/-- Unit nodes as points in the domain of a restriction. -/
abbrev UnitNode (V : Type*) [NormedAddCommGroup V] := {x : V // ‖x‖ = 1}

def sample (y : ι → UnitNode V) (q : ℕ) :
    restrictions V q →ₗ[ℝ] (ι → ℝ) :=
  (LinearMap.funLeft ℝ ℝ y).domRestrict (restrictions V q)

/-- The rank is the number of independent evaluations, allowing repeated
or otherwise redundant nodes. -/
def sampleRank (y : ι → UnitNode V) (q : ℕ) : ℕ :=
  finrank ℝ (LinearMap.range (sample y q))

omit [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V] in
theorem sampleRank_le (y : ι → UnitNode V) (q : ℕ) :
    sampleRank y q ≤ Fintype.card ι := by
  simpa only [sampleRank, finrank_pi] using Submodule.finrank_le (LinearMap.range (sample y q))

omit [Fintype ι] in
/-- The area deficit is exactly the normalized sample rank. -/
theorem sample_witness (dim : finrank ℝ V = 3) (y : ι → UnitNode V) (q : ℕ) :
    ∃ Q ∈ space V (q+q), (∀ x, ‖x‖ = 1 → 0 ≤ Q x ∧ Q x ≤ 1) ∧
      (∀ i, Q (y i).val = 0) ∧
      (⨍ x, Q x.val ∂(volume : Measure V).toSphere) =
        1 - (sampleRank y q : ℝ) / ((q:ℝ)+1)^2 := by
  haveI := (restrictions_dimension dim q).1
  let A := sample y q
  obtain ⟨Q, hQ, hb, hz, ha⟩ := witness_of_injection (V := V) (m := q) (E := A.ker)
    dim A.ker.subtype A.ker.subtype_injective
  refine ⟨Q, hQ, hb, fun i => hz (y i) (fun a => ?_), ?_⟩
  · exact congrFun (LinearMap.mem_ker.mp a.property) i
  · have hd := A.finrank_range_add_finrank_ker
    rw [restrictions_finrank dim] at hd
    have eq : (sampleRank y q : ℝ) + finrank ℝ A.ker = ((q:ℝ)+1)^2 := by
      unfold sampleRank
      exact_mod_cast hd
    rw [ha, eq_sub_of_add_eq' eq, sub_div, div_self (by positivity)]

private theorem product_area (dim : finrank ℝ V = 3)
    {F Q : V → ℝ} (hF : F ∈ space V q) (hQ : Q ∈ space V q)
    (bF : ∀ x, ‖x‖ = 1 → 0 ≤ F x ∧ F x ≤ 1)
    (bQ : ∀ x, ‖x‖ = 1 → 0 ≤ Q x ∧ Q x ≤ 1) :
    (⨍ x, F x.val ∂(volume : Measure V).toSphere) +
      (⨍ x, Q x.val ∂(volume : Measure V).toSphere) - 1 ≤
        ⨍ x, F x.val * Q x.val ∂(volume : Measure V).toSphere := by
  let e := (stdOrthonormalBasis ℝ V).reindex (finCongr dim)
  obtain ⟨n, _, p, _, unit, _, _, w, pos, mass, rule⟩ := exists_area_quadrature e 0 (q+q)
  rw [← rule _ (mono (Nat.le_add_right q q) hF), ← rule _ (mono (Nat.le_add_right q q) hQ)]
  change _ ≤ ⨍ x, (F * Q) x.val ∂(volume : Measure V).toSphere
  rw [← rule _ (mul_mem hF hQ), ← mass, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
  refine Finset.sum_le_sum fun i _ => ?_
  have h := mul_nonneg (pos i).le (mul_nonneg
    (sub_nonneg.mpr (bF _ (unit i)).2) (sub_nonneg.mpr (bQ _ (unit i)).2))
  rw [Pi.mul_apply]
  linarith

omit [Fintype ι] [Fintype κ] in
/-- For two arbitrary sets of nodes, a product vanishing on both has
average at least one minus the sum of their normalized ranks. -/
theorem joint_witness (dim : finrank ℝ V = 3)
    (x : κ → UnitNode V) (y : ι → UnitNode V) (q : ℕ) :
    ∃ F ∈ space V (q+q), ∃ Q ∈ space V (q+q),
      (∀ z, ‖z‖ = 1 → 0 ≤ F z ∧ F z ≤ 1) ∧
      (∀ z, ‖z‖ = 1 → 0 ≤ Q z ∧ Q z ≤ 1) ∧
      (∀ i, F (x i).val = 0) ∧ (∀ i, Q (y i).val = 0) ∧
      1 - ((sampleRank x q : ℝ) + sampleRank y q) / ((q:ℝ)+1)^2 ≤
        ⨍ z, F z.val * Q z.val ∂(volume : Measure V).toSphere := by
  obtain ⟨F, hF, bF, zF, aF⟩ := sample_witness dim x q
  obtain ⟨Q, hQ, bQ, zQ, aQ⟩ := sample_witness dim y q
  refine ⟨F, hF, Q, hQ, bF, bQ, zF, zQ, ?_⟩
  have h := product_area dim hF hQ bF bQ
  rw [aF, aQ] at h
  rw [add_div]
  linarith

omit [Fintype ι] in
/-- A prescribed outer annihilator guarantees the full dimension of
its multiples in the lower bound for the product average. -/
theorem kernel_witness (dim : finrank ℝ V = 3) {p : V → ℝ} (hp : p ∈ space V j)
    (active : ¬ ∀ x, ‖x‖ = 1 → p x = 0) (y : ι → UnitNode V) (k : ℕ) :
    ∃ F ∈ space V (j+k+(j+k)), ∃ Q ∈ space V (j+k+(j+k)),
      (∀ z, ‖z‖ = 1 → 0 ≤ F z ∧ F z ≤ 1) ∧
      (∀ z, ‖z‖ = 1 → 0 ≤ Q z ∧ Q z ≤ 1) ∧
      (∀ z, ‖z‖ = 1 → p z = 0 → F z = 0) ∧ (∀ i, Q (y i).val = 0) ∧
      (((k:ℝ)+1)^2 - sampleRank y (j+k)) / ((j:ℝ)+k+1)^2 ≤
        ⨍ z, F z.val * Q z.val ∂(volume : Measure V).toSphere := by
  obtain ⟨F, hF, bF, zF, aF⟩ := bounded_witness dim hp active k
  obtain ⟨Q, hQ, bQ, zQ, aQ⟩ := sample_witness dim y (j+k)
  refine ⟨F, hF, Q, hQ, bF, bQ, zF, zQ, ?_⟩
  have h := product_area dim hF hQ bF bQ
  rw [aF, aQ, Nat.cast_add] at h
  rw [sub_div]
  linarith

/-- Exact evaluation on the two shells for the specified angular
extension operator T. The weights already include the shell masses. -/
def Rule (x : κ → UnitNode V) (y : ι → UnitNode V) (w : κ → ℝ) (v : ι → ℝ)
    (T : (V → ℝ) → V → ℝ) (D : ℕ) : Prop :=
  ∀ g ∈ space V D, (∑ i, w i * g (x i).val) + (∑ i, v i * T g (y i).val) =
    ⨍ z, g z.val ∂(volume : Measure V).toSphere

variable {x : κ → UnitNode V} {y : ι → UnitNode V} {w : κ → ℝ} {v : ι → ℝ}
  {T : (V → ℝ) → V → ℝ} {D : ℕ}

private theorem response (rule : Rule x y w v T D) (budget : 4*q ≤ D)
    {F Q : V → ℝ} (hF : F ∈ space V (q+q)) (hQ : Q ∈ space V (q+q))
    (zero : ∀ i, F (x i).val = 0) :
    (∑ i, v i * T (F * Q) (y i).val) =
      ⨍ z, F z.val * Q z.val ∂(volume : Measure V).toSphere := by
  have h := rule (F * Q) (mono (by omega) (mul_mem hF hQ))
  simpa only [Pi.mul_apply, zero, zero_mul, mul_zero, Finset.sum_const_zero, zero_add] using h

/-- A rank deficit forces a large extension on bounded data that
vanish on both angular supports. -/
theorem rank_response (dim : finrank ℝ V = 3)
    (rule : Rule x y w v T D) (budget : 4*q ≤ D) :
    ∃ F ∈ space V (q+q), ∃ Q ∈ space V (q+q),
      (∀ z, ‖z‖ = 1 → 0 ≤ F z ∧ F z ≤ 1) ∧
      (∀ z, ‖z‖ = 1 → 0 ≤ Q z ∧ Q z ≤ 1) ∧
      (∀ i, F (x i).val = 0) ∧ (∀ i, Q (y i).val = 0) ∧
      1 - ((sampleRank x q : ℝ) + sampleRank y q) / ((q:ℝ)+1)^2 ≤
        ∑ i, v i * T (F * Q) (y i).val := by
  obtain ⟨F, hF, Q, hQ, bF, bQ, zF, zQ, h⟩ := joint_witness dim x y q
  exact ⟨F, hF, Q, hQ, bF, bQ, zF, zQ, h.trans_eq (response rule budget hF hQ zF).symm⟩

/-- In the low-degree regime, few inner sites force a response above
one half. The argument is independent of the operator and weights. -/
theorem kernel_response (dim : finrank ℝ V = 3) (rule : Rule x y w v T D)
    (budget : 4*q ≤ D) {p : V → ℝ} (hp : p ∈ space V j)
    (active : ¬ ∀ z, ‖z‖ = 1 → p z = 0) (zeros : ∀ i, p (x i).val = 0)
    (low : 8*j ≤ q) (few : 4*Fintype.card ι ≤ (q+1)^2) :
    ∃ F ∈ space V (q+q), ∃ Q ∈ space V (q+q),
      (∀ z, ‖z‖ = 1 → 0 ≤ F z ∧ F z ≤ 1) ∧
      (∀ z, ‖z‖ = 1 → 0 ≤ Q z ∧ Q z ≤ 1) ∧
      (∀ i, F (x i).val = 0) ∧ (∀ i, Q (y i).val = 0) ∧
      1 / 2 < ∑ i, v i * T (F * Q) (y i).val := by
  have he : j + (q-j) = q := by omega
  have wit := kernel_witness dim hp active y (q-j)
  rw [he, ← Nat.cast_add, he] at wit
  obtain ⟨F, hF, Q, hQ, bF, bQ, zF, zQ, bound⟩ := wit
  have zero i := zF _ (x i).property (zeros i)
  refine ⟨F, hF, Q, hQ, bF, bQ, zero, zQ, ?_⟩
  rw [response rule budget hF hQ zero]
  refine lt_of_lt_of_le ((lt_div_iff₀ (by positivity)).mpr ?_) bound
  have hn : 4 * (sampleRank y q : ℝ) ≤ ((q:ℝ)+1)^2 := by
    exact_mod_cast (Nat.mul_le_mul_left 4 (sampleRank_le y q)).trans few
  have hk : 7 * ((q:ℝ)+1) < 8 * (((q-j:ℕ):ℝ)+1) := by
    exact_mod_cast (show 7*(q+1) < 8*((q-j)+1) by omega)
  have hs := pow_lt_pow_left₀ hk (by positivity) (show 2 ≠ 0 by decide)
  nlinarith [sq_nonneg ((q:ℝ)+1)]

end
end Max.Hypotheses.Electrostatics.SpherePolynomial.RepresentedKernel

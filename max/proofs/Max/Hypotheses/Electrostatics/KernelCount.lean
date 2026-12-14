import Max.Hypotheses.Electrostatics.KernelPowers
import Max.Hypotheses.Electrostatics.KernelReflection
import Max.Hypotheses.Electrostatics.RepresentedKernelRim

/-! # From harmonic-layer estimates to counts

This is a conditional reduction. The two remaining analytic estimates
on the orthogonal decomposition are explicit in `LayerEstimates`.
The conclusion counts independent outer evaluations even with repetitions.
-/

namespace Max.Hypotheses.Electrostatics.SpherePolynomial.RepresentedKernel

set_option autoImplicit false
noncomputable section

open Real MeasureTheory Module

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V]
  {ι κ : Type*} [Fintype ι] [Fintype κ] {j q m : ℕ}

def evaluate (x : κ → UnitNode V) (w : κ → ℝ) (g : V → ℝ) : ℝ :=
  ∑ i, w i * g (x i).val

/-- Degree zero denotes constants. Higher degrees are area-orthogonal differences. -/
def HarmonicLayer : ℕ → (V → ℝ) → Prop
  | 0 => fun f => f ∈ space V 0
  | n+1 => Band.Layer n

theorem HarmonicLayer.mem {n : ℕ} {f : V → ℝ} (hf : HarmonicLayer n f) : f ∈ space V n := by
  cases n with
  | zero => exact hf
  | succ n => exact (show Band.Layer n f from hf).1

theorem decompose (dim : finrank ℝ V = 3) {b : ℕ} {f : V → ℝ} (hf : f ∈ space V b) :
    ∃ g : Fin (b+1) → V → ℝ, (∀ i, HarmonicLayer i.val (g i)) ∧ ∑ i, g i = f := by
  induction b generalizing f with
  | zero => exact ⟨fun _ => f, fun i => by fin_cases i; exact hf, by simp⟩
  | succ n ih =>
    obtain ⟨a, ha, h⟩ := split_layer dim hf
    obtain ⟨g, hg, sum⟩ := ih ha
    refine ⟨Fin.snoc (α := fun _ => V → ℝ) g (f-a), ?_, ?_⟩
    · intro i
      cases i using Fin.lastCases with
      | last => rw [Fin.snoc_last]; exact h
      | cast i => rw [Fin.snoc_castSucc]; exact hg i
    · rw [Fin.sum_univ_castSucc]
      simp only [Fin.snoc_castSucc, Fin.snoc_last, sum, add_sub_cancel]

private theorem layer_properties {T : (V → ℝ) →ₗ[ℝ] (V → ℝ)} {t : ℝ}
    (rad : Radial T (exp (-t)) m) {b : ℕ} (hb : b ≤ m)
    {f : V → ℝ} (hf : HarmonicLayer b f) :
    f ∈ space V (2*m) ∧ (b ≠ 0 → (⨍ z, f z.val ∂(volume : Measure V).toSphere) = 0) ∧
    ∀ z, ‖z‖ = 1 → T f z = exp (-(t*b)) * f z := by
  cases b with
  | zero =>
    change f ∈ space V 0 at hf
    refine ⟨mono (by omega) hf, by simp, ?_⟩
    rw [space, pow_zero] at hf
    obtain ⟨a, rfl⟩ := Submodule.mem_one.mp hf
    intro z hz
    simp [Algebra.algebraMap_eq_smul_one, rad.one ⟨z,hz⟩]
  | succ b =>
    change Band.Layer b f at hf
    refine ⟨mono (by omega) hf.1, fun _ => ?_, fun z hz => ?_⟩
    · simpa [Band.pair] using hf.2 (fun _ => 1) (const_mem 1)
    · rw [show -(t*↑(b+1 : ℕ)) = ↑(b+1 : ℕ)*(-t) by ring, Real.exp_nat_mul]
      exact rad.layer b hb _ hf ⟨z,hz⟩

/-- The layer data needed only for bounded products vanishing on both
supports. The final inequality tests powers of the shifted Laplacian. -/
def LayerEstimates (x : κ → UnitNode V) (y : ι → UnitNode V)
    (w : κ → ℝ) (m q : ℕ) (t : ℝ) : Prop :=
  ∀ F ∈ space V (q+q), ∀ Q ∈ space V (q+q),
    (∀ z, ‖z‖ = 1 → 0 ≤ F z ∧ F z ≤ 1) →
    (∀ z, ‖z‖ = 1 → 0 ≤ Q z ∧ Q z ≤ 1) →
    (∀ i, F (x i).val = 0) → (∀ i, Q (y i).val = 0) →
    ∀ g : Fin (4*q+1) → V → ℝ, (∀ i, HarmonicLayer i.val (g i)) → (∑ i, g i) = F * Q →
      PairingBounds (fun i => evaluate x w (g i)) (fun i => i.val + 1/2) t ↑(m/2 : ℕ)

variable {x : κ → UnitNode V} {y : ι → UnitNode V} {w : κ → ℝ} {v : ι → ℝ}
  {T : (V → ℝ) →ₗ[ℝ] (V → ℝ)} {t : ℝ}

omit [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V] in
theorem eval_sum {α : Type*} [Fintype α] {g : α → V → ℝ} {f : V → ℝ}
    (eq : ∀ z, ‖z‖ = 1 → ∑ i, g i z = f z) (x : κ → UnitNode V) (w : κ → ℝ) :
    ∑ i, evaluate x w (g i) = evaluate x w f := by
  unfold evaluate
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun i _ => by rw [← Finset.mul_sum, eq _ (x i).property]

omit [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V] in
theorem eval_layer {g f : V → ℝ} {a : ℝ}
    (eq : ∀ z, ‖z‖ = 1 → f z = a * g z) (x : κ → UnitNode V) (w : κ → ℝ) :
    a * evaluate x w g = evaluate x w f := by
  unfold evaluate
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ => by rw [eq _ (x i).property, mul_left_comm]

private theorem response (dim : finrank ℝ V = 3) (rule : Rule x y w v T (2*m)) (pos : ∀ i, 0 ≤ w i)
    (rad : Radial T (exp (-t)) m) (size : 0 < q) (scale : 2^17*q ≤ m)
    (layers : LayerEstimates x y w m q t)
    {F Q : V → ℝ} (hF : F ∈ space V (q+q)) (hQ : Q ∈ space V (q+q))
    (bF : ∀ z, ‖z‖ = 1 → 0 ≤ F z ∧ F z ≤ 1) (bQ : ∀ z, ‖z‖ = 1 → 0 ≤ Q z ∧ Q z ≤ 1)
    (zF : ∀ i, F (x i).val = 0) (zQ : ∀ i, Q (y i).val = 0) :
    evaluate y v (T (F * Q)) < 1/2 := by
  have hdeg : F * Q ∈ space V (4*q) := mono (by omega) (mul_mem hF hQ)
  obtain ⟨g, hg, sumg⟩ := decompose dim hdeg
  have h (i : Fin (4*q+1)) := layer_properties rad (show i.val ≤ m by omega) (hg i)
  have eig i := (h i).2.2
  have eq (z : V) (_ : ‖z‖ = 1) : ∑ i, g i z = (F * Q) z := by
    rw [← Finset.sum_apply, sumg]
  have lin (z : V) (_ : ‖z‖ = 1) : ∑ i, T (g i) z = T (F * Q) z := by
    rw [← Finset.sum_apply, ← map_sum, sumg]
  have hp := rad.positive _ (mono (by omega) hdeg)
    (fun z hz => mul_nonneg (bF z hz).1 (bQ z hz).1)
  obtain ⟨energy, words⟩ := layers F hF Q hQ bF bQ zF zQ g hg sumg
  have ht : 0 ≤ t := neg_nonpos.mp (Real.exp_le_one_iff.mp rad.radius.2)
  have width : 8192 * (4 * (q : ℝ) + 1/2) ≤ ↑(m/2 : ℕ) := by
    have h : (65536:ℝ)*q ≤ ↑(m/2 : ℕ) := by exact_mod_cast (show 65536*q ≤ m/2 by omega)
    have hq : (1:ℝ) ≤ q := by exact_mod_cast size
    linarith
  have sum (x : κ → UnitNode V) (w : κ → ℝ) :
      (∑ i, exp (-(t*i.val)) * evaluate x w (g i)) = evaluate x w (T (F * Q)) :=
    (Finset.sum_congr rfl fun i _ => eval_layer (eig i) x w).trans (eval_sum lin x w)
  rw [← eval_sum lin y v, Finset.sum_congr rfl (fun i _ => (eval_layer (eig i) y v).symm)]
  apply response_lt_half ht width (c := fun i => evaluate x w (g i)) _ _ _ _ energy words
  · rw [eval_sum eq]
    simp [evaluate, zF]
  · rw [eval_sum eq]
    simp [evaluate, zQ]
  · intro i hi
    rw [eval_layer (eig i)]
    exact (rule (g i) (h i).1).trans ((h i).2.1 hi)
  · rw [sum]
    exact le_trans (by norm_num : -(3/8:ℝ) ≤ 0)
      (Finset.sum_nonneg fun i _ => mul_nonneg (pos i) (hp (x i)))

/-- The direct dimension bound does not require choosing an annihilator. -/
theorem rank_bound_at_cutoff [Nonempty ι] (dim : finrank ℝ V = 3)
    (rule : Rule x y w v T (2*m)) (pos : ∀ i, 0 ≤ w i) (rad : Radial T (exp (-t)) m)
    (layers : LayerEstimates x y w m (m/2^17) t) :
    (m/2^17+1)^2 < 2 * (sampleRank x (m/2^17) + Fintype.card ι) := by
  let q := m/2^17
  change (q+1)^2 < 2 * (sampleRank x q + Fintype.card ι)
  have scale : 2^17*q ≤ m := Nat.mul_div_le _ _
  by_cases hs : q = 0
  · have := Fintype.card_pos (α := ι)
    rw [hs]
    omega
  obtain ⟨F, hF, Q, hQ, bF, bQ, zF, zQ, lower⟩ :=
    rank_response dim rule (q := q) (by omega)
  have upper := response dim rule pos rad (Nat.pos_of_ne_zero hs) scale layers hF hQ bF bQ zF zQ
  have h : 1/2 < ((sampleRank x q : ℝ) + sampleRank y q) / ((q:ℝ)+1)^2 := by
    unfold evaluate at upper
    linarith only [upper, lower]
  have h' := (lt_div_iff₀ (by positivity)).mp h
  have hcard : (sampleRank y q : ℝ) ≤ Fintype.card ι := by exact_mod_cast sampleRank_le y q
  exact_mod_cast (show ((q:ℝ)+1)^2 < 2 * ((sampleRank x q:ℝ) + Fintype.card ι) by linarith)

theorem scale_rank_bound {n : ℕ} (count : (m/2^17+1)^2 < 2*n) :
    (m+1)^2 < 2^35 * n := by
  calc
    _ ≤ (2^17 * (m/2^17+1))^2 := Nat.pow_le_pow_left (by omega) _
    _ < _ := by rw [mul_pow]; omega

theorem rank_bound [Nonempty ι] (dim : finrank ℝ V = 3)
    (rule : Rule x y w v T (2*m)) (pos : ∀ i, 0 ≤ w i) (rad : Radial T (exp (-t)) m)
    (layers : LayerEstimates x y w m (m/2^17) t) :
    (m+1)^2 < 2^35 * (sampleRank x (m/2^17) + Fintype.card ι) :=
  scale_rank_bound (rank_bound_at_cutoff dim rule pos rad layers)

/-- A low-degree annihilator forces quadratic inner support. -/
theorem kernel_bound [Nonempty ι] (dim : finrank ℝ V = 3)
    (rule : Rule x y w v T (2*m)) (pos : ∀ i, 0 ≤ w i) (rad : Radial T (exp (-t)) m)
    (layers : LayerEstimates x y w m (m/2^17) t)
    {p : V → ℝ} (hp : p ∈ space V j)
    (active : ¬ ∀ z, ‖z‖ = 1 → p z = 0) (zero : ∀ i, p (x i).val = 0)
    (low : 8*j ≤ m/2^17) : (m/2^17+1)^2 < 4*Fintype.card ι := by
  by_contra! few
  have hq : 0 < m/2^17 := by
    by_contra! h
    rw [Nat.eq_zero_of_le_zero h] at few
    have := Fintype.card_pos (α := ι)
    omega
  obtain ⟨F, hF, Q, hQ, bF, bQ, zF, zQ, lower⟩ :=
    kernel_response dim rule (by omega) hp active zero low few
  exact (response dim rule pos rad hq (Nat.mul_div_le _ _) layers hF hQ bF bQ zF zQ).not_ge lower.le

end
end Max.Hypotheses.Electrostatics.SpherePolynomial.RepresentedKernel

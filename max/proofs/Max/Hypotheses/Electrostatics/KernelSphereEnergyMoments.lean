import Max.Hypotheses.Electrostatics.KernelSphereEnergyOperator
import Max.Hypotheses.Electrostatics.KernelCount

/-! # Layer densities of the two atomic functionals -/

namespace Max.Hypotheses.Electrostatics.SpherePolynomial.RepresentedKernel.SphereEnergy

set_option autoImplicit false
noncomputable section

open MeasureTheory Module Finset

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V]
  {m n b : ℕ}

variable {ι κ : Type*} [Fintype ι] [Fintype κ]
  {x : κ → UnitNode V} {y : ι → UnitNode V} {w : κ → ℝ} {v : ι → ℝ}
  {T : (V → ℝ) →ₗ[ℝ] (V → ℝ)} {r : ℝ}

def moment (dim : finrank ℝ V = 3) (x : κ → UnitNode V) (w : κ → ℝ) (n : ℕ) :
    restrictions V n :=
  ∑ i, w i • kernel dim n (x i)

theorem inner_moment (dim : finrank ℝ V = 3) (x : κ → UnitNode V) (w : κ → ℝ)
    (f : restrictions V n) : inner ℝ (moment dim x w n) f = ∑ i, w i * f.val (x i) := by
  simp only [moment, sum_inner, real_inner_smul_left, reproduce]

def step (dim : finrank ℝ V = 3) (x : κ → UnitNode V) (w : κ → ℝ) :
    (n : ℕ) → restrictions V n
  | 0 => moment dim x w 0
  | n+1 => moment dim x w (n+1) - up (Nat.le_succ n) (moment dim x w n)

def modes (dim : finrank ℝ V = 3) (x : κ → UnitNode V) (w : κ → ℝ) (b n : ℕ) :
    restrictions V b :=
  if h : n ≤ b then up h (step dim x w n) else 0

theorem modes_sum (dim : finrank ℝ V = 3) (x : κ → UnitNode V) (w : κ → ℝ) (h : n ≤ b) :
    ∑ i ∈ Icc 0 n, modes dim x w b i = up h (moment dim x w n) := by
  induction n with
  | zero => simp [modes, step]
  | succ n ih =>
    rw [sum_Icc_succ_top (by omega), ih (by omega), modes, dif_pos h, step, map_sub]
    exact add_sub_cancel _ _

theorem step_orth (dim : finrank ℝ V = 3) (x : κ → UnitNode V) (w : κ → ℝ)
    (h : n < b) (f : restrictions V n) :
    inner ℝ (up h.le f) (step dim x w b) = 0 := by
  cases b with
  | zero => omega
  | succ b =>
    rw [real_inner_comm, step, inner_sub_left, inner_moment]
    change _ - inner ℝ (moment dim x w b) (up (show n ≤ b by omega) f) = 0
    rw [inner_moment]
    exact sub_self _

theorem modes_orth (dim : finrank ℝ V = 3) (x : κ → UnitNode V) (w : κ → ℝ)
    {i j : ℕ} (hi : i ≤ b) (hj : j ≤ b) (ne : i ≠ j) :
    inner ℝ (modes dim x w b i) (modes dim x w b j) = 0 := by
  rw [modes, dif_pos hi, modes, dif_pos hj]
  rcases ne.lt_or_gt with h | h
  · exact step_orth dim x w h _
  · rw [real_inner_comm]
    exact step_orth dim x w h _

theorem modes_op_orth (dim : finrank ℝ V = 3) (x : κ → UnitNode V) (w : κ → ℝ)
    (y : ι → UnitNode V) (v : ι → ℝ) {i j : ℕ}
    (hi : i ≤ 2*m) (hj : j ≤ 2*m) (ne : i ≠ j) :
    inner ℝ (modes dim x w (2*m) i) (op dim m (modes dim y v (2*m) j)) = 0 := by
  rw [modes, dif_pos hi, modes, dif_pos hj]
  rcases ne.lt_or_gt with h | h
  · exact op_orth dim hi _ (step_orth dim y v h) _
  · rw [← op_self, real_inner_comm]
    exact op_orth dim hj _ (step_orth dim x w h) _

theorem step_eval (dim : finrank ℝ V = 3) (x : κ → UnitNode V) (w : κ → ℝ)
    {g : V → ℝ} (hg : Band.Layer n g) :
    inner ℝ (step dim x w (n+1)) (restrict hg.1) = evaluate x w g := by
  rw [step, inner_sub_left, inner_moment]
  have zero : inner ℝ (up (Nat.le_succ n) (moment dim x w n)) (restrict hg.1) = 0 := by
    rw [real_inner_comm]
    obtain ⟨_, a, ha, rfl⟩ := moment dim x w n
    exact hg.2 _ ha
  rw [zero, sub_zero]
  rfl

theorem step_balance (dim : finrank ℝ V = 3)
    (layers : Multipliers T r (2*m))
    (rule : Rule x y w v T (2*m)) (h : n < 2*m) :
    step dim x w (n+1) = -(r^(n+1)) • step dim y v (n+1) := by
  let f := step dim x w (n+1) + r^(n+1) • step dim y v (n+1)
  have orth (a : restrictions V n) : inner ℝ (up (Nat.le_succ n) a) f = 0 := by
    unfold f
    rw [inner_add_right, real_inner_smul_right,
      step_orth dim x w (Nat.lt_succ_self n), step_orth dim y v (Nat.lt_succ_self n)]
    simp
  suffices f = 0 by
    rw [neg_smul]
    exact eq_neg_of_add_eq_zero_left this
  apply (inner_self_eq_zero (𝕜 := ℝ)).mp
  obtain ⟨g, hg, eq⟩ : ∃ g, ∃ hg : g ∈ space V (n+1), restrict hg = f := by
    obtain ⟨_, g, hg, he⟩ := f
    exact ⟨g, hg, Subtype.ext he⟩
  have layer : Band.Layer n g := by
    refine ⟨hg, fun a ha => ?_⟩
    have z := orth (restrict ha)
    rw [← eq, real_inner_comm] at z
    exact z
  have zero : (⨍ z, g z.val ∂(volume : Measure V).toSphere) = 0 := by
    simpa [Band.pair] using layer.2 (fun _ => 1) (const_mem 1)
  have bal := rule g (mono h hg)
  rw [zero] at bal
  rw [← eq]
  conv_lhs => lhs; rw [eq]
  unfold f
  rw [inner_add_left, real_inner_smul_left, step_eval dim x w layer, step_eval dim y v layer]
  unfold evaluate
  rw [mul_sum]
  refine Eq.trans ?_ bal
  congr 1
  exact sum_congr rfl fun i _ => by rw [layers n h g layer, mul_left_comm]

theorem modes_balance (dim : finrank ℝ V = 3)
    (layers : Multipliers T r (2*m))
    (rule : Rule x y w v T (2*m)) (h : n ∈ Icc 1 (2*m)) :
    modes dim x w (2*m) n = -(r^n) • modes dim y v (2*m) n := by
  obtain ⟨lo, hi⟩ := mem_Icc.mp h
  cases n with
  | zero => omega
  | succ n =>
    rw [modes, dif_pos hi, modes, dif_pos hi, step_balance dim layers rule hi, map_smul]

end
end Max.Hypotheses.Electrostatics.SpherePolynomial.RepresentedKernel.SphereEnergy

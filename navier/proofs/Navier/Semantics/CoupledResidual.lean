import Navier.Semantics.CoupledStock
import Navier.Semantics.ResidualQuadrature

/-! Affine-source reconstruction and conservative local residual budgets. -/

namespace Navier.Semantics.CoupledAmount

open Finset AmountComparison
open scoped NNReal

noncomputable section

variable {cells : ℕ} {Grain : Type*} [Fintype Grain]

/-- The field follows the prescribed affine rates; the stocks are their exact primitives. -/
structure Reconstruction (m : Model cells Grain) (h : ℝ) where
  initialStock : Grain → ℝ
  left : Grain → ℝ
  slope : Grain → ℝ
  field : ℝ → HybridModel.Field cells
  field_continuous : ∀ j, ContinuousOn (fun t => field t j) (Set.Icc 0 h)
  field_derivative : ∀ t ∈ Set.Ico 0 h, ∀ j,
    HasDerivWithinAt (fun u => field u j)
      (HybridModel.generator cells m.transport (field t) j +
        ∑ i, m.weight j i * (left i + t * slope i)) (Set.Ici t) t

namespace Reconstruction

variable {m : Model cells Grain} {h : ℝ}

def state (r : Reconstruction m h) (t : ℝ) : State cells Grain
  | .inl j => r.field t j
  | .inr i => r.initialStock i - t * r.left i - t ^ 2 / 2 * r.slope i

def mismatch (r : Reconstruction m h) (t : ℝ) (i : Grain) : ℝ :=
  r.left i + t * r.slope i - m.rate (r.state t) i

theorem state_continuous (r : Reconstruction m h) (p : Index cells Grain) :
    ContinuousOn (fun t => r.state t p) (Set.Icc 0 h) := by
  cases p with
  | inl j => exact r.field_continuous j
  | inr i => unfold state; fun_prop

theorem state_derivative (r : Reconstruction m h) (t : ℝ) (time : t ∈ Set.Ico 0 h)
    (p : Index cells Grain) :
    HasDerivWithinAt (fun u => r.state u p)
      (m.rhs (r.state t) p + m.exchange (r.mismatch t) p) (Set.Ici t) t := by
  cases p with
  | inl j =>
    convert! r.field_derivative t time j using 1
    simp only [Model.rhs, Model.exchange, mismatch, state, mul_sub, sum_sub_distrib,
      mul_add, sum_add_distrib]
    ring
  | inr i =>
    have stock := (((hasDerivAt_id t).mul_const (r.left i)).const_sub (r.initialStock i)).sub
      ((((hasDerivAt_id t).pow 2).div_const 2).mul_const (r.slope i))
    convert! stock.hasDerivWithinAt (s := Set.Ici t) using 1
    simp [Model.rhs, Model.exchange, mismatch]
    ring

/-- Curvature belongs to the rates evaluated on this reconstruction, including its own endpoint. -/
structure Curvature (r : Reconstruction m h) where
  first : ℝ → Grain → ℝ
  second : ℝ → Grain → ℝ
  cap : Grain → ℝ≥0
  continuous : ∀ i, ContinuousOn (fun t => m.rate (r.state t) i) (Set.Icc 0 h)
  derivative : ∀ i t, t ∈ Set.Ioo 0 h →
    HasDerivAt (fun u => m.rate (r.state u) i) (first t i) t
  derivative_second : ∀ i t, t ∈ Set.Ioo 0 h →
    HasDerivAt (fun u => first u i) (second t i) t
  bound : ∀ i t, t ∈ Set.Ioo 0 h → |second t i| ≤ cap i

def Curvature.envelope {r : Reconstruction m h} (c : r.Curvature) (i : Grain) (t : ℝ) : ℝ :=
  ResidualQuadrature.envelope (r.mismatch 0 i) (r.mismatch h i) h (c.cap i) t

def Curvature.budget {r : Reconstruction m h} (c : r.Curvature) (i : Grain) (t : ℝ) : ℝ :=
  ResidualQuadrature.budget (r.mismatch 0 i) (r.mismatch h i) h (c.cap i) t

def Curvature.endpoint {r : Reconstruction m h} (c : r.Curvature) (i : Grain) : ℝ :=
  h / 2 * (|r.mismatch 0 i| + |r.mismatch h i|) + h ^ 3 * c.cap i / 12

theorem Curvature.mismatch_bound {r : Reconstruction m h} (c : r.Curvature)
    (duration : 0 < h) (i : Grain) {t : ℝ} (time : t ∈ Set.Icc 0 h) :
    |r.mismatch t i| ≤ c.envelope i t := by
  unfold Curvature.envelope
  apply ResidualQuadrature.abs_le_envelope (f := fun u => r.mismatch u i)
    (f' := fun u => r.slope i - c.first u i)
    (f'' := fun u => -c.second u i) (c.cap i) duration
  · exact (continuousOn_const.add (continuousOn_id.mul_const _)).sub (c.continuous i)
  · intro u hu
    convert! (((hasDerivAt_id u).mul_const (r.slope i)).const_add (r.left i)).sub
      (c.derivative i u hu) using 1
    simp
  · intro u hu
    simpa using (c.derivative_second i u hu).const_sub (r.slope i)
  · intro u hu
    simpa using c.bound i u hu
  · exact time

theorem Curvature.budget_derivative {r : Reconstruction m h} (c : r.Curvature)
    (i : Grain) (t : ℝ) : HasDerivAt (c.budget i) (c.envelope i t) t :=
  ResidualQuadrature.budget_derivative _ _ _ _ _

theorem Curvature.budget_endpoint {r : Reconstruction m h} (c : r.Curvature)
    (duration : 0 ≤ h) (i : Grain) : c.budget i h = c.endpoint i :=
  ResidualQuadrature.budget_endpoint _ _ _ duration

theorem Curvature.budget_le_endpoint {r : Reconstruction m h} (c : r.Curvature)
    (duration : 0 < h) (i : Grain) {t : ℝ} (time : t ∈ Set.Icc 0 h) :
    c.budget i t ≤ c.endpoint i := by
  rw [← c.budget_endpoint duration.le i]
  exact ResidualQuadrature.budget_mono _ _ _ duration time ⟨duration.le, le_rfl⟩ time.2

theorem Curvature.residual_bound {r : Reconstruction m h} (c : r.Curvature)
    (duration : 0 < h) {t : ℝ} (time : t ∈ Set.Icc 0 h) :
    amount (m.exchange (r.mismatch t)) ≤ 2 * ∑ i, c.envelope i t := by
  apply (m.exchange_amount _).trans
  exact mul_le_mul_of_nonneg_left (sum_le_sum fun i _ => c.mismatch_bound duration i time)
    (by norm_num)

/-- Inherited error and both endpoint mismatches remain in the whole-segment estimate. -/
theorem Curvature.joint_error_bound [DecidableEq Grain] {r : Reconstruction m h}
    (c : r.Curvature) (tube : Tube m) (duration : 0 < h)
    {y : ℝ → State cells Grain} {E : ℝ}
    (continuous : ∀ p, ContinuousOn (fun t => y t p) (Set.Icc 0 h))
    (derivative : ∀ t ∈ Set.Ico 0 h, ∀ p,
      HasDerivWithinAt (fun u => y u p) (m.rhs (y t) p) (Set.Ici t) t)
    (inside : ∀ t ∈ Set.Ico 0 h, tube.Contains (r.state t) ∧ tube.Contains (y t))
    (initial : amount (r.state 0 - y 0) ≤ E) :
    ∀ t ∈ Set.Icc 0 h, amount (r.state t - y t) ≤ E + 2 * ∑ i, c.endpoint i := by
  have bound := tube.error_bound (B := fun t => E + 2 * ∑ i, c.budget i t)
    (D := fun t => 2 * ∑ i, c.envelope i t) r.state_continuous continuous r.state_derivative
    derivative inside (fun t ht => c.residual_bound duration ⟨ht.1, ht.2.le⟩)
    (by simpa [Curvature.budget, ResidualQuadrature.budget_zero] using initial) ?_ ?_
  · intro t ht
    exact (bound t ht).trans (add_le_add le_rfl (mul_le_mul_of_nonneg_left
      (sum_le_sum fun i _ => c.budget_le_endpoint duration i ht) (by norm_num)))
  · exact (continuousOn_finsetSum _ fun i _ =>
      (ResidualQuadrature.budget_continuous _ _ _ _).continuousOn).const_mul 2 |>.const_add E
  · intro t _
    exact (((HasDerivAt.fun_sum (u := univ) fun i _ => c.budget_derivative i t).const_mul 2).const_add E).hasDerivWithinAt

/-- The individual stock estimate consumes the same original residual budget. -/
theorem Curvature.stock_error_bound {r : Reconstruction m h} (c : r.Curvature)
    (tube : Tube m) (duration : 0 < h) (i : Grain) (correction : HybridModel.Field cells)
    {y : ℝ → State cells Grain} {E initialError : ℝ}
    (continuous : ContinuousOn (fun t => y t (.inr i)) (Set.Icc 0 h))
    (derivative : ∀ t ∈ Set.Ico 0 h,
      HasDerivWithinAt (fun u => y u (.inr i)) (m.rhs (y t) (.inr i)) (Set.Ici t) t)
    (inside : ∀ t ∈ Set.Ico 0 h, tube.Contains (r.state t) ∧ tube.Contains (y t))
    (remainder : ∀ t ∈ Set.Ico 0 h,
      amount (r.state t - fieldOnly (FieldSampling.evolve m.transport t correction) - y t) ≤ E)
    (initial : |r.state 0 (.inr i) - y 0 (.inr i)| ≤ initialError) :
    |r.state h (.inr i) - y h (.inr i)| ≤ initialError +
      (tube.bound i : ℝ) * m.inverseVolume *
        (FieldSampling.integralEnvelope m.transport (fun j => m.weight j i) correction h +
          h * ‖fun j => m.weight j i‖ * E) + c.endpoint i := by
  rw [← c.budget_endpoint duration.le i]
  apply tube.stock_segment_bound i correction duration.le (r.state_continuous (.inr i))
    continuous (fun t ht => r.state_derivative t ht (.inr i)) derivative inside remainder
    (defectRate := c.envelope i) ?_ initial (ResidualQuadrature.budget_zero _ _ _ _)
    (ResidualQuadrature.budget_continuous _ _ _ _).continuousOn
    (fun t _ => (c.budget_derivative i t).hasDerivWithinAt)
  intro t ht
  simpa [Model.exchange] using c.mismatch_bound duration i ⟨ht.1, ht.2.le⟩

end Reconstruction
end
end Navier.Semantics.CoupledAmount

/-- info: 'Navier.Semantics.CoupledAmount.Reconstruction.state_derivative' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Navier.Semantics.CoupledAmount.Reconstruction.state_derivative

/-- info: 'Navier.Semantics.CoupledAmount.Reconstruction.Curvature.mismatch_bound' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Navier.Semantics.CoupledAmount.Reconstruction.Curvature.mismatch_bound

/-- info: 'Navier.Semantics.CoupledAmount.Reconstruction.Curvature.budget_le_endpoint' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Navier.Semantics.CoupledAmount.Reconstruction.Curvature.budget_le_endpoint

/-- info: 'Navier.Semantics.CoupledAmount.Reconstruction.Curvature.residual_bound' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Navier.Semantics.CoupledAmount.Reconstruction.Curvature.residual_bound

/-- info: 'Navier.Semantics.CoupledAmount.Reconstruction.Curvature.joint_error_bound' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Navier.Semantics.CoupledAmount.Reconstruction.Curvature.joint_error_bound

/-- info: 'Navier.Semantics.CoupledAmount.Reconstruction.Curvature.stock_error_bound' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Navier.Semantics.CoupledAmount.Reconstruction.Curvature.stock_error_bound

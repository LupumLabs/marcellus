import Navier.Semantics.RadauHistoryContraction.Endpoint
import Mathlib.Analysis.Normed.Operator.Prod
import Mathlib.Analysis.InnerProductSpace.Adjoint

/-! Time-uniform stability of the ratio-two frozen Radau endpoint and its two
shifted wave differences. The physical norm is the maximum of the two local
state norms. Rectangular input and output maps act in their declared directions. -/

namespace Navier.Semantics.RadauHistoryContraction

set_option autoImplicit false

noncomputable section

/-- Input and observation contractions for the damped vector field.
For Hilbert ports `Port.ofAdjoint` takes a single input map and uses its adjoint as output. -/
structure Port (E P : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup P] [NormedSpace ℝ P] where
  input : P →L[ℝ] E
  output : E →L[ℝ] P
  input_norm : ‖input‖ ≤ 1
  output_norm : ‖output‖ ≤ 1

def Port.ofAdjoint {E P : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [CompleteSpace E] [NormedAddCommGroup P] [InnerProductSpace ℝ P] [CompleteSpace P]
    (B : P →L[ℝ] E) (hB : ‖B‖ ≤ 1) : Port E P :=
  ⟨B, ContinuousLinearMap.adjoint B, hB, (ContinuousLinearMap.adjoint.norm_map B).le.trans hB⟩

variable {L R P : Type*} [NormedAddCommGroup L] [NormedSpace ℝ L]
  [NormedAddCommGroup R] [NormedSpace ℝ R] [NormedAddCommGroup P] [NormedSpace ℝ P]

theorem Port.input_le (A : Port L P) (v : P) : ‖A.input v‖ ≤ ‖v‖ := by
  simpa only [one_mul] using A.input.le_of_opNorm_le A.input_norm v

theorem Port.output_le (A : Port L P) (x : L) : ‖A.output x‖ ≤ ‖x‖ := by
  simpa only [one_mul] using A.output.le_of_opNorm_le A.output_norm x

/-- The block-diagonal observation of both accepted outgoing waves. -/
def observation (A : Port L P) (B : Port R P) : L × R →L[ℝ] P × P :=
  A.output.prodMap B.output

theorem observation_le (A : Port L P) (B : Port R P) (x : L × R) :
    ‖observation A B x‖ ≤ ‖x‖ :=
  max_le_max (A.output_le x.1) (B.output_le x.2)

open ContinuousLinearMap (fst snd)

/-- State block of the eliminated macro map. The two off-diagonal coefficients
are the constant-input masses of the full step and the composed fine steps. -/
def physical (A : Port L P) (B : Port R P) (h : ℝ) : L × R →L[ℝ] L × R :=
  ((coarseRow h).decay • fst ℝ L R +
    (coarseRow h).mass • ((A.input.comp B.output).comp (snd ℝ L R))).prod
  ((fineRow h).decay • snd ℝ L R +
    (fineRow h).mass • ((B.input.comp A.output).comp (fst ℝ L R)))

def recentBlock (A : Port L P) (B : Port R P) (h : ℝ) : P × P →L[ℝ] L × R :=
  ((coarseRow h).recent • (A.input.comp (snd ℝ P P))).prod
    ((fineRow h).recent • (B.input.comp (fst ℝ P P)))

def olderBlock (A : Port L P) (B : Port R P) (h : ℝ) : P × P →L[ℝ] L × R :=
  (-((coarseRow h).older • (A.input.comp (snd ℝ P P)))).prod
    (-((fineRow h).older • (B.input.comp (fst ℝ P P))))

private theorem norm_scaled {a b M : ℝ} (ha : 0 ≤ a) (hab : a ≤ b)
    (v : L) (hv : ‖v‖ ≤ M) : ‖a • v‖ ≤ b*M := by
  rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg ha]
  exact (mul_le_mul_of_nonneg_left hv ha).trans
    (mul_le_mul_of_nonneg_right hab ((norm_nonneg v).trans hv))

private theorem RowBounds.physical_le {h M : ℝ} {r : Row} (b : RowBounds h r)
    (x v : L) (hx : ‖x‖ ≤ M) (hv : ‖v‖ ≤ M) :
    ‖r.decay • x + r.mass • v‖ ≤ (1-h*(1-2*h))*M := by
  calc
    _ ≤ (r.decay + r.mass)*M := (norm_add_le _ _).trans
      ((add_le_add (norm_scaled b.decay_nonneg le_rfl x hx)
        (norm_scaled b.mass_nonneg le_rfl v hv)).trans_eq (add_mul _ _ _).symm)
    _ ≤ _ := mul_le_mul_of_nonneg_right (by linarith only [b.mass_lower, b.decay_eq])
      ((norm_nonneg x).trans hx)

private theorem RowBounds.increment_le {h M : ℝ} {r : Row} (b : RowBounds h r)
    (x v : L) (hx : ‖x‖ ≤ M) (hv : ‖v‖ ≤ M) :
    ‖r.decay • x + r.mass • v - x‖ ≤ 3*h*M := by
  have he : r.decay • x + r.mass • v - x = -((2*r.mass) • x) + r.mass • v := by
    rw [b.decay_eq]
    module
  rw [he]
  calc
    _ ≤ ‖(2*r.mass) • x‖ + ‖r.mass • v‖ := by simpa only [norm_neg] using norm_add_le (-((2*r.mass) • x)) (r.mass • v)
    _ ≤ 2*r.mass*M + r.mass*M := add_le_add
      (norm_scaled (mul_nonneg (by norm_num) b.mass_nonneg) le_rfl x hx)
      (norm_scaled b.mass_nonneg le_rfl v hv)
    _ = 3*r.mass*M := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right (by linarith only [b.mass_upper])
      ((norm_nonneg x).trans hx)

theorem endpoint_blocks (A : Port L P) (B : Port R P) {h : ℝ}
    (hh : 0 ≤ h) (hs : h ≤ 1/64) :
    BlockBounds h (physical A B h) (recentBlock A B h) (olderBlock A B h) := by
  have c := coarseRow_bounds hh hs
  have f := fineRow_bounds hh hs
  have pair₁ (x : L × R) : ‖x.1‖ ≤ ‖x‖ := le_max_left _ _
  have pair₂ (x : L × R) : ‖x.2‖ ≤ ‖x‖ := le_max_right _ _
  have leftInput (x : L × R) : ‖A.input (B.output x.2)‖ ≤ ‖x‖ :=
    (A.input_le _).trans ((B.output_le _).trans (pair₂ x))
  have rightInput (x : L × R) : ‖B.input (A.output x.1)‖ ≤ ‖x‖ :=
    (B.input_le _).trans ((A.output_le _).trans (pair₁ x))
  constructor
  · intro x
    exact max_le (c.physical_le _ _ (pair₁ x) (leftInput x))
      (f.physical_le _ _ (pair₂ x) (rightInput x))
  · intro x
    exact max_le (c.increment_le _ _ (pair₁ x) (leftInput x))
      (f.increment_le _ _ (pair₂ x) (rightInput x))
  · intro d
    exact max_le (norm_scaled c.recent_nonneg (by linarith only [c.recent_upper, c.mass_upper])
      (A.input d.2) ((A.input_le _).trans (le_max_right _ _)))
      (norm_scaled f.recent_nonneg (by linarith only [f.recent_upper, f.mass_upper])
        (B.input d.1) ((B.input_le _).trans (le_max_left _ _)))
  · intro e
    change max ‖-((coarseRow h).older • A.input e.2)‖ ‖-((fineRow h).older • B.input e.1)‖ ≤ _
    simp only [norm_neg]
    exact max_le (norm_scaled c.older_nonneg (c.older_upper.trans c.mass_upper)
      (A.input e.2) ((A.input_le _).trans (le_max_right _ _)))
      (norm_scaled f.older_nonneg (f.older_upper.trans f.mass_upper)
        (B.input e.1) ((B.input_le _).trans (le_max_left _ _)))

/-- The four bounds are genuine operator norms on state and port product spaces. -/
theorem endpoint_operator_norms (A : Port L P) (B : Port R P) {h : ℝ}
    (hh : 0 ≤ h) (hs : h ≤ 1/64) :
    ‖physical A B h‖ ≤ 1-h*(1-2*h) ∧
    ‖physical A B h - ContinuousLinearMap.id ℝ (L × R)‖ ≤ 3*h ∧
    ‖recentBlock A B h‖ ≤ 2*h ∧ ‖olderBlock A B h‖ ≤ h := by
  have b := endpoint_blocks A B hh hs
  exact ⟨ContinuousLinearMap.opNorm_le_bound _ (by nlinarith [sq_nonneg h]) b.physical,
    ContinuousLinearMap.opNorm_le_bound _ (by positivity) b.increment,
    ContinuousLinearMap.opNorm_le_bound _ (by positivity) b.recent,
    ContinuousLinearMap.opNorm_le_bound _ hh b.older⟩

abbrev CoupledHistory (L R P : Type*) := History (L × R) (P × P)

def coarseWave (out : R → P) (Y : CoupledHistory L R P) (i : Fin 2) : P :=
  frozen (coarseNode i) (out Y.state.2) Y.recent.2 Y.older.2

def fineWave (out : L → P) (Y : CoupledHistory L R P) (j : Fin 4) : P :=
  frozen (fineNode j) (out Y.state.1) Y.recent.1 Y.older.1

/-- All six inputs are predicted from the same beginning-of-window history.
The first fine endpoint is the starting state of the second fine solve. -/
def macroEndpoint (A : Port L P) (B : Port R P) (h : ℝ) (Y : CoupledHistory L R P) : L × R :=
  let v := fun i => A.input (coarseWave B.output Y i)
  let w := fun j => B.input (fineWave A.output Y j)
  let midpoint := localEndpoint (h/2) Y.state.2 (w 0) (w 1)
  (localEndpoint h Y.state.1 (v 0) (v 1), localEndpoint (h/2) midpoint (w 2) (w 3))

theorem Port.input_frozen (A : Port L P) (θ : ℝ) (v d e : P) :
    A.input (frozen θ v d e) = frozen θ (A.input v) (A.input d) (A.input e) := by
  simp [frozen]

/-- Elimination of the scheduled solves agrees with the block decomposition used
in the history estimate, including the propagation of the accepted fine midpoint. -/
theorem macroEndpoint_eq_assembled (A : Port L P) (B : Port R P) {h : ℝ} (hh : 0 ≤ h) :
    macroEndpoint A B h = assembled (physical A B h) (recentBlock A B h) (olderBlock A B h) := by
  funext Y
  have he : 0 ≤ h/2 := by linarith
  apply Prod.ext
  · change _ = (coarseRow h).decay • Y.state.1 + (coarseRow h).mass • A.input (B.output Y.state.2) +
      (coarseRow h).recent • A.input Y.recent.2 + -((coarseRow h).older • A.input Y.older.2)
    rw [← sub_eq_add_neg]
    change _ = (coarseRow h).eval _ _ _ _
    rw [coarseRow, localRow_eval hh]
    simp only [macroEndpoint, coarseWave, fineWave, Port.input_frozen]
  · change _ = (fineRow h).decay • Y.state.2 + (fineRow h).mass • B.input (A.output Y.state.1) +
      (fineRow h).recent • B.input Y.recent.1 + -((fineRow h).older • B.input Y.older.1)
    rw [← sub_eq_add_neg]
    change _ = (fineRow h).eval _ _ _ _
    rw [fineRow, Row.thenStep_eval, localRow_eval he, localRow_eval he]
    simp only [macroEndpoint, coarseWave, fineWave, Port.input_frozen]

def macroStep (A : Port L P) (B : Port R P) (h : ℝ) : CoupledHistory L R P → CoupledHistory L R P :=
  shift (observation A B) (macroEndpoint A B h)

/-- Accepted new output minus the old output forms the new first difference. -/
theorem macroStep_differences (A : Port L P) (B : Port R P) (h : ℝ) (Y : CoupledHistory L R P) :
    (macroStep A B h Y).recent =
      observation A B (macroEndpoint A B h Y) - observation A B Y.state ∧
    (macroStep A B h Y).older = Y.recent :=
  ⟨map_sub _ _ _, rfl⟩

theorem macroStep_rows (A : Port L P) (B : Port R P) {h : ℝ}
    (hh : 0 ≤ h) (hs : h ≤ 1/64) (Y : CoupledHistory L R P) :
    let Z := macroStep A B h Y
    ‖Z.state‖ ≤ (1-5*h/8)*Y.weightedNorm ∧
    16*‖Z.recent‖ ≤ 52*h*Y.weightedNorm ∧ 8*‖Z.older‖ ≤ (1/2)*Y.weightedNorm := by
  unfold macroStep
  rw [macroEndpoint_eq_assembled A B hh]
  exact shift_rows hh hs (endpoint_blocks A B hh hs) (observation_le A B) Y

theorem macroStep_iterate (A : Port L P) (B : Port R P) {h : ℝ}
    (hh : 0 ≤ h) (hs : h ≤ 1/64) (Y : CoupledHistory L R P) (n : ℕ) :
    ((macroStep A B h)^[n] Y).weightedNorm ≤ (1-h/2)^n * Y.weightedNorm := by
  unfold macroStep
  rw [macroEndpoint_eq_assembled A B hh]
  exact shift_iterate hh hs (endpoint_blocks A B hh hs) (observation_le A B) Y n

theorem macroStep_exponential (A : Port L P) (B : Port R P) {h : ℝ}
    (hh : 0 ≤ h) (hs : h ≤ 1/64) (Y : CoupledHistory L R P) (n : ℕ) :
    ((macroStep A B h)^[n] Y).weightedNorm ≤ Real.exp (-(n : ℝ)*h/2) * Y.weightedNorm :=
  (macroStep_iterate A B hh hs Y n).trans (mul_le_mul_of_nonneg_right (geometric_le_exp hs n)
    ((norm_nonneg Y.state).trans Y.components_le.1))

end
end Navier.Semantics.RadauHistoryContraction

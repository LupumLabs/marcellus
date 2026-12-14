import Navier.FrozenTraceReplay.RowIncrement
import Navier.FrozenTraceReplay.FrozenTrace
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! The restricted matrix and affine source of one frozen evolution window. -/

namespace Navier.FrozenTraceReplay.WindowReplay

open scoped BigOperators Matrix

set_option autoImplicit false
set_option warningAsError true

/-- The independently variable primitive corrections are the nodes `1, …, N-1`. -/
abbrev Interior (N : ℕ) := ↥(Finset.Ico 1 N)

/-- The zero-based storage index for an interior node. -/
def interiorIndex (N : ℕ) : Interior N ≃ Fin (N - 1) where
  toFun i := ⟨i.val - 1, by
    have bounds := Finset.mem_Ico.mp i.property
    omega⟩
  invFun j := ⟨j.val + 1, Finset.mem_Ico.mpr (by
    have bounds := j.isLt
    omega)⟩
  left_inv i := by
    apply Subtype.ext
    change i.val - 1 + 1 = i.val
    have bounds := Finset.mem_Ico.mp i.property
    omega
  right_inv j := by
    apply Fin.ext
    exact Nat.add_sub_cancel j.val 1

def restrict {K : Type*} (N : ℕ) (v : ℕ → K) : Interior N → K := fun i => v i

variable {K : Type*} [Field K]

def matrix (N : ℕ) (d q m : ℕ → K) (lam elapsed : K) :
    Matrix (Interior N) (Interior N) K :=
  fun r i => frozenWindowEntry N d q m lam elapsed r i

private theorem interior_subset (N : ℕ) : Finset.Ico 1 N ⊆ Finset.range (N + 1) := by
  intro i hi
  exact Finset.mem_range.mpr (Nat.lt_succ_of_lt (Finset.mem_Ico.mp hi).2)

private theorem omitted_endpoint {N r : ℕ} (hin : r ∈ Finset.range (N + 1))
    (hout : r ∉ Finset.Ico 1 N) : r = 0 ∨ r = N := by
  simp only [Finset.mem_range, Finset.mem_Ico] at hin hout
  omega

/-- Restricting the matrix and observation gives precisely the full-stencil
increment on each interior column, even for nonzero endpoint hat weights. -/
theorem rowDifference_apply (N : ℕ) (d q m ℓ : ℕ → K) (lam elapsed : K) (i : Interior N) :
    (restrict N ℓ ᵥ* matrix N d q m lam elapsed - restrict N ℓ) i =
      windowRowIncrement N d q m ℓ lam elapsed i := by
  have difference := Matrix.vecMul_sub (matrix N d q m lam elapsed) 1 (restrict N ℓ)
  rw [Matrix.vecMul_one] at difference
  rw [← difference]
  simp only [Matrix.vecMul, dotProduct, Matrix.sub_apply, Matrix.one_apply, Subtype.ext_iff,
    matrix, restrict]
  rw [Finset.sum_coe_sort (Finset.Ico 1 N) (fun r => ℓ r *
    (frozenWindowEntry N d q m lam elapsed r i - if r = (i : ℕ) then 1 else 0))]
  apply Finset.sum_subset (interior_subset N)
  intro r hin hout
  simp [frozenWindowEntry_eq_identity_of_endpoint (omitted_endpoint hin hout)]

/-- T3 as an exact entry of the restricted matrix row difference. -/
theorem rowDifference_transfer (N : ℕ) (d q m ℓ : ℕ → K) (lam elapsed : K) (i : Interior N) :
    (restrict N ℓ ᵥ* matrix N d q m lam elapsed - restrict N ℓ) i =
      windowFlux d q m (interiorObservation N ℓ) lam elapsed i -
        windowFlux d q m (interiorObservation N ℓ) lam elapsed (i - 1) := by
  obtain ⟨lo, hi⟩ := Finset.mem_Ico.mp i.property
  exact (rowDifference_apply ..).trans (windowRowIncrement_eq lo hi d q m ℓ lam elapsed)

/-- The affine rounding source is inserted after the evolution using its own
frozen residual, including at a partial stop. -/
def source (N : ℕ) (ratio elapsed : K) (residual : ℕ → K) : Interior N → K :=
  fun i => -ratio * elapsed * residual i

/-- The full stencil depends affinely on elapsed time when all coefficient
arrays and the nonlinearity are held fixed. -/
theorem entry_partial (N : ℕ) (d q m : ℕ → K) (lam h ρ : K) (r i : ℕ) :
    frozenWindowEntry N d q m lam (ρ * h) r i =
      (1 - ρ) * (if r = i then 1 else 0) + ρ * frozenWindowEntry N d q m lam h r i := by
  let α (s : K) := s / d (r - 1) * lam * (1 / 4 + q r * m (r - 1))
  let β (s : K) := s / d r * lam * (1 / 4 - q r * m r)
  let part (s : K) := (if r = i + 1 then α s else 0) + (if r + 1 = i then β s else 0) -
    (if r = i then α s + β s else 0)
  change (if r = i then 1 else 0) + (if 0 < r ∧ r < N then part (ρ * h) else 0) =
    (1 - ρ) * (if r = i then 1 else 0) + ρ *
      ((if r = i then 1 else 0) + (if 0 < r ∧ r < N then part h else 0))
  have a : α (ρ * h) = ρ * α h := by unfold α; ring
  have b : β (ρ * h) = ρ * β h := by unfold β; ring
  have lin : part (ρ * h) = ρ * part h := by
    unfold part
    rw [a,b]
    split_ifs <;> ring
  rw [lin]
  split_ifs <;> ring

/-- Equation (21) for the identical interior matrix used in T3 and T4. -/
theorem matrix_partial (N : ℕ) (d q m : ℕ → K) (lam h ρ : K) :
    matrix N d q m lam (ρ * h) = (1 - ρ) • 1 + ρ • matrix N d q m lam h := by
  ext r i
  simpa only [matrix, Matrix.add_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul,
    Subtype.ext_iff] using entry_partial N d q m lam h ρ r i

theorem source_partial (N : ℕ) (ratio h ρ : K) (residual : ℕ → K) :
    source N ratio (ρ * h) residual = ρ • source N ratio h residual := by
  funext i
  simp only [source, Pi.smul_apply, smul_eq_mul]
  ring

/-- Interpolation commutes with the complete affine update for every incoming state. -/
theorem partial_update (N : ℕ) (d q m : ℕ → K) (lam ratio h ρ : K)
    (residual : ℕ → K) (state : Interior N → K) :
    matrix N d q m lam (ρ * h) *ᵥ state + source N ratio (ρ * h) residual =
      (1 - ρ) • state + ρ • (matrix N d q m lam h *ᵥ state + source N ratio h residual) := by
  rw [matrix_partial, source_partial, Matrix.add_mulVec, Matrix.smul_mulVec, Matrix.smul_mulVec,
    Matrix.one_mulVec, smul_add, add_assoc]

theorem row_partial (N : ℕ) (d q m : ℕ → K) (lam h ρ : K) (row : Interior N → K) :
    row ᵥ* matrix N d q m lam (ρ * h) = (1 - ρ) • row + ρ • (row ᵥ* matrix N d q m lam h) := by
  rw [matrix_partial, Matrix.vecMul_add, Matrix.vecMul_smul, Matrix.vecMul_smul, Matrix.vecMul_one]

/-- The full nodal update before restricting the state. Its rounding residual
is the same one used by the interior affine source. -/
def fullUpdate (N : ℕ) (d q m : ℕ → K) (lam ratio elapsed : K) (residual state : ℕ → K)
    (r : ℕ) : K :=
  (∑ i ∈ Finset.range (N + 1), frozenWindowEntry N d q m lam elapsed r i * state i) -
    ratio * elapsed * residual r

theorem fullUpdate_endpoint {N r : ℕ} (endpoint : r = 0 ∨ r = N) (d q m : ℕ → K)
    (lam ratio elapsed : K) (residual state : ℕ → K) (zeroResidual : residual r = 0) :
    fullUpdate N d q m lam ratio elapsed residual state r = state r := by
  have rowIn : r ∈ Finset.range (N + 1) := Finset.mem_range.mpr (by rcases endpoint with h|h <;> omega)
  simp [fullUpdate, frozenWindowEntry_eq_identity_of_endpoint endpoint, ite_mul, rowIn, zeroResidual]

private theorem sum_nodes {N : ℕ} (pos : 0 < N) (f : ℕ → K) :
    (∑ j ∈ Finset.range (N + 1), f j) = f 0 + (∑ j : Interior N, f j) + f N := by
  have split : Finset.range N = insert 0 (Finset.Ico 1 N) := by
    ext j
    simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Ico]
    omega
  rw [Finset.sum_range_succ, split, Finset.sum_insert (by simp), Finset.sum_coe_sort]

/-- Prescribed nonzero endpoint values produce exactly these two source terms
in the restricted update. The benchmark pins both corrections to zero. -/
theorem restrict_fullUpdate_apply (N : ℕ) (d q m : ℕ → K) (lam ratio elapsed : K)
    (residual state : ℕ → K) (r : Interior N) :
    restrict N (fullUpdate N d q m lam ratio elapsed residual state) r =
      (matrix N d q m lam elapsed *ᵥ restrict N state + source N ratio elapsed residual) r +
        frozenWindowEntry N d q m lam elapsed r 0 * state 0 +
        frozenWindowEntry N d q m lam elapsed r N * state N := by
  have pos : 0 < N := lt_of_le_of_lt (Nat.zero_le _) (Finset.mem_Ico.mp r.property).2
  simp only [restrict, fullUpdate, Matrix.mulVec, dotProduct, matrix, source, Pi.add_apply]
  rw [sum_nodes pos]
  ring

theorem restrict_fullUpdate_pinned (N : ℕ) (d q m : ℕ → K) (lam ratio elapsed : K)
    (residual state : ℕ → K) (left : state 0 = 0) (right : state N = 0) :
    restrict N (fullUpdate N d q m lam ratio elapsed residual state) =
      matrix N d q m lam elapsed *ᵥ restrict N state + source N ratio elapsed residual := by
  funext r
  simp [restrict_fullUpdate_apply, left, right]

theorem observe_pinned (N : ℕ) (ℓ state : ℕ → K) (left : state 0 = 0) (right : state N = 0) :
    restrict N ℓ ⬝ᵥ restrict N state = ∑ i ∈ Finset.range (N + 1), ℓ i * state i := by
  change (∑ i : Interior N, ℓ i * state i) = _
  rw [Finset.sum_coe_sort (Finset.Ico 1 N) (fun i => ℓ i * state i)]
  apply Finset.sum_subset (interior_subset N)
  intro j hin hout
  rcases omitted_endpoint hin hout with rfl | rfl <;> simp [left, right]

/-- Restriction preserves the whole signed observation, including its offset,
after a full update of pinned data with endpoint-zero residuals. -/
theorem fullUpdate_observation_pinned (N : ℕ) (d q m ℓ : ℕ → K) (lam ratio elapsed offset : K)
    (residual state : ℕ → K) (left : state 0 = 0) (right : state N = 0)
    (resLeft : residual 0 = 0) (resRight : residual N = 0) :
    (∑ i ∈ Finset.range (N + 1), ℓ i * fullUpdate N d q m lam ratio elapsed residual state i) + offset =
      (⟨restrict N ℓ, offset⟩ : AffineRow K (Interior N)).eval
        (matrix N d q m lam elapsed *ᵥ restrict N state + source N ratio elapsed residual) := by
  have l := (fullUpdate_endpoint (N := N) (Or.inl rfl) d q m lam ratio elapsed residual state resLeft).trans left
  have r := (fullUpdate_endpoint (Or.inr rfl) d q m lam ratio elapsed residual state resRight).trans right
  rw [← observe_pinned N ℓ _ l r, restrict_fullUpdate_pinned N d q m lam ratio elapsed residual state left right]
  rfl

/-- The full nodal stencil has unit row sum, before restriction discards the
two pinned input columns. This identity only uses the tridiagonal formula. -/
theorem full_row_sum (N : ℕ) (d q m : ℕ → K) (lam elapsed : K) (r : ℕ) (hr : r ≤ N) :
    (∑ i ∈ Finset.range (N + 1), frozenWindowEntry N d q m lam elapsed r i) = 1 := by
  have hc : r ∈ Finset.range (N + 1) := Finset.mem_range.mpr (by omega)
  by_cases hi : 0 < r ∧ r < N
  · have hl : r - 1 ∈ Finset.range (N + 1) := Finset.mem_range.mpr (by omega)
    have hn : r + 1 ∈ Finset.range (N + 1) := Finset.mem_range.mpr (by omega)
    have shift (i : ℕ) : r = i + 1 ↔ i = r - 1 := by omega
    simp only [frozenWindowEntry, if_pos hi, shift, Finset.sum_add_distrib, Finset.sum_sub_distrib]
    simp [hc, hl, hn]
  · have ep : r = 0 ∨ r = N := by omega
    simp [frozenWindowEntry_eq_identity_of_endpoint ep, hc]

section Ordered

variable [LinearOrder K] [IsStrictOrderedRing K]

omit [IsStrictOrderedRing K] in
/-- The one-norm of the local matrix difference is exactly the finite sum in T4. -/
theorem rowDifference_l1_eq (N : ℕ) (d q m ℓ : ℕ → K) (lam elapsed : K) :
    (∑ i, |(restrict N ℓ ᵥ* matrix N d q m lam elapsed - restrict N ℓ) i|) =
      ∑ i ∈ Finset.Ico 1 N, |windowRowIncrement N d q m ℓ lam elapsed i| := by
  simp only [rowDifference_apply]
  exact Finset.sum_coe_sort (Finset.Ico 1 N) (fun i => |windowRowIncrement N d q m ℓ lam elapsed i|)

theorem substochastic_of_full_nonneg (N : ℕ) (d q m : ℕ → K) (lam elapsed : K)
    (nonneg : ∀ r : Interior N, ∀ i ≤ N, 0 ≤ frozenWindowEntry N d q m lam elapsed r i) :
    FrozenTrace.Substochastic (matrix N d q m lam elapsed) := by
  refine ⟨fun r i => nonneg r i (Finset.mem_Ico.mp i.property).2.le, fun r => ?_⟩
  change (∑ i : Interior N, frozenWindowEntry N d q m lam elapsed r i) ≤ 1
  rw [Finset.sum_coe_sort (Finset.Ico 1 N) (frozenWindowEntry N d q m lam elapsed r)]
  refine (Finset.sum_le_sum_of_subset_of_nonneg (interior_subset N) (fun i hi _ =>
    nonneg r i (Nat.le_of_lt_succ (Finset.mem_range.mp hi)))).trans_eq ?_
  exact full_row_sum N d q m lam elapsed r (Finset.mem_Ico.mp r.property).2.le

private theorem scaled_weight {h elapsed lam width value : K}
    (hpos : 0 < h) (tk : 0 ≤ elapsed) (tle : elapsed ≤ h) (klo : 0 ≤ lam)
    (khi : lam ≤ 1 / 20) (dlo : 2 * h / 3 ≤ width)
    (vlo : 0 ≤ value) (vhi : value ≤ 1 / 2) :
    0 ≤ elapsed / width * lam * value ∧ elapsed / width * lam * value ≤ 3 / 80 := by
  have hd : 0 < width := by linarith
  have scale : elapsed / width ≤ 3 / 2 := (div_le_iff₀ hd).2 (by linarith)
  refine ⟨mul_nonneg (mul_nonneg (div_nonneg tk hd.le) klo) vlo, ?_⟩
  exact (mul_le_mul (mul_le_mul scale khi klo (by norm_num)) vhi vlo (by norm_num)).trans (by norm_num)

/-- The reached coefficient tube and lower cell widths certify substochasticity
of the actual restricted matrix throughout the frozen window. -/
theorem matrix_substochastic (N : ℕ) (d q m : ℕ → K) (lam h elapsed : K)
    (hpos : 0 < h) (tk : 0 ≤ elapsed) (tle : elapsed ≤ h) (klo : 0 ≤ lam)
    (khi : lam ≤ 1 / 20) (width : ∀ i < N, 2 * h / 3 ≤ d i)
    (fluxFactor : ∀ r : Interior N, |q r| ≤ 1 / 8) (tube : ∀ i < N, |m i| ≤ 1) :
    FrozenTrace.Substochastic (matrix N d q m lam elapsed) := by
  apply substochastic_of_full_nonneg
  intro r i _
  obtain ⟨positive, before⟩ := Finset.mem_Ico.mp r.property
  have prev : (r : ℕ) - 1 < N := lt_of_le_of_lt (Nat.sub_le _ _) before
  have mix (j : ℕ) (hj : j < N) : |q r * m j| ≤ 1 / 8 := by
    rw [abs_mul]
    simpa only [mul_one] using mul_le_mul (fluxFactor r) (tube j hj) (abs_nonneg _) (by norm_num)
  obtain ⟨ml,mh⟩ := abs_le.mp (mix _ prev)
  obtain ⟨nl,nh⟩ := abs_le.mp (mix _ before)
  let α := elapsed / d ((r : ℕ) - 1) * lam * (1 / 4 + q r * m ((r : ℕ) - 1))
  let β := elapsed / d r * lam * (1 / 4 - q r * m r)
  have left : 0 ≤ α ∧ α ≤ 3 / 80 :=
    scaled_weight hpos tk tle klo khi (width _ prev) (by linarith) (by linarith)
  have right : 0 ≤ β ∧ β ≤ 3 / 80 :=
    scaled_weight hpos tk tle klo khi (width _ before) (by linarith) (by linarith)
  change 0 ≤ (if (r : ℕ) = i then 1 else 0) + if 0 < (r : ℕ) ∧ (r : ℕ) < N then
      (if (r : ℕ) = i + 1 then α else 0) + (if (r : ℕ) + 1 = i then β else 0) -
        (if (r : ℕ) = i then α + β else 0) else 0
  rw [if_pos (show 0 < (r : ℕ) ∧ (r : ℕ) < N from ⟨positive, before⟩)]
  split_ifs <;> linarith only [left.1, left.2, right.1, right.2]

omit [LinearOrder K] [IsStrictOrderedRing K] in
/-- Evaluation at a partial stop includes the same interpolation of the exact
source contribution and the readout's known offset. -/
theorem partial_observation (N : ℕ) (d q m : ℕ → K) (lam ratio h ρ : K)
    (residual : ℕ → K) (observation : AffineRow K (Interior N)) (state : Interior N → K) :
    observation.eval (matrix N d q m lam (ρ * h) *ᵥ state + source N ratio (ρ * h) residual) =
      (1 - ρ) * observation.eval state +
        ρ * observation.eval (matrix N d q m lam h *ᵥ state + source N ratio h residual) := by
  rw [partial_update]
  change observation.coefficient ⬝ᵥ ((1 - ρ) • state +
      ρ • (matrix N d q m lam h *ᵥ state + source N ratio h residual)) + observation.offset =
    (1 - ρ) * (observation.coefficient ⬝ᵥ state + observation.offset) +
      ρ * (observation.coefficient ⬝ᵥ (matrix N d q m lam h *ᵥ state + source N ratio h residual) +
        observation.offset)
  rw [dotProduct_add, dotProduct_smul, dotProduct_smul, smul_eq_mul, smul_eq_mul]
  ring

theorem substochastic_partial (N : ℕ) (d q m : ℕ → K) (lam h ρ : K)
    (cert : FrozenTrace.Substochastic (matrix N d q m lam h)) (lo : 0 ≤ ρ) (hi : ρ ≤ 1) :
    FrozenTrace.Substochastic (matrix N d q m lam (ρ * h)) := by
  rw [matrix_partial]
  have I := FrozenTrace.Substochastic.one (ι := Interior N) (K := K)
  have rest := sub_nonneg.mpr hi
  refine ⟨fun r j => add_nonneg (mul_nonneg rest (I.1 r j)) (mul_nonneg lo (cert.1 r j)), fun r => ?_⟩
  simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, Finset.sum_add_distrib, ← Finset.mul_sum]
  linarith only [mul_le_mul_of_nonneg_left (I.2 r) rest, mul_le_mul_of_nonneg_left (cert.2 r) lo]

/-- Embed this very stencil, signed hat observation, and residual into chronological replay. -/
def stage (N : ℕ) (d q m ℓ residual : ℕ → K) (lam ratio elapsed offset : K)
    (cert : FrozenTrace.Substochastic (matrix N d q m lam elapsed)) :
    FrozenTrace.Stage K (Interior N) where
  matrix := matrix N d q m lam elapsed
  forcing := source N ratio elapsed residual
  observation := ⟨restrict N ℓ, offset⟩
  substochastic := cert

omit [IsStrictOrderedRing K] in
/-- The charge sent to the selector is computed from the same matrix and hats
as the stencil increment. The known offsets do not enter this charge. -/
theorem stage_localCharge (N : ℕ) (d q m ℓ residual : ℕ → K) (lam ratio elapsed offset : K)
    (cert : FrozenTrace.Substochastic (matrix N d q m lam elapsed))
    (previous : AffineRow K (Interior N)) (sameHats : previous.coefficient = restrict N ℓ) :
    (stage N d q m ℓ residual lam ratio elapsed offset cert).localCharge previous =
      ∑ i ∈ Finset.Ico 1 N, |windowRowIncrement N d q m ℓ lam elapsed i| := by
  change (∑ i, |(restrict N ℓ ᵥ* matrix N d q m lam elapsed - previous.coefficient) i|) = _
  rw [sameHats, rowDifference_l1_eq]

omit [Field K] [LinearOrder K] [IsStrictOrderedRing K] in
private theorem affineRow_ext {ι : Type*} {a b : AffineRow K ι}
    (hc : a.coefficient = b.coefficient) (hb : a.offset = b.offset) : a = b := by
  cases a
  cases b
  congr

/-- Equation (21) after an arbitrary common prefix. Equality of the complete
affine rows includes every earlier propagated source and the current source. -/
theorem prefix_partial (N : ℕ) (d q m ℓ residual : ℕ → K) (lam ratio h ρ offset : K)
    (cert : FrozenTrace.Substochastic (matrix N d q m lam h)) (lo : 0 ≤ ρ) (hi : ρ ≤ 1)
    (current : FrozenTrace.Prefix K (Interior N)) (same : current.observation = ⟨restrict N ℓ, offset⟩) :
    (current.advance (stage N d q m ℓ residual lam ratio (ρ * h) offset
      (substochastic_partial N d q m lam h ρ cert lo hi))).affineRow =
      current.affineRow.interpolate
        (current.advance (stage N d q m ℓ residual lam ratio h offset cert)).affineRow ρ := by
  apply affineRow_ext
  · simp only [FrozenTrace.Prefix.affineRow_coefficient, FrozenTrace.Prefix.advance_matrix,
      FrozenTrace.Prefix.advance_observation, AffineRow.interpolate]
    change restrict N ℓ ᵥ* (matrix N d q m lam (ρ * h) * current.matrix) =
      fun i => (1 - ρ) * (current.observation.coefficient ᵥ* current.matrix) i +
        ρ * (restrict N ℓ ᵥ* (matrix N d q m lam h * current.matrix)) i
    rw [← Matrix.vecMul_vecMul, row_partial, Matrix.add_vecMul, Matrix.smul_vecMul,
      Matrix.smul_vecMul, Matrix.vecMul_vecMul, same]
    rfl
  · simp only [FrozenTrace.Prefix.affineRow_offset, FrozenTrace.Prefix.advance_forcing,
      FrozenTrace.Prefix.advance_observation, AffineRow.interpolate]
    change restrict N ℓ ⬝ᵥ (matrix N d q m lam (ρ * h) *ᵥ current.forcing +
        source N ratio (ρ * h) residual) + offset =
      (1 - ρ) * (current.observation.coefficient ⬝ᵥ current.forcing + current.observation.offset) +
        ρ * (restrict N ℓ ⬝ᵥ (matrix N d q m lam h *ᵥ current.forcing +
          source N ratio h residual) + offset)
    rw [same]
    exact partial_observation N d q m lam ratio h ρ residual ⟨restrict N ℓ, offset⟩ current.forcing

private theorem cellVariation_nonneg (N : ℕ) (v : ℕ → K) : 0 ≤ cellVariation N v :=
  Finset.sum_nonneg fun _ _ => abs_nonneg _

/-- T2. Decomposing the reached mean as reference plus error is valid also at
the first and last interior difference. -/
theorem coefficientVariation_le (N : ℕ) (m w : ℕ → K) :
    cellVariation N m ≤ cellVariation N w + cellVariation N (fun i => m i - w i) := by
  simp only [cellVariation, ← Finset.sum_add_distrib]
  apply Finset.sum_le_sum
  intro j _
  convert abs_add_le (w j - w (j - 1)) ((m j - w j) - (m (j - 1) - w (j - 1))) using 1
  congr 1
  ring

/-- Neighboring mean estimates are summed with their actual adjacent widths.
Each width occurs at most twice, including on the shifted mesh. -/
theorem referenceVariation_le (N : ℕ) (d w : ℕ → K) (width : ∀ i < N, 0 ≤ d i)
    (unit : (∑ i ∈ Finset.range N, d i) = 1)
    (smooth : ∀ i ∈ Finset.Ico 1 N, |w i - w (i - 1)| ≤ 13 / 20 * (d (i - 1) + d i)) :
    cellVariation N w ≤ 13 / 10 := by
  have cur : Finset.Ico 1 N ⊆ Finset.range N :=
    fun i hi => Finset.mem_range.mpr (Finset.mem_Ico.mp hi).2
  have prev : (Finset.Ico 1 N).image (fun i => i - 1) ⊆ Finset.range N := by
    intro i hi
    obtain ⟨j,hj,rfl⟩ := Finset.mem_image.mp hi
    exact Finset.mem_range.mpr (lt_of_le_of_lt (Nat.sub_le _ _) (Finset.mem_Ico.mp hj).2)
  have one (s : Finset ℕ) (inside : s ⊆ Finset.range N) : (∑ j ∈ s, d j) ≤ 1 :=
    (Finset.sum_le_sum_of_subset_of_nonneg inside fun j hj _ => width j (Finset.mem_range.mp hj)).trans_eq unit
  have shifted := one _ prev
  rw [Finset.sum_image] at shifted
  · have total := Finset.sum_le_sum smooth
    simp only [← Finset.mul_sum, Finset.sum_add_distrib] at total
    unfold cellVariation
    linarith only [total, shifted, one _ cur]
  · intro i hi j hj eq
    obtain ⟨a,_⟩ := Finset.mem_Ico.mp hi
    obtain ⟨b,_⟩ := Finset.mem_Ico.mp hj
    change i - 1 = j - 1 at eq
    omega

/-- T8 for the charge of the actual replay stage. The geometric T5 bounds,
the reached tube, and the physical reference variation are explicit inputs. -/
theorem stage_localCharge_T8 (N : ℕ) (d q m ℓ w residual : ℕ → K) (lam ratio elapsed offset : K)
    (cert : FrozenTrace.Substochastic (matrix N d q m lam elapsed))
    (previous : AffineRow K (Interior N)) (sameHats : previous.coefficient = restrict N ℓ)
    (tk : 0 ≤ elapsed) (klo : 0 ≤ lam) (khi : lam ≤ 1 / 20)
    (slope : cellVariation N (windowSlope d (interiorObservation N ℓ)) ≤ 2)
    (boundB : ∀ i < N, |windowWeightedSum d q (interiorObservation N ℓ) i| ≤ 1 / 4)
    (varB : cellVariation N (windowWeightedSum d q (interiorObservation N ℓ)) ≤ 1)
    (boundM : ∀ i < N, |m i| ≤ 24 / 25) (smooth : cellVariation N w ≤ 13 / 10) :
    (stage N d q m ℓ residual lam ratio elapsed offset cert).localCharge previous ≤
      (73 / 800) * elapsed + (1 / 80) * (elapsed * cellVariation N (fun i => m i - w i)) := by
  rw [stage_localCharge N d q m ℓ residual lam ratio elapsed offset cert previous sameHats]
  have t4 := windowRowIncrement_l1_le N d q m ℓ lam elapsed (1 / 4) (24 / 25)
    (mul_nonneg klo tk) boundB boundM
  have part : cellVariation N (windowSlope d (interiorObservation N ℓ)) / 4 +
      1 / 4 * cellVariation N m + 24 / 25 * cellVariation N (windowWeightedSum d q (interiorObservation N ℓ)) ≤
      3 / 2 + 1 / 4 * cellVariation N m := by linarith only [slope, varB]
  have tv := cellVariation_nonneg N m
  have cap := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right khi tk)
    (by positivity : 0 ≤ 3 / 2 + 1 / 4 * cellVariation N m)
  have var : cellVariation N m ≤ 13 / 10 + cellVariation N (fun i => m i - w i) := by
    linarith only [smooth, coefficientVariation_le N m w]
  nlinarith only [t4, mul_le_mul_of_nonneg_left part (mul_nonneg klo tk), cap,
    mul_le_mul_of_nonneg_right var tk]

end Ordered

end Navier.FrozenTraceReplay.WindowReplay

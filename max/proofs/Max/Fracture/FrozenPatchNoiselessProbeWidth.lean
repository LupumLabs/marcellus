import Max.Fracture.FrozenPatchLifetimeHeat
import Max.Fracture.FrozenPatchMomentCertificates
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Chebyshev.Extremal
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Chebyshev.RootsExtrema

/-! # Noiseless lifetime heat from finite-horizon voltage probes

The isolated rate one is the inert drive. The remaining rates lie in
`[1/2, 1-d²/2]`. Lagrange extrapolation from the active Chebyshev extrema to
the inert point gives signed weights `Lᵢ(x*)` at the active extrema and weight
`-1` at the inert point. They annihilate polynomials of degree at most `n`.
Their positive and negative parts lift to finite patches with opposite drive
signs, giving identical heat at every voltage through the deadline.
-/

namespace Max.FrozenPatchNoiselessProbeWidth

open Polynomial
open scoped BigOperators

set_option autoImplicit false

noncomputable section

/-- A finite real patch with a labeled face for each conductance. Drive values may repeat. -/
structure Patch where
  Face : Type
  [finite : Fintype Face]
  drive : Face → ℝ
  weight : Face → ℝ

attribute [instance] Patch.finite

def rate (e : ℝ) : ℝ := 1 - e ^ 2 / 2

def target (e : ℝ) : ℝ := if e = 0 then 0 else 2

def Patch.mass (P : Patch) : ℝ := ∑ i, P.weight i

def Patch.lifetime (P : Patch) : ℝ := ∑ i, P.weight i * target (P.drive i)

/-- The fixed material update is independent of all probe voltages. -/
def Patch.heat (P : Patch) (t : ℕ) (v : ℝ) : ℝ :=
  ∑ i, P.weight i * rate (P.drive i) ^ t * (v + P.drive i) ^ 2

def Patch.moment (P : Patch) (k : ℕ) : ℝ := ∑ i, P.weight i * rate (P.drive i) ^ k

def Patch.Admitted (P : Patch) (d M : ℝ) : Prop :=
  P.mass = M ∧ ∀ i, 0 < P.weight i ∧
    (P.drive i = 0 ∨ (d ≤ |P.drive i| ∧ |P.drive i| ≤ 1))

/-- The complete noiseless response table includes every real voltage. -/
def Patch.record (P : Patch) (N : ℕ) : Fin (N + 1) → ℝ → ℝ := fun t => P.heat t

/-- The real model specializes to the existing rational update and budget. -/
theorem rational_patch {ι : Type} [Fintype ι] (e g : ι → ℚ) :
    let P : Patch := ⟨ι, fun i => e i, fun i => g i⟩
    (∀ t v, P.heat t (v : ℚ) =
      ((FrozenPatchReachableSummary.read e (FrozenPatchReachableSummary.evolve e g t) v).heat : ℝ)) ∧
    P.lifetime = (FrozenPatchLifetimeHeat.remaining e g 0 : ℝ) := by
  dsimp only
  constructor
  · intro t v
    rw [FrozenPatchMomentCertificates.prescribed_heat]
    simp only [Patch.heat, rate, FrozenPatchMomentCertificates.weightedEval_apply,
      FrozenPatchMomentCertificates.heatPolynomial_at, mul_assoc]
  · simp only [Patch.lifetime, FrozenPatchLifetimeHeat.remaining, Rat.cast_mul, Rat.cast_ofNat,
      Rat.cast_sum, Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => by
      by_cases h : e i = 0 <;>
        simp [target, FrozenPatchLifetimeHeat.activeWeight, FrozenPatchReachableSummary.evolve, h,
          Rat.cast_eq_zero, mul_comm]

/-- For admitted real patches the target is the sum of all future zero-voltage
heats from epoch zero, including when a face has an algebraic drive. -/
theorem Patch.lifetime_hasSum {d M : ℝ} (P : Patch) (hP : P.Admitted d M) :
    HasSum (fun t : ℕ => P.heat t 0) P.lifetime := by
  have each (i : P.Face) : HasSum (fun t : ℕ =>
      P.weight i * rate (P.drive i) ^ t * (0 + P.drive i)^2) (P.weight i * target (P.drive i)) := by
    by_cases hz : P.drive i = 0
    · simp [hz, rate, target]
    · obtain ⟨_, floor⟩ := (hP.2 i).2.resolve_left hz
      have nonneg : 0 ≤ rate (P.drive i) := by
        dsimp [rate]
        nlinarith [mul_nonneg (sub_nonneg.mpr floor) (by positivity : 0 ≤ 1+|P.drive i|),
          sq_abs (P.drive i)]
      have decay : rate (P.drive i) < 1 := by
        dsimp [rate]
        linarith [sq_pos_of_ne_zero hz]
      have geom := (hasSum_geometric_of_lt_one nonneg decay).mul_left (P.weight i * P.drive i ^ 2)
      have total : P.weight i * P.drive i ^ 2 * (1 - rate (P.drive i))⁻¹ =
          P.weight i * target (P.drive i) := by
        simp only [rate, sub_sub_cancel, target, if_neg hz]
        field_simp [hz]
      rw [total] at geom
      exact geom.congr_fun fun t => by simp only [zero_add]; ring
  exact hasSum_sum (s := Finset.univ) fun i _ => each i

private def center (d : ℝ) : ℝ := (3 - d ^ 2) / 4
private def halfSpan (d : ℝ) : ℝ := (1 - d ^ 2) / 4
private def fromNode (d x : ℝ) : ℝ := center d + halfSpan d * x
private def toNode (d r : ℝ) : ℝ := (r - center d) / halfSpan d

/-- The normalized coordinate of the inert rate. -/
def exterior (d : ℝ) : ℝ := (1 + d ^ 2) / (1 - d ^ 2)

/-- The best pointwise error for a degree-`n` estimate on the separated support. -/
def error (n : ℕ) (d : ℝ) : ℝ := 2 / (1 + (Chebyshev.T ℝ n).eval (exterior d))

private theorem halfSpan_pos {d : ℝ} (hd : 0 < d) (hu : d < 1) : 0 < halfSpan d := by
  dsimp [halfSpan]
  nlinarith [mul_pos (sub_pos.mpr hu) (show 0 < 1 + d by linarith)]

private theorem toNode_one (d : ℝ) : toNode d 1 = exterior d := by
  simp only [toNode, center, halfSpan, exterior, div_div_eq_mul_div]
  ring_nf

private theorem exterior_gt {d : ℝ} (hd : 0 < d) (hu : d < 1) : 1 < exterior d := by
  have h := halfSpan_pos hd hu
  dsimp [halfSpan] at h
  exact (lt_div_iff₀ (by linarith : 0 < 1 - d^2)).mpr (by nlinarith [sq_pos_of_pos hd])

private theorem fromNode_exterior {d : ℝ} (hd : 0 < d) (hu : d < 1) :
    fromNode d (exterior d) = 1 := by
  rw [← toNode_one]
  unfold fromNode toNode
  field_simp [(halfSpan_pos hd hu).ne']
  ring

private theorem fromNode_bounds {d x : ℝ} (hd : 0 < d) (hu : d < 1)
    (hx : x ∈ Set.Icc (-1 : ℝ) 1) :
    1 / 2 ≤ fromNode d x ∧ fromNode d x ≤ 1 - d^2 / 2 := by
  have lo := mul_le_mul_of_nonneg_left hx.1 (halfSpan_pos hd hu).le
  have hi := mul_le_mul_of_nonneg_left hx.2 (halfSpan_pos hd hu).le
  dsimp [fromNode, center, halfSpan] at *
  constructor <;> linarith

private theorem toNode_bounds {d r : ℝ} (hd : 0 < d) (hu : d < 1)
    (lo : 1/2 ≤ r) (hi : r ≤ 1 - d^2 / 2) : toNode d r ∈ Set.Icc (-1 : ℝ) 1 := by
  constructor
  · apply (le_div_iff₀ (halfSpan_pos hd hu)).mpr
    dsimp [center, halfSpan]
    linarith
  · apply (div_le_iff₀ (halfSpan_pos hd hu)).mpr
    dsimp [center, halfSpan]
    linarith

private theorem denominator_pos (n : ℕ) {d : ℝ} (hd : 0 < d) (hu : d < 1) :
    0 < 1 + (Chebyshev.T ℝ n).eval (exterior d) := by
  linarith [Chebyshev.one_le_eval_T_real (n : ℤ) (exterior_gt hd hu).le]

theorem error_pos (n : ℕ) {d : ℝ} (hd : 0 < d) (hu : d < 1) : 0 < error n d :=
  div_pos (by norm_num) (denominator_pos n hd hu)

/-- One extrapolation coefficient at the active Chebyshev extrema. -/
private def coefficient (n : ℕ) (x : ℝ) (i : ℕ) : ℝ :=
  (Lagrange.basis (Finset.range (n+1)) (Chebyshev.node n) i).eval x

private theorem extrapolate {n : ℕ} (x : ℝ) (p : ℝ[X]) (hp : p.natDegree ≤ n) :
    ∑ i : Fin (n+1), coefficient n x i * p.eval (Chebyshev.node n i) = p.eval x := by
  have deg : p.degree < (Finset.range (n+1)).card := by
    rw [Finset.card_range]
    exact (degree_le_of_natDegree_le hp).trans_lt (by exact_mod_cast Nat.lt_succ_self n)
  have interp := congrArg (Polynomial.eval x)
    (Lagrange.eq_interpolate (Chebyshev.strictAntiOn_node n).injOn deg)
  rw [Fin.sum_univ_eq_sum_range (fun i => coefficient n x i * p.eval (Chebyshev.node n i))]
  simpa only [Lagrange.interpolate_apply, eval_finsetSum, eval_mul, eval_C, coefficient, mul_comm]
    using interp.symm

private theorem sign_coefficient {n i : ℕ} (hi : i ≤ n) {x : ℝ} (hx : 1 < x) :
    0 < (-1 : ℝ)^i * coefficient n x i := by
  let nodes := (Finset.range (n+1)).erase i
  let den := ∏ j ∈ nodes, (Chebyshev.node n i - Chebyshev.node n j)
  let num := ∏ j ∈ nodes, (x - Chebyshev.node n j)
  have hnum : 0 < num := Finset.prod_pos fun j _ =>
    sub_pos.mpr ((Chebyshev.node_mem_Icc (n := n) (i := j)).2.trans_lt hx)
  have hden : 0 < (-1 : ℝ)^i * den := Chebyshev.zero_lt_prod_node_sub_node hi
  have val : coefficient n x i = den⁻¹ * num := by
    simp only [coefficient, Lagrange.basis, Lagrange.basisDivisor, eval_prod, eval_mul,
      eval_C, eval_sub, eval_X, Finset.prod_mul_distrib, Finset.prod_inv_distrib, den, num, nodes]
  rw [val, ← mul_assoc]
  apply mul_pos _ hnum
  have signInv : ((-1 : ℝ)^i)⁻¹ = (-1)^i := by rw [← inv_pow]; norm_num
  simpa only [mul_inv_rev, signInv, mul_comm] using inv_pos.mpr hden

/-- The signed extrapolation weights sum to one and their total variation is the
exterior Chebyshev value. These two identities normalize both positive patches. -/
private theorem coefficient_sums (n : ℕ) {x : ℝ} (hx : 1 < x) :
    (∑ i : Fin (n+1), coefficient n x i) = 1 ∧
    (∑ i : Fin (n+1), |coefficient n x i|) = (Chebyshev.T ℝ n).eval x := by
  constructor
  · simpa using extrapolate x (1 : ℝ[X]) (by simp : (1 : ℝ[X]).natDegree ≤ n)
  · have interp := extrapolate (n := n) x (Chebyshev.T ℝ n) (by simp [Chebyshev.natDegree_T])
    rw [← interp]
    apply Finset.sum_congr rfl
    intro i _
    have hi : (i : ℕ) ≤ n := Nat.le_of_lt_succ i.isLt
    rw [Chebyshev.eval_T_real_node (Finset.mem_Iic.mpr hi), mul_comm]
    rw [← abs_of_pos (sign_coefficient hi hx), abs_mul, abs_neg_one_pow, one_mul]

private def affine (a b : ℝ) : ℝ[X] := C a * X + C b

private theorem affine_degree (a b : ℝ) : (affine a b).natDegree ≤ 1 :=
  (natDegree_add_le ..).trans (max_le ((natDegree_C_mul_le ..).trans natDegree_X_le) (by simp))

private theorem affine_eval (a b x : ℝ) : (affine a b).eval x = a*x+b := by simp [affine]

/-- On each active rate the residual is the scaled Chebyshev polynomial. At
the inert rate the same magnitude is reached with the opposite sign. -/
def estimatePoly (n : ℕ) (d : ℝ) : ℝ[X] :=
  C 2 - C (error n d) * (Chebyshev.T ℝ n).comp
    (affine (halfSpan d)⁻¹ (-(center d / halfSpan d)))

theorem estimatePoly_degree (n : ℕ) (d : ℝ) : (estimatePoly n d).natDegree ≤ n := by
  apply (natDegree_sub_le ..).trans
  apply max_le (by simp)
  apply (natDegree_C_mul_le ..).trans
  apply natDegree_comp_le.trans
  rw [Chebyshev.natDegree_T, Int.natAbs_natCast]
  simpa using Nat.mul_le_mul_left n (affine_degree (halfSpan d)⁻¹ (-(center d / halfSpan d)))

private theorem estimatePoly_eval (n : ℕ) (d r : ℝ) :
    (estimatePoly n d).eval r = 2 - error n d * (Chebyshev.T ℝ n).eval (toNode d r) := by
  simp only [estimatePoly, eval_sub, eval_C, eval_mul, eval_comp, affine_eval]
  rw [show (halfSpan d)⁻¹ * r + -(center d / halfSpan d) = toNode d r by unfold toNode; ring]

/-- Admitted rates comprise one active interval and a separate inert point. -/
def RateAllowed (d r : ℝ) : Prop := r = 1 ∨ (1/2 ≤ r ∧ r ≤ 1-d^2/2)

def rateTarget (r : ℝ) : ℝ := if r = 1 then 0 else 2

theorem estimatePoly_rate_error (n : ℕ) {d r : ℝ} (hd : 0 < d) (hu : d < 1)
    (hr : RateAllowed d r) : |rateTarget r - (estimatePoly n d).eval r| ≤ error n d := by
  rw [estimatePoly_eval]
  have he₀ := (error_pos n hd hu).le
  rcases hr with rfl | ⟨lo, hi⟩
  · have bal : 2 - error n d * (Chebyshev.T ℝ n).eval (exterior d) = error n d := by
      unfold error
      field_simp [(denominator_pos n hd hu).ne']
      ring
    simp [rateTarget, toNode_one, bal, abs_of_nonneg he₀]
  · have ne : r ≠ 1 := by nlinarith [sq_pos_of_pos hd]
    have b := Chebyshev.abs_eval_T_real_le_one (n : ℤ) (abs_le.mpr (toNode_bounds hd hu lo hi))
    simp only [rateTarget, if_neg ne, sub_sub_cancel, abs_mul, abs_of_nonneg he₀]
    simpa only [mul_one] using mul_le_mul_of_nonneg_left b he₀

theorem estimatePoly_error (n : ℕ) {d : ℝ} (hd : 0 < d) (hu : d < 1) (e : ℝ)
    (he : e = 0 ∨ (d ≤ |e| ∧ |e| ≤ 1)) :
    |target e - (estimatePoly n d).eval (rate e)| ≤ error n d := by
  have same : rateTarget (rate e) = target e := by simp [rateTarget, rate, target]
  rw [← same]
  apply estimatePoly_rate_error n hd hu
  rcases he with rfl | ⟨lo, hi⟩
  · exact Or.inl (by norm_num [rate])
  · right
    dsimp [rate]
    constructor
    · nlinarith [mul_nonneg (sub_nonneg.mpr hi) (by positivity : 0 ≤ 1+|e|), sq_abs e]
    · nlinarith [mul_nonneg (sub_nonneg.mpr lo) (by positivity : 0 ≤ |e|+d), sq_abs e]

/-- A zero-voltage heat is the drop in the rate moment, multiplied by two. -/
theorem Patch.zero_heat (P : Patch) (t : ℕ) :
    P.heat t 0 = 2 * (P.moment t - P.moment (t+1)) := by
  simp only [Patch.heat, Patch.moment, ← Finset.sum_sub_distrib, Finset.mul_sum, zero_add]
  apply Finset.sum_congr rfl
  intro i _
  rw [pow_succ]
  unfold rate
  ring

private theorem prefix_moment (P : Patch) (k : ℕ) :
    P.moment k = P.mass - (∑ t ∈ Finset.range k, P.heat t 0) / 2 := by
  induction k with
  | zero => simp [Patch.moment, Patch.mass]
  | succ k ih =>
    rw [Finset.sum_range_succ, P.zero_heat]
    linarith

/-- The polynomial estimator uses exactly the supplied `n` consecutive zero
voltage readings, starting at epoch zero, and the known initial mass. -/
def zeroEstimate (n : ℕ) (d M : ℝ) (H : Fin n → ℝ) : ℝ :=
  ∑ k ∈ Finset.range (n+1), (estimatePoly n d).coeff k *
    (M - (∑ t ∈ Finset.range k, if ht : t < n then H ⟨t, ht⟩ else 0) / 2)

private theorem zeroEstimate_eval (n : ℕ) (d : ℝ) (P : Patch) :
    zeroEstimate n d P.mass (fun t => P.heat t 0) =
      ∑ i, P.weight i * (estimatePoly n d).eval (rate (P.drive i)) := by
  have degree : (estimatePoly n d).natDegree < n+1 := Nat.lt_succ_of_le (estimatePoly_degree n d)
  simp only [zeroEstimate, eval_eq_sum_range' degree, Finset.mul_sum]
  rw [Finset.sum_comm (s := Finset.univ)]
  apply Finset.sum_congr rfl
  intro k hk
  have hk' := Finset.mem_range.mp hk
  have truncated : (∑ t ∈ Finset.range k, if h : t < n then P.heat t 0 else 0) =
      ∑ t ∈ Finset.range k, P.heat t 0 :=
    Finset.sum_congr rfl fun t ht => if_pos (by have := Finset.mem_range.mp ht; omega)
  rw [truncated, ← prefix_moment, Patch.moment, Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ => by ring

theorem zeroEstimate_bound (n : ℕ) {d M : ℝ} (hd : 0 < d) (hu : d < 1) (P : Patch)
    (hP : P.Admitted d M) :
    |P.lifetime - zeroEstimate n d M (fun t => P.heat t 0)| ≤ M * error n d := by
  rw [← hP.1, zeroEstimate_eval, Patch.lifetime, ← Finset.sum_sub_distrib, Patch.mass,
    Finset.sum_mul]
  apply (Finset.abs_sum_le_sum_abs _ _).trans
  apply Finset.sum_le_sum
  intro i _
  rw [← mul_sub, abs_mul, abs_of_pos (hP.2 i).1]
  exact mul_le_mul_of_nonneg_left (estimatePoly_error n hd hu _ (hP.2 i).2) (hP.2 i).1.le

/-- Physical lift of finitely many rates. Zero weights are removed before the
positive conductance is split equally between opposite signs. -/
def symmetricPatch {ι : Type} [Fintype ι] (r w : ι → ℝ) : Patch := by
  classical
  exact ⟨{i // 0 < w i} × Bool,
    fun k => if k.2 then Real.sqrt (2*(1-r k.1)) else -Real.sqrt (2*(1-r k.1)),
    fun k => w k.1 / 2⟩

private theorem lift_sum {ι : Type} [Fintype ι] (r w : ι → ℝ) (hw : ∀ i, 0 ≤ w i)
    (f : ℝ → ℝ) :
    (∑ k, (symmetricPatch r w).weight k * f ((symmetricPatch r w).drive k)) =
      ∑ i, w i / 2 * (f (Real.sqrt (2*(1-r i))) + f (-Real.sqrt (2*(1-r i)))) := by
  classical
  let g (i : ι) := w i / 2 * (f (Real.sqrt (2*(1-r i))) + f (-Real.sqrt (2*(1-r i))))
  change (∑ k : {i // 0 < w i} × Bool, _) = ∑ i, g i
  rw [Fintype.sum_prod_type]
  simp only [symmetricPatch, Fintype.sum_bool, ↓reduceIte, Bool.false_eq_true,
    ← mul_add]
  change (∑ i : {i // 0 < w i}, g i) = ∑ i, g i
  rw [← Finset.sum_subtype (Finset.univ.filter fun i => 0 < w i) (by simp) g, Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro i _
  by_cases hi : 0 < w i
  · simp [hi]
  · simp [g, le_antisymm (le_of_not_gt hi) (hw i)]

private theorem allowed_le_one {d r : ℝ} (hr : RateAllowed d r) : r ≤ 1 := by
  rcases hr with rfl | h
  · exact le_rfl
  · linarith [h.2, sq_nonneg d]

private theorem lift_mass {ι : Type} [Fintype ι] (r w : ι → ℝ) (hw : ∀ i, 0 ≤ w i) :
    (symmetricPatch r w).mass = ∑ i, w i := by
  simpa only [Patch.mass, mul_one] using (lift_sum r w hw (fun _ => (1 : ℝ))).trans
    (Finset.sum_congr rfl fun i _ => show w i / 2 * (1+1) = w i by ring)

/-- The physical lift preserves the prescribed mass and drive support. -/
theorem symmetric_admitted {ι : Type} [Fintype ι] {d M : ℝ} (hd : 0 < d)
    (r w : ι → ℝ) (hr : ∀ i, RateAllowed d (r i)) (hw : ∀ i, 0 ≤ w i)
    (mass : ∑ i, w i = M) : (symmetricPatch r w).Admitted d M := by
  refine ⟨(lift_mass r w hw).trans mass, ?_⟩
  rintro ⟨i, b⟩
  have pos := i.property
  constructor
  · exact div_pos pos (by norm_num)
  · rcases hr i with he | ⟨lo, hi⟩
    · left
      cases b <;> simp [symmetricPatch, he]
    · right
      have sq := Real.sq_sqrt (by linarith [sq_nonneg d] : 0 ≤ 2*(1-r i))
      have nonneg := Real.sqrt_nonneg (2*(1-r i))
      have bd : d ≤ Real.sqrt (2*(1-r i)) ∧ Real.sqrt (2*(1-r i)) ≤ 1 :=
        ⟨by nlinarith, by nlinarith⟩
      cases b <;> simpa [symmetricPatch, -Real.sqrt_mul, abs_of_nonneg nonneg] using bd

/-- The signed moment vanishes at every epoch. Thus the entire voltage curve
of a symmetric patch uses just the two consecutive rate moments. -/
theorem symmetric_heat {ι : Type} [Fintype ι] (r w : ι → ℝ) (hr : ∀ i, r i ≤ 1)
    (hw : ∀ i, 0 ≤ w i) (t : ℕ) (v : ℝ) :
    (symmetricPatch r w).heat t v =
      (v^2 + 2) * (∑ i, w i * r i^t) - 2 * (∑ i, w i * r i^(t+1)) := by
  simp only [Patch.heat, mul_assoc]
  rw [lift_sum r w hw (fun e => rate e ^ t * (v+e)^2), Finset.mul_sum, Finset.mul_sum,
    ← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro i _
  let e := Real.sqrt (2*(1-r i))
  have sq : e^2 = 2*(1-r i) := Real.sq_sqrt (by linarith [hr i])
  have re : rate e = r i := by dsimp [rate]; linarith only [sq]
  have rn : rate (-e) = r i := by simpa [rate] using re
  change w i / 2 * (rate e ^ t * (v+e)^2 + rate (-e) ^ t * (v + -e)^2) = _
  rw [re, rn, pow_succ]
  linear_combination w i * r i ^ t * sq

/-- Each non-inert rate contributes twice its conductance to lifetime heat. -/
theorem symmetric_lifetime {ι : Type} [Fintype ι] (r w : ι → ℝ) (hr : ∀ i, r i ≤ 1)
    (hw : ∀ i, 0 ≤ w i) :
    (symmetricPatch r w).lifetime = ∑ i, if r i = 1 then 0 else 2 * w i := by
  rw [Patch.lifetime, lift_sum r w hw]
  apply Finset.sum_congr rfl
  intro i _
  by_cases hi : r i = 1
  · simp [hi, target]
  · have pos : 0 < Real.sqrt (2*(1-r i)) :=
      Real.sqrt_pos.mpr (by linarith [lt_of_le_of_ne (hr i) hi])
    simp only [if_neg hi, target, if_neg pos.ne', neg_eq_zero]
    ring

theorem symmetric_moment {ι : Type} [Fintype ι] (r w : ι → ℝ) (hr : ∀ i, r i ≤ 1)
    (hw : ∀ i, 0 ≤ w i) (k : ℕ) :
    (symmetricPatch r w).moment k = ∑ i, w i * r i^k := by
  rw [Patch.moment, lift_sum r w hw (fun e => rate e ^ k)]
  apply Finset.sum_congr rfl
  intro i _
  have sq := Real.sq_sqrt (by linarith [hr i] : 0 ≤ 2*(1-r i))
  have re : rate (Real.sqrt (2*(1-r i))) = r i := by dsimp [rate]; linarith only [sq]
  have rn : rate (-Real.sqrt (2*(1-r i))) = r i := by simpa [rate] using re
  rw [re, rn]
  ring

private theorem extrapolate_rates {n : ℕ} (p : ℝ[X]) (hp : p.natDegree ≤ n)
    {d : ℝ} (hd : 0 < d) (hu : d < 1) :
    (∑ i : Fin (n+1), coefficient n (exterior d) i *
      p.eval (fromNode d (Chebyshev.node n i))) = p.eval 1 := by
  let q := p.comp (affine (halfSpan d) (center d))
  have hq : q.natDegree ≤ n := natDegree_comp_le.trans <|
    (Nat.mul_le_mul_left _ (affine_degree ..)).trans (by simpa using hp)
  have values (x : ℝ) : q.eval x = p.eval (fromNode d x) := by
    simp only [q, eval_comp, affine_eval, fromNode, add_comm]
  simpa only [values, fromNode_exterior hd hu] using extrapolate (exterior d) q hq

/-- The balanced polynomial attains the best uniform degree-`n` error on the
active interval together with the isolated point. Extrapolating from the
active extrema proves optimality even at degree zero. -/
theorem best_polynomial_error (n : ℕ) {d : ℝ} (hd : 0 < d) (hu : d < 1) :
    IsLeast {R : ℝ | ∃ p : ℝ[X], p.natDegree ≤ n ∧
      ∀ r, RateAllowed d r → |rateTarget r - p.eval r| ≤ R} (error n d) := by
  refine ⟨⟨estimatePoly n d, estimatePoly_degree n d, fun _ => estimatePoly_rate_error n hd hu⟩, ?_⟩
  rintro R ⟨p, degree, bound⟩
  let c (i : Fin (n+1)) := coefficient n (exterior d) i
  let r (i : Fin (n+1)) := fromNode d (Chebyshev.node n i)
  obtain ⟨hc, habs⟩ := coefficient_sums n (exterior_gt hd hu)
  change ∑ i, c i = 1 at hc
  change ∑ i, |c i| = (Chebyshev.T ℝ n).eval (exterior d) at habs
  have epi : (∑ i, c i * p.eval (r i)) = p.eval 1 := extrapolate_rates p degree hd hu
  have residual : (∑ i, c i * (2-p.eval (r i))) + p.eval 1 = 2 := by
    simp only [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, hc, epi]
    ring
  have active (i : Fin (n+1)) : |2 - p.eval (r i)| ≤ R := by
    have hr := fromNode_bounds hd hu (Chebyshev.node_mem_Icc (n := n) (i := i))
    have ne : r i ≠ 1 := by
      dsimp [r]
      nlinarith [hr.2, sq_pos_of_pos hd]
    simpa only [rateTarget, if_neg ne] using bound (r i) (Or.inr hr)
  have inertAbs : |p.eval 1| ≤ R := by simpa [rateTarget] using bound 1 (Or.inl rfl)
  have inert : p.eval 1 ≤ R := (le_abs_self _).trans inertAbs
  have upper : (∑ i, c i * (2-p.eval (r i))) ≤ (Chebyshev.T ℝ n).eval (exterior d) * R := by
    rw [← habs, Finset.sum_mul]
    exact Finset.sum_le_sum fun i _ =>
      (le_abs_self _).trans (by
        rw [abs_mul]
        exact mul_le_mul_of_nonneg_left (active i) (abs_nonneg _))
  apply (div_le_iff₀ (denominator_pos n hd hu)).mpr
  nlinarith only [upper, inert, residual]

/-- A single finite set of rates and a single finite set of signed drives
cover both patches. The inert drive needs only one label. -/
def JointSupport (n : ℕ) (P Q : Patch) : Prop :=
  ∃ rates drives : Finset ℝ, rates.card ≤ n+2 ∧ drives.card ≤ 2*n+3 ∧
    (∀ i, rate (P.drive i) ∈ rates ∧ P.drive i ∈ drives) ∧
    (∀ i, rate (Q.drive i) ∈ rates ∧ Q.drive i ∈ drives)

private theorem symmetric_support {n : ℕ} (r w u : Option (Fin (n+1)) → ℝ)
    (inert : r none = 1) (hr : ∀ i, r i ≤ 1) :
    JointSupport n (symmetricPatch r w) (symmetricPatch r u) := by
  classical
  let mag (j : Option (Fin (n+1))) := Real.sqrt (2*(1-r j))
  let signed (j : Option (Fin (n+1) × Bool)) := j.elim 0
    (fun k => if k.2 then mag (some k.1) else -mag (some k.1))
  refine ⟨Finset.univ.image r, Finset.univ.image signed, ?_, ?_, ?_⟩
  · apply Finset.card_image_le.trans
    simp
  · apply Finset.card_image_le.trans
    simp
    omega
  · have cover (g : Option (Fin (n+1)) → ℝ) (i : (symmetricPatch r g).Face) :
        rate ((symmetricPatch r g).drive i) ∈ Finset.univ.image r ∧
          (symmetricPatch r g).drive i ∈ Finset.univ.image signed := by
      rcases i with ⟨⟨j, _⟩, b⟩
      have sq : (mag j)^2 = 2*(1-r j) := Real.sq_sqrt (by linarith [hr j])
      change rate (if b then mag j else -mag j) ∈ _ ∧ (if b then mag j else -mag j) ∈ _
      constructor
      · apply Finset.mem_image.mpr
        refine ⟨j, Finset.mem_univ _, ?_⟩
        cases b <;> simp only [rate, ↓reduceIte, Bool.false_eq_true, neg_sq, sq] <;> ring
      · cases j with
        | none =>
          have hz : mag none = 0 := by simp [mag, inert]
          exact Finset.mem_image.mpr ⟨none, Finset.mem_univ _, by simp [signed, hz]⟩
        | some a => exact Finset.mem_image.mpr ⟨some (a, b), Finset.mem_univ _, rfl⟩
    exact ⟨cover w, cover u⟩

/-- Two positive finite patches of the prescribed mass share every rate moment
through degree `n`. Their symmetric physical lifts agree at every real voltage
for every `t < n` and attain the full lifetime gap. This includes degree zero. -/
theorem extremal_patches_with_support (n : ℕ) {d M : ℝ} (hd : 0 < d) (hu : d < 1) (hM : 0 ≤ M) :
    ∃ P Q : Patch, P.Admitted d M ∧ Q.Admitted d M ∧
      (∀ k ≤ n, P.moment k = Q.moment k) ∧
      (∀ t < n, ∀ v, P.heat t v = Q.heat t v) ∧
      P.lifetime - Q.lifetime = 2 * M * error n d ∧ JointSupport n P Q := by
  let x := exterior d
  let T := (Chebyshev.T ℝ n).eval x
  let c (i : Fin (n+1)) := coefficient n x i
  let a (i : Fin (n+1)) := (|c i| + c i) / 2
  let b (i : Fin (n+1)) := (|c i| - c i) / 2
  let s := M * error n d
  have hs : 0 ≤ s := mul_nonneg hM (error_pos n hd hu).le
  have scale : s * (1+T) = 2*M := by
    dsimp [s, T, x, error]
    field_simp [(denominator_pos n hd hu).ne']
  obtain ⟨hc, habs⟩ := coefficient_sums n (exterior_gt hd hu)
  change ∑ i, c i = 1 at hc
  change ∑ i, |c i| = T at habs
  have aSum : (∑ i, a i) = (T+1)/2 := by
    simp only [a, ← Finset.sum_div, Finset.sum_add_distrib, hc, habs]
  have bSum : (∑ i, b i) = (T-1)/2 := by
    simp only [b, ← Finset.sum_div, Finset.sum_sub_distrib, hc, habs]
  let rA (i : Fin (n+1)) := fromNode d (Chebyshev.node n i)
  let r (j : Option (Fin (n+1))) := j.elim 1 rA
  let w (j : Option (Fin (n+1))) := j.elim 0 (fun i => s * a i)
  let u (j : Option (Fin (n+1))) := j.elim s (fun i => s * b i)
  have hrA (i : Fin (n+1)) : 1/2 ≤ rA i ∧ rA i ≤ 1-d^2/2 :=
    fromNode_bounds hd hu Chebyshev.node_mem_Icc
  have hrAne (i : Fin (n+1)) : rA i ≠ 1 := by
    have hi := (hrA i).2
    nlinarith [sq_pos_of_pos hd]
  have hr (j) : RateAllowed d (r j) := by
    cases j with
    | none => exact Or.inl rfl
    | some i => exact Or.inr (hrA i)
  have hr₁ (j) : r j ≤ 1 := allowed_le_one (hr j)
  have hw (j) : 0 ≤ w j := by
    cases j with
    | none => exact le_rfl
    | some i => exact mul_nonneg hs (by dsimp [a]; linarith [neg_abs_le (c i)])
  have hu' (j) : 0 ≤ u j := by
    cases j with
    | none => exact hs
    | some i => exact mul_nonneg hs (by dsimp [b]; linarith [le_abs_self (c i)])
  have mw : ∑ j, w j = M := by
    simp only [w, Fintype.sum_option, Option.elim, zero_add, ← Finset.mul_sum, aSum]
    linarith only [scale]
  have mu : ∑ j, u j = M := by
    simp only [u, Fintype.sum_option, Option.elim, ← Finset.mul_sum, bSum]
    linarith only [scale]
  have same (k : ℕ) (hk : k ≤ n) : ∑ j, w j * r j ^ k = ∑ j, u j * r j ^ k := by
    have reproduce : ∑ i, c i * rA i^k = 1 := by
      simpa only [eval_pow, eval_X, one_pow] using
        extrapolate_rates (X^k : ℝ[X]) (by simpa using hk) hd hu
    have diff : ∑ i, s*a i*rA i^k - ∑ i, s*b i*rA i^k = s := by
      calc
        _ = ∑ i, s * (c i * rA i^k) := by
          rw [← Finset.sum_sub_distrib]
          exact Finset.sum_congr rfl fun i _ => by dsimp [a, b]; ring
        _ = s := by rw [← Finset.mul_sum, reproduce, mul_one]
    simp only [w, u, r, Fintype.sum_option, Option.elim, zero_add, one_pow, mul_one]
    linarith only [diff]
  refine ⟨symmetricPatch r w, symmetricPatch r u, symmetric_admitted hd r w hr hw mw,
    symmetric_admitted hd r u hr hu' mu, ?_, ?_, ?_, symmetric_support r w u rfl hr₁⟩
  · intro k hk
    rw [symmetric_moment r w hr₁ hw, symmetric_moment r u hr₁ hu', same k hk]
  · intro t ht v
    rw [symmetric_heat r w hr₁ hw, symmetric_heat r u hr₁ hu', same t ht.le, same (t+1) ht]
  · rw [symmetric_lifetime r w hr₁ hw, symmetric_lifetime r u hr₁ hu']
    simp only [Fintype.sum_option, r, w, u, Option.elim, eq_self, ↓reduceIte, if_neg (hrAne _), zero_add,
      ← Finset.mul_sum, aSum, bSum]
    dsimp only [s]
    ring

/-- The finite pair attains the sharp gap even when every signed voltage is
available through the specified degree horizon. -/
theorem extremal_patches (n : ℕ) {d M : ℝ} (hd : 0 < d) (hu : d < 1) (hM : 0 ≤ M) :
    ∃ P Q : Patch, P.Admitted d M ∧ Q.Admitted d M ∧
      (∀ k ≤ n, P.moment k = Q.moment k) ∧
      (∀ t < n, ∀ v, P.heat t v = Q.heat t v) ∧
      P.lifetime - Q.lifetime = 2 * M * error n d := by
  obtain ⟨P, Q, hP, hQ, moments, reads, gap, _⟩ := extremal_patches_with_support n hd hu hM
  exact ⟨P, Q, hP, hQ, moments, reads, gap⟩

/-- Maximum lifetime diameter of any exact full-voltage record through the
deadline, attained by two finite states. The upper bound uses only the zero
entry at each of the `N+1` epochs. -/
theorem noiseless_width (N : ℕ) {d M : ℝ} (hd : 0 < d) (hu : d < 1) (hM : 0 ≤ M) :
    IsGreatest {w : ℝ | ∃ P Q : Patch, P.Admitted d M ∧ Q.Admitted d M ∧
      P.record N = Q.record N ∧ P.lifetime - Q.lifetime = w}
      (2 * M * error (N+1) d) := by
  obtain ⟨P, Q, hp, hq, _, same, gap⟩ := extremal_patches (N+1) hd hu hM
  refine ⟨⟨P, Q, hp, hq, funext (fun t => funext (same t t.isLt)), gap⟩, ?_⟩
  rintro w ⟨A, B, ha, hb, eqn, rfl⟩
  have eq₀ : (fun t : Fin (N+1) => A.heat t 0) = (fun t : Fin (N+1) => B.heat t 0) :=
    funext fun t => congrFun (congrFun eqn t) 0
  have upper := (abs_le.mp (zeroEstimate_bound (N+1) hd hu A ha)).2
  have lower := (abs_le.mp (zeroEstimate_bound (N+1) hd hu B hb)).1
  rw [eq₀] at upper
  linarith only [upper, lower]

/-- Every estimator using the full response table, including any deterministic
adaptive selection of its entries, has worst-case radius at least the displayed
value. The consecutive zero-voltage estimator attains it. -/
theorem noiseless_radius (N : ℕ) {d M : ℝ} (hd : 0 < d) (hu : d < 1) (hM : 0 ≤ M) :
    IsLeast {R : ℝ | ∃ estimate : (Fin (N+1) → ℝ → ℝ) → ℝ, ∀ P : Patch,
      P.Admitted d M → |P.lifetime - estimate (P.record N)| ≤ R} (M * error (N+1) d) := by
  refine ⟨⟨fun y => zeroEstimate (N+1) d M (fun t => y t 0),
    fun P h => zeroEstimate_bound (N+1) hd hu P h⟩, ?_⟩
  rintro R ⟨estimate, cert⟩
  obtain ⟨P, Q, hP, hQ, same, gap⟩ := (noiseless_width N hd hu hM).1
  have upper := (abs_le.mp (cert P hP)).2
  have lower := (abs_le.mp (cert Q hQ)).1
  rw [same] at upper
  linarith only [upper, lower, gap]

end

end Max.FrozenPatchNoiselessProbeWidth

/-- info: 'Max.FrozenPatchNoiselessProbeWidth.best_polynomial_error' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.FrozenPatchNoiselessProbeWidth.best_polynomial_error

/-- info: 'Max.FrozenPatchNoiselessProbeWidth.extremal_patches_with_support' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.FrozenPatchNoiselessProbeWidth.extremal_patches_with_support

/-- info: 'Max.FrozenPatchNoiselessProbeWidth.noiseless_width' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.FrozenPatchNoiselessProbeWidth.noiseless_width

/-- info: 'Max.FrozenPatchNoiselessProbeWidth.noiseless_radius' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.FrozenPatchNoiselessProbeWidth.noiseless_radius

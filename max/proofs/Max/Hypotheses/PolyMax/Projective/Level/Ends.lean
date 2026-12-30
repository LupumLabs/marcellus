import Max.Hypotheses.PolyMax.Projective.Level.Local
import Max.Hypotheses.PolyMax.Projective.Level.Nodes

/-! # A uniform lower bound at the nodes

Take distinct nodes, nonzero coefficients and a positive exponent. The size of a
monic polynomial of degree 2a+2 is the largest absolute value of its other
coefficients. `floor` bounds the values at the nodes of every polynomial with the
first 2a+1 rows from below by a fixed positive multiple of the larger of one and
its size. Otherwise a limit of normalized polynomials is a nonzero polynomial of
degree at most 2a+2 without negative values, and a limit of the normalized
weights is a nonzero vector that kills the first 2a+1 powers and is supported on
its real roots among the nodes. There are at most a+1 of them, too few for such
a vector.

So the missing row is bounded on these polynomials by `top_bounded`, and by
`top_small` it is small where the size is large.
-/

namespace Max.Hypotheses.PolyMax.Projective.Moments.Level

open Filter Topology Finset Polynomial

set_option autoImplicit false
noncomputable section

variable {n a : ℕ} {t c : Fin n → ℝ} {α : ℝ} {Q : ℝ[X]}

/-- The largest absolute value of a coefficient of degree at most 2a+1. -/
def size (a : ℕ) (Q : ℝ[X]) : ℝ := ‖fun i : Fin (2*a+2) => Q.coeff i‖

/-- The lower coefficients of a polynomial of the chart are its coordinates. -/
theorem coeff_poly (q : Fin (2*a+2) → ℝ) (i : Fin (2*a+2)) : (poly a q).coeff i = q i := by
  rw [poly,coeff_add,coeff_X_pow,if_neg (by omega),zero_add,lower_coeff]

/-- In the chart the size is the norm of the coordinates. -/
theorem size_poly (q : Fin (2*a+2) → ℝ) : size a (poly a q) = ‖q‖ :=
  congrArg norm (funext fun i => coeff_poly q i)

/-- A nonzero real polynomial without negative values has at most half its degree
distinct real roots. -/
theorem roots_card {R : ℝ[X]} (ne : R ≠ 0) (nonneg : ∀ x, 0 ≤ R.eval x) (S : Finset ℝ)
    (zero : ∀ x ∈ S, R.eval x = 0) : 2 * S.card ≤ R.natDegree := by
  classical
  have double (x) (hx : x ∈ S) : 2 ≤ R.roots.count x := by
    rw [count_roots]
    refine (one_lt_rootMultiplicity_iff_isRoot ne).mpr ⟨zero x hx,?_⟩
    have least : IsLocalMin (fun y => R.eval y) x :=
      Filter.Eventually.of_forall fun y => (zero x hx).le.trans (nonneg y)
    rw [IsRoot.def,← Polynomial.deriv]
    exact least.deriv_eq_zero
  have sub : S ⊆ R.roots.toFinset := fun x hx =>
    Multiset.mem_toFinset.mpr ((mem_roots ne).mpr (zero x hx))
  calc 2 * S.card = ∑ _x ∈ S, 2 := by simp [mul_comm]
    _ ≤ ∑ x ∈ S, R.roots.count x := sum_le_sum double
    _ ≤ ∑ x ∈ R.roots.toFinset, R.roots.count x := sum_le_sum_of_subset sub
    _ = R.roots.card := Multiset.toFinset_sum_count_eq _
    _ ≤ R.natDegree := card_roots' R

/-- The value at x of the polynomial with the coefficients r. -/
private def val (a : ℕ) (r : Fin (2*a+2+1) → ℝ) (x : ℝ) : ℝ := ∑ i, r i * x ^ (i : ℕ)

/-- A compact set that contains the normalized coefficients of the polynomials with
the first 2a+1 rows, paired with their normalized weights. -/
private def limits (t c : Fin n → ℝ) (α : ℝ) (a : ℕ) :
    Set ((Fin (2*a+2+1) → ℝ) × (Fin n → ℝ)) :=
  {z | ‖z.1‖ = 1 ∧ (∀ x, 0 ≤ val a z.1 x) ∧ (∀ i, 0 ≤ z.2 i) ∧ (∀ i, z.2 i ≤ 1) ∧
    (∃ i, z.2 i = 1) ∧ (∀ m < 2*a+1, ∑ i, c i * z.2 i * t i ^ m = 0) ∧
    ∀ i j, z.2 i * (val a z.1 (t i))^α ≤ (val a z.1 (t j))^α}

private theorem val_continuous (a n : ℕ) (x : ℝ) :
    Continuous fun z : (Fin (2*a+2+1) → ℝ) × (Fin n → ℝ) => val a z.1 x := by
  unfold val
  fun_prop

private theorem limits_compact (t c : Fin n → ℝ) (hα : 0 ≤ α) (a : ℕ) :
    IsCompact (limits t c α a) := by
  have cp (x : ℝ) :
      Continuous fun z : (Fin (2*a+2+1) → ℝ) × (Fin n → ℝ) => (val a z.1 x)^α :=
    (val_continuous a n x).rpow_const fun _ => Or.inr hα
  have weight (i : Fin n) :
      Continuous fun z : (Fin (2*a+2+1) → ℝ) × (Fin n → ℝ) => z.2 i := by
    fun_prop
  have closed : IsClosed (limits t c α a) := by
    simp only [limits,Set.setOf_and,Set.setOf_forall,Set.setOf_exists]
    exact (isClosed_eq (continuous_norm.comp continuous_fst) continuous_const).inter <|
      (isClosed_iInter fun x => isClosed_le continuous_const (val_continuous a n x)).inter <|
      (isClosed_iInter fun i => isClosed_le continuous_const (weight i)).inter <|
      (isClosed_iInter fun i => isClosed_le (weight i) continuous_const).inter <|
      (isClosed_iUnion_of_finite fun i => isClosed_eq (weight i) continuous_const).inter <|
      (isClosed_iInter fun m => isClosed_iInter fun _ =>
        isClosed_eq (by fun_prop) continuous_const).inter <|
      isClosed_iInter fun i => isClosed_iInter fun j =>
        isClosed_le ((weight i).mul (cp (t i))) (cp (t j))
  refine (isCompact_closedBall (0 : (Fin (2*a+2+1) → ℝ) × (Fin n → ℝ)) 1).of_isClosed_subset
    closed fun z h => ?_
  rw [mem_closedBall_zero_iff,Prod.norm_def]
  refine max_le h.1.le ((pi_norm_le_iff_of_nonneg zero_le_one).mpr fun i => ?_)
  rw [Real.norm_eq_abs,abs_of_nonneg (h.2.2.1 i)]
  exact h.2.2.2.1 i

private theorem limits_pos (inj : Function.Injective t) (nz : ∀ j, c j ≠ 0) (hα : 0 < α)
    {z : (Fin (2*a+2+1) → ℝ) × (Fin n → ℝ)} (h : z ∈ limits t c α a) (j : Fin n) :
    0 < val a z.1 (t j) := by
  obtain ⟨unit,nonneg,low,-,⟨k,one⟩,rows,ratio⟩ := h
  refine lt_of_le_of_ne (nonneg _) fun zero => ?_
  let R : ℝ[X] := ∑ i : Fin (2*a+2+1), C (z.1 i) * X ^ (i : ℕ)
  have ev (x : ℝ) : R.eval x = val a z.1 x := by simp [R,val,eval_finsetSum]
  have ne : R ≠ 0 := by
    intro eq
    have all : z.1 = 0 := funext fun i => by
      have := congrArg (fun P : ℝ[X] => P.coeff i) eq
      simpa [R,coeff_X_pow,Fin.val_inj] using this
    rw [all,norm_zero] at unit
    exact zero_ne_one unit
  have deg : R.natDegree ≤ 2*a+2 :=
    natDegree_sum_le_of_forall_le _ _ fun i _ =>
      (natDegree_C_mul_X_pow_le _ _).trans (by omega)
  let S := univ.filter fun i => val a z.1 (t i) = 0
  have card : S.card ≤ 2*a+1 := by
    have double := roots_card ne (fun x => (ev x).symm ▸ nonneg x) (S.image t) fun x hx => by
      obtain ⟨i,hi,rfl⟩ := mem_image.mp hx
      rw [ev]
      exact (mem_filter.mp hi).2
    rw [card_image_of_injective S inj] at double
    omega
  have off (i) (hi : i ∉ S) : c i * z.2 i = 0 := by
    have vpos : 0 < val a z.1 (t i) :=
      lt_of_le_of_ne (nonneg _) fun eq => hi (mem_filter.mpr ⟨mem_univ i,eq.symm⟩)
    have le := ratio i j
    rw [← zero,Real.zero_rpow hα.ne'] at le
    have none : z.2 i ≤ 0 := nonpos_of_mul_nonpos_left le (Real.rpow_pos_of_pos vpos α)
    rw [le_antisymm none (low i),mul_zero]
  have bad := congrFun (vanish (u := fun i => c i * z.2 i) inj rows card off) k
  simp only [Pi.zero_apply] at bad
  rw [one,mul_one] at bad
  exact nz k bad

private theorem normalize [Nonempty (Fin n)] (hα : 0 < α)
    (h : Q ∈ Phase.rows t c α (a+1) (2*a+1)) :
    ∃ z ∈ limits t c α a, ∃ S, max 1 (size a Q) ≤ S ∧ ∀ x, Q.eval x = S * val a z.1 x := by
  obtain ⟨monic,deg,pos,rows⟩ := h
  let q : Fin (2*a+2+1) → ℝ := fun i => Q.coeff i
  have lead : q (Fin.last (2*a+2)) = 1 := by
    change Q.coeff (2*a+2) = 1
    rw [show 2*a+2 = Q.natDegree by omega,coeff_natDegree,monic.leadingCoeff]
  have one : 1 ≤ ‖q‖ := by
    have le := norm_le_pi_norm q (Fin.last (2*a+2))
    rwa [lead,norm_one] at le
  have big : size a Q ≤ ‖q‖ :=
    (pi_norm_le_iff_of_nonneg (norm_nonneg q)).mpr fun i => norm_le_pi_norm q i.castSucc
  have S0 : 0 < ‖q‖ := zero_lt_one.trans_le one
  have value (x : ℝ) : Q.eval x = ‖q‖ * val a (‖q‖⁻¹ • q) x := by
    rw [eval_eq_sum_range' (show Q.natDegree < 2*a+2+1 by omega),
      ← Fin.sum_univ_eq_sum_range (fun i => Q.coeff i * x ^ i)]
    simp only [val,Pi.smul_apply,smul_eq_mul,mul_sum]
    refine sum_congr rfl fun i _ => ?_
    rw [← mul_assoc,← mul_assoc,mul_inv_cancel₀ S0.ne',one_mul]
  have scaled (x : ℝ) : val a (‖q‖⁻¹ • q) x = ‖q‖⁻¹ * Q.eval x := by
    rw [value x,← mul_assoc,inv_mul_cancel₀ S0.ne',one_mul]
  obtain ⟨k,-,least⟩ := exists_min_image univ (fun j => Q.eval (t j)) univ_nonempty
  let ρ : Fin n → ℝ := fun i => (Q.eval (t k) / Q.eval (t i))^α
  have ratio (i) : 0 ≤ Q.eval (t k) / Q.eval (t i) := div_nonneg (pos _).le (pos _).le
  have inv : 0 ≤ ‖q‖⁻¹ := inv_nonneg.mpr S0.le
  have unit : ‖‖q‖⁻¹ • q‖ = 1 := by
    rw [norm_smul,norm_inv,norm_norm,inv_mul_cancel₀ S0.ne']
  refine ⟨(‖q‖⁻¹ • q,ρ),⟨unit,fun x => ?_,fun i => Real.rpow_nonneg (ratio i) α,fun i => ?_,
    ⟨k,?_⟩,fun m hm => ?_,fun i j => ?_⟩,‖q‖,max_le one big,value⟩
  · rw [scaled]
    exact mul_nonneg inv (pos x).le
  · exact Real.rpow_le_one (ratio i) ((div_le_one (pos _)).mpr (least i (mem_univ i))) hα.le
  · change (Q.eval (t k) / Q.eval (t k))^α = 1
    rw [div_self (pos _).ne',Real.one_rpow]
  · have eq : ∑ i, c i * ρ i * t i ^ m =
        (Q.eval (t k))^α * ∑ i, c i * t i ^ m / (Q.eval (t i))^α := by
      rw [mul_sum]
      refine sum_congr rfl fun i _ => ?_
      simp only [ρ]
      rw [Real.div_rpow (pos _).le (pos _).le]
      ring
    change ∑ i, c i * ρ i * t i ^ m = 0
    rw [eq,rows m hm,mul_zero]
  · change (Q.eval (t k) / Q.eval (t i))^α * (val a (‖q‖⁻¹ • q) (t i))^α ≤
      (val a (‖q‖⁻¹ • q) (t j))^α
    have term := mul_nonneg inv (pos (t i)).le
    rw [scaled,scaled,← Real.mul_rpow (ratio i) term]
    refine Real.rpow_le_rpow (mul_nonneg (ratio i) term) ?_ hα.le
    rw [show Q.eval (t k) / Q.eval (t i) * (‖q‖⁻¹ * Q.eval (t i)) = ‖q‖⁻¹ * Q.eval (t k) by
      field_simp [(pos (t i)).ne']]
    exact mul_le_mul_of_nonneg_left (least j (mem_univ j)) inv

/-- For distinct nodes, nonzero coefficients and a positive exponent there is θ > 0
such that every polynomial Q with the first 2a+1 rows has value at least θ times
the larger of 1 and the size of Q at every node. -/
theorem floor (inj : Function.Injective t) (nz : ∀ j, c j ≠ 0) (hα : 0 < α) (a : ℕ) :
    ∃ θ > 0, ∀ Q ∈ Phase.rows t c α (a+1) (2*a+1), ∀ j,
      θ * max 1 (size a Q) ≤ Q.eval (t j) := by
  rcases isEmpty_or_nonempty (Fin n) with none | some
  · exact ⟨1,one_pos,fun Q _ j => isEmptyElim j⟩
  rcases (limits t c α a).eq_empty_or_nonempty with empty | full
  · refine ⟨1,one_pos,fun Q h => ?_⟩
    obtain ⟨z,mem,-⟩ := normalize hα h
    exact absurd mem (empty ▸ Set.notMem_empty z)
  have each (j : Fin n) : ∃ θ > 0, ∀ z ∈ limits t c α a, θ ≤ val a z.1 (t j) := by
    obtain ⟨w,mem,least⟩ := (limits_compact t c hα.le a).exists_isMinOn full
      (val_continuous a n (t j)).continuousOn
    exact ⟨_,limits_pos inj nz hα mem j,fun z hz => isMinOn_iff.mp least z hz⟩
  choose θ pos low using each
  obtain ⟨k,-,least⟩ := exists_min_image univ θ univ_nonempty
  refine ⟨θ k,pos k,fun Q h j => ?_⟩
  obtain ⟨z,mem,S,big,value⟩ := normalize hα h
  have S0 : 0 ≤ S := (zero_le_one.trans (le_max_left _ _)).trans big
  rw [value]
  calc θ k * max 1 (size a Q) ≤ θ j * S :=
        mul_le_mul (least j (mem_univ j)) big (zero_le_one.trans (le_max_left _ _)) (pos j).le
    _ = S * θ j := mul_comm _ _
    _ ≤ S * val a z.1 (t j) := mul_le_mul_of_nonneg_left (low j z mem) S0

private theorem top_weighted (inj : Function.Injective t) (nz : ∀ j, c j ≠ 0) (hα : 0 < α)
    (a : ℕ) : ∃ M, ∀ Q ∈ Phase.rows t c α (a+1) (2*a+1),
      |top t c α a Q| * (max 1 (size a Q))^α ≤ M := by
  obtain ⟨θ,θ0,low⟩ := floor inj nz hα a
  refine ⟨∑ j, |c j * t j ^ (2*a+1)| / θ^α,fun Q h => ?_⟩
  have S0 : 0 < max 1 (size a Q) := zero_lt_one.trans_le (le_max_left _ _)
  have Sα := Real.rpow_pos_of_pos S0 α
  rw [← le_div_iff₀ Sα,sum_div,top]
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun j _ => ?_)
  have Qα := Real.rpow_pos_of_pos (h.2.2.1 (t j)) α
  rw [abs_div,abs_of_pos Qα,div_div,← Real.mul_rpow θ0.le S0.le]
  exact div_le_div_of_nonneg_left (abs_nonneg _) (Real.rpow_pos_of_pos (mul_pos θ0 S0) α)
    (Real.rpow_le_rpow (mul_pos θ0 S0).le (low Q h j) hα.le)

/-- For distinct nodes, nonzero coefficients and a positive exponent the missing row is
bounded on the polynomials with the first 2a+1 rows. -/
theorem top_bounded (inj : Function.Injective t) (nz : ∀ j, c j ≠ 0) (hα : 0 < α) (a : ℕ) :
    ∃ M, ∀ Q ∈ Phase.rows t c α (a+1) (2*a+1), |top t c α a Q| ≤ M := by
  obtain ⟨M,le⟩ := top_weighted inj nz hα a
  refine ⟨M,fun Q h => le_trans ?_ (le Q h)⟩
  exact le_mul_of_one_le_right (abs_nonneg _) (Real.one_le_rpow (le_max_left _ _) hα.le)

/-- For distinct nodes, nonzero coefficients, a positive exponent and ε > 0 there is a
bound such that the missing row is at most ε in absolute value on the polynomials
with the first 2a+1 rows whose size is at least that bound. -/
theorem top_small (inj : Function.Injective t) (nz : ∀ j, c j ≠ 0) (hα : 0 < α) (a : ℕ)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ R, ∀ Q ∈ Phase.rows t c α (a+1) (2*a+1), R ≤ size a Q → |top t c α a Q| ≤ ε := by
  obtain ⟨M,le⟩ := top_weighted inj nz hα a
  have K0 : 0 < |M| + 1 := by positivity
  refine ⟨((|M| + 1) / ε) ^ α⁻¹,fun Q h large => ?_⟩
  have ratio : 0 ≤ (|M| + 1) / ε := (div_pos K0 hε).le
  have power : (|M| + 1) / ε ≤ (max 1 (size a Q))^α := by
    rw [← Real.rpow_inv_rpow ratio hα.ne']
    exact Real.rpow_le_rpow (Real.rpow_nonneg ratio _) (large.trans (le_max_right _ _)) hα.le
  have bound := (mul_le_mul_of_nonneg_left power (abs_nonneg _)).trans
    ((le Q h).trans ((le_abs_self M).trans (lt_add_one _).le))
  rw [mul_div_assoc',div_le_iff₀ hε] at bound
  exact le_of_mul_le_mul_right (by linarith) K0

/-- For distinct nodes, nonzero coefficients and a positive exponent, let polynomials
with the first 2a+1 rows converge in the coefficient chart. Then the limit has no
negative values, is positive at the nodes and has the first 2a+1 rows vanishing, and
its missing row is the limit of their missing rows. -/
theorem rows_limit (inj : Function.Injective t) (nz : ∀ j, c j ≠ 0) (hα : 0 < α)
    {p : ℕ → Fin (2*a+2) → ℝ} {q : Fin (2*a+2) → ℝ}
    (mem : ∀ k, poly a (p k) ∈ Phase.rows t c α (a+1) (2*a+1)) (tends : Tendsto p atTop (𝓝 q)) :
    (∀ y, 0 ≤ (poly a q).eval y) ∧ (∀ j, 0 < (poly a q).eval (t j)) ∧
      (∀ m < 2*a+1, ∑ j, c j * t j ^ m / ((poly a q).eval (t j))^α = 0) ∧
      Tendsto (fun k => top t c α a (poly a (p k))) atTop (𝓝 (top t c α a (poly a q))) := by
  obtain ⟨θ,θ0,low⟩ := floor inj nz hα a
  have evt (y : ℝ) :
      Tendsto (fun k => (poly a (p k)).eval y) atTop (𝓝 ((poly a q).eval y)) := by
    have cont : Continuous fun r : Fin (2*a+2) → ℝ => (poly a r).eval y := by
      simp only [poly_eval]
      fun_prop
    exact (cont.tendsto q).comp tends
  have pos (j) : 0 < (poly a q).eval (t j) :=
    θ0.trans_le (ge_of_tendsto' (evt (t j)) fun k =>
      (le_mul_of_one_le_right θ0.le (le_max_left _ _)).trans (low _ (mem k) j))
  have row (m : Fin (2*a+2)) : Tendsto (fun k => moments t c α a (p k) m) atTop
      (𝓝 (moments t c α a q m)) :=
    tendsto_pi_nhds.mp ((moments_contDiffAt (c := c) (α := α) pos).continuousAt.tendsto.comp
      tends) m
  exact ⟨fun y => ge_of_tendsto' (evt y) fun k => ((mem k).2.2.1 y).le,pos,
    fun m hm => tendsto_nhds_unique (row ⟨m,by omega⟩)
      (tendsto_const_nhds.congr fun k => ((mem k).2.2.2 m hm).symm),row ⟨2*a+1,by omega⟩⟩

end
end Max.Hypotheses.PolyMax.Projective.Moments.Level

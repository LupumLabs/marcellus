import Max.BackwardEuler.PassiveExteriorFamilyModel

/-! First arrival and the obstruction to a common invariant invisible quotient. -/

namespace Max.PassiveExteriorFamily

set_option autoImplicit false
noncomputable section

variable {n : ℕ}

/-- In one return, the source level of a coefficient can exceed its row level by at most one. -/
def level (i : Coord n) : ℕ :=
  2 * i.1.val + match i.2 with | .c => 1 | .r => 2 | _ => 0

private theorem step_vanish (δ : ℝ) (x : State n) (i : Coord n)
    (h : ∀ j, level j ≤ level i + 1 → x j = 0) : baseReturn δ x i = 0 := by
  rcases i with ⟨v, p⟩
  cases p <;> simp only [base_apply, seamIndex]
  all_goals try split
  all_goals simp (disch := simp [level] <;> omega) [child, block, h]

private theorem power_succ (δ : ℝ) (x : State n) (k : ℕ) :
    (baseReturn δ ^ (k + 1)) x = baseReturn δ ((baseReturn δ ^ k) x) := by
  rw [pow_succ']
  rfl

private theorem before_front (δ : ℝ) (v : Fin n) (k : ℕ) (i : Coord n)
    (early : level i + k < 2 * v.val + 1) :
    (baseReturn δ ^ k) (basis (v, .c)) i = 0 := by
  induction k generalizing i with
  | zero =>
    have h : i ≠ (v, .c) := by
      rintro rfl
      simp [level] at early
    simp [basis, h]
  | succ k ih =>
    rw [power_succ]
    exact step_vanish δ _ i fun j hj => ih j (by omega)

theorem right_seam (δ : ℝ) (u : Fin n) (hu : u.val + 1 < n) (x : State n) :
    baseReturn δ x (u, .r) = x (⟨u.val + 1, hu⟩, .c) / 16 := by
  simp [base_apply, seamIndex, hu, child, block]

private theorem front_value (δ : ℝ) (v : Fin n) (k : ℕ) (u : Fin n)
    (position : u.val + k = v.val) :
    (baseReturn δ ^ (2 * k)) (basis (v, .c)) (u, .c) = 1 / (256 : ℝ) ^ k := by
  induction k generalizing u with
  | zero =>
    have same : u = v := Fin.ext (by omega)
    simp [same, basis]
  | succ k ih =>
    have hu : u.val + 1 < n := by have := v.isLt; omega
    let w : Fin n := ⟨u.val + 1, hu⟩
    have hw : w.val + k = v.val := by dsimp [w]; omega
    have zero (p : Port) (hp : level (u, p) = 2 * u.val) :
        (baseReturn δ ^ (2*k+1)) (basis (v, .c)) (u, p) = 0 :=
      before_front δ v _ _ (by rw [hp]; omega)
    rw [show 2 * (k + 1) = 2*k+1+1 by omega, power_succ]
    simp only [base_apply, seamIndex, child, block]
    rw [zero .a rfl, zero .b rfl, zero .l rfl, power_succ, right_seam δ u hu, ih w hw, pow_succ]
    ring

variable [NeZero n]

/-- No earlier iterate reaches the target; the leading coefficient is strictly positive. -/
theorem first_arrival (δ : ℝ) (v : Fin n) :
    (∀ k < 2*v.val+1, target ((baseReturn δ ^ k) (basis (v, .c))) = 0) ∧
    target ((baseReturn δ ^ (2*v.val+1)) (basis (v, .c))) = 1 / (16 * (256 : ℝ) ^ v.val) := by
  constructor
  · intro k hk
    rw [target_apply, before_front δ v k (0, .a) (by simpa [level] using hk), zero_div]
  · rw [target_apply, power_succ, base_apply]
    simp only [seamIndex, child, block]
    have zero (p : Port) (hp : level ((0 : Fin n), p) = 0) :
        (baseReturn δ ^ (2*v.val)) (basis (v, .c)) (0, p) = 0 :=
      before_front δ v _ _ (by rw [hp]; omega)
    rw [zero .a rfl, zero .b rfl, front_value δ v v.val 0 (by simp)]
    ring

omit [NeZero n] in
private theorem reindex_basis (f : Coord n → Coord n) (hf : Function.Involutive f) (i : Coord n) :
    reindex f (basis i) = basis (f i) := by
  funext j
  have eq : f j = i ↔ j = f i := ⟨fun h => (hf j).symm.trans (congrArg f h),
    fun h => (congrArg f h).trans (hf i)⟩
  change (if f j = i then (1 : ℝ) else 0) = _
  simp [basis, eq]

omit [NeZero n] in
private theorem base_hidden (δ : ℝ) (v : Fin n) :
    baseReturn δ (basis (v, .d)) = hiddenReturn δ v • basis (v, .d) := by
  have hc : childMap δ (basis (v, .d)) = hiddenReturn δ v • basis (v, .d) := by
    funext ⟨u, p⟩
    cases p <;> by_cases huv : u = v <;>
      simp [childMap, child, block, basis, huv, smul_eq_mul]
  rw [baseReturn, LinearMap.comp_apply, hc, map_smul]
  exact congrArg (fun x => hiddenReturn δ v • x) (reindex_basis seamIndex seam_involution (v, .d))

/-- The physical weak axis depends on the completion despite the stable coordinate IDs. -/
def weak (σ : Gauge n) (v : Fin n) : State n := basis (gaugeIndex σ (v, .d))

theorem weak_eq_gauge (σ : Gauge n) (v : Fin n) : weak σ v = gaugeMap σ (basis (v, .d)) :=
  (reindex_basis _ (gauge_involution σ) _).symm

@[simp] theorem weak_single (v : Fin n) (hv : v ≠ 0) :
    weak (singleSwap v hv) v = basis (v, .c) := by simp [weak, gaugeIndex, singleSwap, exchange]

theorem weak_return (σ : Gauge n) (δ : ℝ) (v : Fin n) :
    returnMap σ δ (weak σ v) = hiddenReturn δ v • weak σ v := by
  simp only [weak_eq_gauge, returnMap, LinearMap.comp_apply, gauge_twice, base_hidden, map_smul]

theorem weak_defect (σ : Gauge n) (δ : ℝ) (v : Fin n) :
    defect σ δ (weak σ v) = (1 - hiddenReturn δ v) • weak σ v := by
  rw [defect, LinearMap.sub_apply, LinearMap.id_apply, weak_return, sub_smul, one_smul]

theorem weak_invisible (σ : Gauge n) (v : Fin n) : target (weak σ v) = 0 := by
  rw [weak_eq_gauge, target_apply, gauge_root]
  simp [basis]

/-- Each actual seam transfers an active input to the opposite physical port in both directions. -/
theorem seam_coupling (σ : Gauge n) (δ : ℝ) (u : Fin n) (hu : u.val + 1 < n) :
    let v : Fin n := ⟨u.val + 1, hu⟩
    returnMap σ δ (gaugeMap σ (basis (v, .c))) (u, .r) = 1 / 16 ∧
    returnMap σ δ (gaugeMap σ (basis (u, .c))) (v, .l) = 1 / 16 := by
  dsimp only
  simp only [returnMap, LinearMap.comp_apply, gauge_twice]
  constructor
  · change baseReturn δ _ (gaugeIndex σ (u, .r)) = _
    cases h : σ.swapped u <;> simp [gaugeIndex, exchange, h, right_seam δ u hu, basis]
  · let v : Fin n := ⟨u.val + 1, hu⟩
    change baseReturn δ _ (gaugeIndex σ (v, .l)) = _
    cases h : σ.swapped v <;> simp [gaugeIndex, exchange, h, base_apply, seamIndex, child, block, v, basis]

/-- Invariance in just the base completion prevents discarding the switched physical axis. -/
theorem switch_obstruction (δ : ℝ) (v : Fin n) (hv : v ≠ 0) (K : Submodule ℝ (State n))
    (invisible : K ≤ LinearMap.ker target)
    (invariant : ∀ x ∈ K, returnMap base δ x ∈ K) : weak (singleSwap v hv) v ∉ K := by
  rw [weak_single]
  intro h
  have orbit (k : ℕ) : (baseReturn δ ^ k) (basis (v, .c)) ∈ K := by
    induction k with
    | zero => simpa using h
    | succ k ih => rw [power_succ]; simpa only [return_base] using invariant _ ih
  have z := LinearMap.mem_ker.mp (invisible (orbit (2*v.val+1)))
  rw [(first_arrival δ v).2] at z
  exact (ne_of_gt (by positivity : 0 < 1 / (16 * (256 : ℝ) ^ v.val))) z

theorem no_common_invariant_quotient (δ : ℝ) (v : Fin n) (hv : v ≠ 0) :
    ¬ ∃ K : Submodule ℝ (State n), K ≤ LinearMap.ker target ∧
      (∀ σ : Gauge n, ∀ x ∈ K, returnMap σ δ x ∈ K) ∧
      (∀ σ : Gauge n, ∀ u ≠ (0 : Fin n), weak σ u ∈ K) := by
  rintro ⟨K, invisible, invariant, contains⟩
  exact switch_obstruction δ v hv K invisible (invariant base) (contains _ v hv)

private theorem gauge_single_away (v : Fin n) (hv : v ≠ 0) (x : State n) (i : Coord n)
    (away : i.1 ≠ v) : gaugeMap (singleSwap v hv) x i = x i := by
  change x (gaugeIndex (singleSwap v hv) i) = _
  simp [gaugeIndex, singleSwap, away]

/-- Every retained row, including its complete column stencil, agrees across the remote switch. -/
theorem remote_record (radius : ℕ) (δ : ℝ) (v : Fin n) (hv : v ≠ 0) (remote : radius < v.val) :
    (mask radius).comp (defect (singleSwap v hv) δ) = (mask radius).comp (defect base δ) := by
  apply LinearMap.ext
  intro x
  funext i
  simp only [LinearMap.comp_apply, mask_apply]
  split
  · rename_i hi
    obtain ⟨first, second⟩ := hi
    have away {u : Fin n} (hu : u.val ≤ radius) : u ≠ v := fun eq =>
      (not_le.mpr remote) (eq ▸ hu)
    simp only [defect, LinearMap.sub_apply, LinearMap.id_apply, Pi.sub_apply, gauge_base,
      returnMap, LinearMap.comp_apply, gauge_single_away v hv _ i (away first), base_apply]
    have same : block (gaugeMap (singleSwap v hv) x) (seamIndex i).1 = block x (seamIndex i).1 :=
      funext fun p => gauge_single_away v hv x ((seamIndex i).1, p) (away second)
    rw [same]
  · rfl

/-- Every observation radius admits a larger common layout with an indistinguishable switch. -/
theorem growing_switch (radius : ℕ) (δ : ℝ) :
    ∃ (v : Fin (radius + 3)) (hv : v ≠ 0), radius < v.val ∧
      (mask radius).comp (defect (singleSwap v hv) δ) = (mask radius).comp (defect base δ) ∧
      ∀ K : Submodule ℝ (State (radius + 3)), K ≤ LinearMap.ker target →
        (∀ x ∈ K, returnMap base δ x ∈ K) → weak (singleSwap v hv) v ∉ K := by
  let v : Fin (radius + 3) := ⟨radius + 2, by omega⟩
  have hv : v ≠ 0 := by intro h; have e := congrArg Fin.val h; simp [v] at e
  have outside : radius < v.val := by dsimp [v]; omega
  exact ⟨v, hv, outside, remote_record radius δ v hv outside, switch_obstruction δ v hv⟩

end
end Max.PassiveExteriorFamily

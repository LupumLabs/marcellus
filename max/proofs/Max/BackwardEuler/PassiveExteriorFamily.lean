import Max.BackwardEuler.PassiveExteriorFamilyDynamics
import Max.BackwardEuler.PassiveExteriorFamilyEnergy
import Mathlib.Order.Interval.Finset.Fin

/-! Exact positive least gain, singular endpoint, and the two different exterior transports. -/

namespace Max.PassiveExteriorFamily

set_option autoImplicit false
noncomputable section

variable {n : ℕ}

@[simp] theorem energy_basis (i : Coord n) : energy (basis i) = 1 := by
  simp [energy, basis, ite_pow]

theorem energy_smul {ι : Type*} [Fintype ι] (c : ℝ) (x : ι → ℝ) :
    energy (c • x) = c^2 * energy x := by
  simp [energy, Pi.smul_apply, smul_eq_mul, mul_pow, Finset.mul_sum]

@[simp] theorem length_basis (i : Coord n) : length (basis i) = 1 := by
  have h := length_sq (basis i)
  rw [energy_basis] at h
  nlinarith only [h, length_nonneg (basis i)]

open scoped Finset

/-- A proper endpoint ball loses exactly the directed port on its outgoing seam. -/
theorem proper_prefix_rows (radius : ℕ) (proper : radius + 1 < n) :
    (Finset.univ.filter (retained (n := n) radius)).card = 6*(radius + 1) - 1 := by
  let tip : Fin n := ⟨radius, by omega⟩
  let before := (Finset.Iic tip) ×ˢ (Finset.univ : Finset Port)
  have eq : Finset.univ.filter (retained radius) = before.erase (tip, .r) := by
    ext ⟨u, p⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_erase,
      before, Finset.mem_product, and_true, Finset.mem_Iic, retained]
    cases p <;> simp [seamIndex, Fin.le_def, tip, Fin.ext_iff]
    all_goals split <;> simp_all <;> omega
  have mem : (tip, Port.r) ∈ before := by simp [before]
  rw [eq, Finset.card_erase_of_mem mem, Finset.card_product, Fin.card_Iic, Finset.card_univ,
    show Fintype.card Port = 6 by decide]
  simp [tip, Nat.mul_comm]

theorem full_prefix_rows (radius : ℕ) (full : n ≤ radius + 1) :
    (Finset.univ.filter (retained (n := n) radius)).card = 6*n := by
  have eq : Finset.univ.filter (retained (n := n) radius) = Finset.univ := by
    ext i
    have h (u : Fin n) : u.val ≤ radius := by have := u.isLt; omega
    simp [retained, h]
  rw [eq, Finset.card_univ, Fintype.card_prod, Fintype.card_fin, show Fintype.card Port = 6 by decide,
    Nat.mul_comm]

variable [NeZero n]

/-- The target has induced Euclidean norm exactly one half on every physical layout. -/
theorem target_norm :
    (∀ x : State n, |target x| ≤ 1/2 * length x) ∧
    ∃ x : State n, length x = 1 ∧ target x = 1/2 := by
  constructor
  · intro x
    have h : x (0, .a)^2 ≤ energy x := Finset.single_le_sum (f := fun i => x i ^ 2)
      (fun _ _ => sq_nonneg _) (Finset.mem_univ (α := Coord n) (0, Port.a))
    rw [target_apply, abs_div]
    norm_num
    have bound := (sq_le_sq₀ (abs_nonneg (x (0, .a))) (length_nonneg x)).mp
      (by rwa [sq_abs, length_sq])
    linarith
  · exact ⟨basis (0, .a), length_basis _, by simp [basis]⟩

/-- The two retained coefficients have squared Euclidean gain two, attained on their sum. -/
theorem factor_gain :
    (∀ x : State n, (factor x)^2 ≤ 2 * energy x) ∧
    ∃ x : State n, energy x = 2 ∧ factor x = 2 := by
  let i : Coord n := (0, .a)
  let j : Coord n := (0, .b)
  have hij : i ≠ j := fun h => (by decide : Port.a ≠ Port.b) (congrArg Prod.snd h)
  constructor
  · intro x
    have le := Finset.sum_le_sum_of_subset_of_nonneg (s := {i,j}) (t := Finset.univ)
      (f := fun k => x k ^ 2) (Finset.subset_univ _) (fun k _ _ => sq_nonneg _)
    simp [hij] at le
    change (x i + x j)^2 ≤ 2 * ∑ k, x k^2
    nlinarith only [le, sq_nonneg (x i - x j)]
  · let x : State n := fun k => if k = i ∨ k = j then 1 else 0
    refine ⟨x, ?_, ?_⟩
    · have eq (k : Coord n) : x k^2 = (if k = i then 1 else 0) + (if k = j then 1 else 0) := by
        by_cases hi : k = i <;> by_cases hj : k = j <;> simp_all [x]
      simp [energy, eq, Finset.sum_add_distrib]
      norm_num
    · change x i + x j = 2
      norm_num [x]

theorem gap_energy (σ : Gauge n) (δ : ℝ) (hδ : δ ∈ Set.Icc 0 (1/8 : ℝ)) (x : State n) :
    δ^2 * energy x ≤ energy (defect σ δ x) := by
  rw [energy_split σ x, energy_split σ (defect σ δ x), mul_add, active_defect]
  apply add_le_add
  · have h := (sq_le_sq₀ hδ.1 (by norm_num : (0 : ℝ) ≤ 1/8)).mpr hδ.2
    have coeff : δ^2 ≤ 1/64 := by norm_num at h ⊢; exact h
    exact (mul_le_mul_of_nonneg_right coeff (energy_nonneg _)).trans (active_gap_energy _)
  · simp only [energy, Finset.mul_sum]
    apply Finset.sum_le_sum
    intro v _
    rw [hidden_defect, mul_pow]
    apply mul_le_mul_of_nonneg_right _ (sq_nonneg _)
    unfold hiddenReturn
    split
    · apply (sq_le_sq₀ hδ.1 (by norm_num)).mpr
      linarith [hδ.2]
    · simp

theorem gap_lower (σ : Gauge n) (δ : ℝ) (hδ : δ ∈ Set.Icc 0 (1/8 : ℝ)) (x : State n) :
    δ * length x ≤ length (defect σ δ x) := by
  apply (sq_le_sq₀ (mul_nonneg hδ.1 (length_nonneg _)) (length_nonneg _)).mp
  rw [mul_pow, length_sq, length_sq]
  exact gap_energy σ δ hδ x

theorem weak_gap_attained (σ : Gauge n) (δ : ℝ) (hδ : 0 ≤ δ) (v : Fin n) (hv : v ≠ 0) :
    length (weak σ v) = 1 ∧ length (defect σ δ (weak σ v)) = δ := by
  have nonroot : v.val ≠ 0 := fun h => hv (Fin.ext h)
  rw [weak_defect, hiddenReturn, if_neg nonroot, sub_sub_cancel]
  refine ⟨length_basis _, ?_⟩
  apply (sq_eq_sq₀ (length_nonneg _) hδ).mp
  rw [length_sq, energy_smul, weak, energy_basis, mul_one]

/-- The weak axis attains the infimum, including its zero value at actual rank loss. -/
theorem least_gain (σ : Gauge n) (δ : ℝ) (hδ : δ ∈ Set.Icc 0 (1/8 : ℝ)) (hn : 1 < n) :
    IsLeast ((fun x : State n => length (defect σ δ x)) '' {x | length x = 1}) δ := by
  let v : Fin n := ⟨1, hn⟩
  have hv : v ≠ 0 := by intro h; have := congrArg Fin.val h; simp [v] at this
  obtain ⟨unit, attains⟩ := weak_gap_attained σ δ hδ.1 v hv
  refine ⟨⟨weak σ v, unit, attains⟩, ?_⟩
  rintro _ ⟨x, hx, rfl⟩
  change length x = 1 at hx
  simpa only [hx, mul_one] using gap_lower σ δ hδ x

theorem positive_bijective (σ : Gauge n) (δ : ℝ) (hδ : δ ∈ Set.Ioc 0 (1/8 : ℝ)) :
    Function.Bijective (defect σ δ) := by
  have inj : Function.Injective (defect σ δ) := by
    apply LinearMap.ker_eq_bot.mp
    apply eq_bot_iff.mpr
    intro x hx
    have h := gap_energy σ δ ⟨hδ.1.le, hδ.2⟩ x
    rw [LinearMap.mem_ker.mp hx, energy_eq_zero.mpr rfl] at h
    have le := nonpos_of_mul_nonpos_right h (sq_pos_of_pos hδ.1)
    exact energy_eq_zero.mp (le_antisymm le (energy_nonneg _))
  exact ⟨inj, LinearMap.injective_iff_surjective.mp inj⟩

@[simp] theorem hidden_zero (σ : Gauge n) : hidden σ 0 = 0 := rfl

/-- The kernel consists exactly of the exterior weak coordinates in this completion. -/
theorem endpoint_kernel (σ : Gauge n) (x : State n) :
    defect σ 0 x = 0 ↔ active σ x = 0 ∧ hidden σ x 0 = 0 := by
  constructor
  · intro hx
    have h := congrArg (active σ) hx
    rw [active_defect, map_zero] at h
    have bound := active_gap_energy (active σ x)
    rw [h, energy_eq_zero.mpr rfl] at bound
    have root := congrArg (fun y => hidden σ y 0) hx
    rw [hidden_defect, hidden_zero] at root
    norm_num [hiddenReturn] at root
    exact ⟨energy_eq_zero.mp (le_antisymm (by linarith) (energy_nonneg _)), root⟩
  · rintro ⟨ha, hr⟩
    apply energy_eq_zero.mp
    rw [energy_split σ, active_defect, ha, map_zero, sub_zero]
    have hz : hidden σ (defect σ 0 x) = 0 := by
      funext v
      rw [hidden_defect]
      by_cases hv : v = 0
      · subst v
        simp [hr]
      · have hn : v.val ≠ 0 := fun h => hv (Fin.ext h)
        simp [hiddenReturn, hn]
    simp [hz, energy]

/-- The remaining Euclidean defect gain is at least one eighth after the actual rank loss. -/
theorem endpoint_gap_energy (σ : Gauge n) (x : State n)
    (remaining : ∀ v ≠ (0 : Fin n), hidden σ x v = 0) :
    1/64 * energy x ≤ energy (defect σ 0 x) := by
  rw [energy_split σ x, energy_split σ (defect σ 0 x), mul_add, active_defect]
  apply add_le_add (active_gap_energy _)
  simp only [energy, Finset.mul_sum]
  apply Finset.sum_le_sum
  intro v _
  rw [hidden_defect]
  by_cases hv : v = 0
  · subst v
    simp [hiddenReturn]
    nlinarith only [sq_nonneg (hidden σ x 0)]
  · rw [remaining v hv, mul_zero, zero_pow (by decide), mul_zero]

theorem endpoint_gap (σ : Gauge n) (x : State n) (remaining : ∀ v ≠ (0 : Fin n), hidden σ x v = 0) :
    1/8 * length x ≤ length (defect σ 0 x) := by
  apply (sq_le_sq₀ (mul_nonneg (by norm_num) (length_nonneg _)) (length_nonneg _)).mp
  rw [mul_pow, length_sq, length_sq, show (1/8 : ℝ)^2 = 1/64 by norm_num]
  exact endpoint_gap_energy σ x remaining

/-- The weak parameter acts only on exterior vertices. -/
theorem single_vertex_defect (σ : Gauge 1) (δ : ℝ) : defect σ δ = defect σ 0 := by
  have childFixed : childMap (n := 1) δ = childMap 0 := by
    apply LinearMap.ext
    intro x
    funext ⟨v, p⟩
    have root : v = 0 := Subsingleton.elim _ _
    subst v
    simp [childMap, hiddenReturn]
  simp only [defect, returnMap, baseReturn, childFixed]

theorem single_vertex_gap (σ : Gauge 1) (δ : ℝ) (x : State 1) :
    1/8 * length x ≤ length (defect σ δ x) := by
  rw [single_vertex_defect]
  exact endpoint_gap σ x (fun v hv => (hv (Subsingleton.elim v 0)).elim)

theorem endpoint_target_kernel (σ : Gauge n) {x : State n} (hx : defect σ 0 x = 0) :
    target x = 0 := (common_zero_tail σ 0).annihilates_kernel hx

def activeTarget : ActiveState n →ₗ[ℝ] ℝ :=
  (1 / 2 : ℝ) • LinearMap.proj (0, ActivePort.a)

theorem active_target (σ : Gauge n) : activeTarget.comp (active σ) = target := by
  apply LinearMap.ext
  intro x
  change (1/2 : ℝ) * gaugeMap σ x (0, .a) = (1/2 : ℝ) * x (0, .a)
  rw [gauge_root]

private theorem polarization {ι : Type*} [Fintype ι] (x y : ι → ℝ) :
    2 * euclidean x y = energy (x+y) - energy x - energy y := by
  change 2 * (∑ i, x i * y i) = (∑ i, (x i+y i)^2) - (∑ i, x i^2) - ∑ i, y i^2
  rw [Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun i _ => by ring

/-- The zero-filled physical inclusion is the adjoint of the completion's active projection. -/
theorem active_adjoint (σ : Gauge n) (x : State n) (z : ActiveState n) :
    euclidean (active σ x) z = euclidean x (restore σ z) := by
  have hiddenZero : hidden σ (restore σ z) = 0 := by
    change hiddenPart (gaugeMap σ (gaugeMap σ (extend z))) = 0
    rw [gauge_twice]
    rfl
  have same : hidden σ (x + restore σ z) = hidden σ x := by
    change hidden σ x + hidden σ (restore σ z) = hidden σ x
    rw [hiddenZero, add_zero]
  have total := energy_split σ (x + restore σ z)
  rw [map_add, active_restore, same] at total
  linarith only [polarization (active σ x) z, polarization x (restore σ z), total,
    restore_isometry σ z, energy_split σ x]

theorem active_coisometry (σ : Gauge n) :
    (∀ x, energy (active σ x) ≤ energy x) ∧
    ∀ z, active σ (restore σ z) = z ∧ energy (restore σ z) = energy z := by
  refine ⟨fun x => ?_, fun z => ⟨active_restore σ z, restore_isometry σ z⟩⟩
  rw [energy_split σ x]
  exact le_add_of_nonneg_right (energy_nonneg _)

theorem active_compression (σ : Gauge n) (δ : ℝ) :
    (active σ).comp ((returnMap σ δ).comp (restore σ)) = activeReturn := by
  apply LinearMap.ext
  intro z
  simp only [LinearMap.comp_apply, active_step, active_restore]

theorem transport_changes (v : Fin n) (hv : v ≠ 0) :
    weak (singleSwap v hv) v ∈ LinearMap.ker (active (singleSwap v hv)) ∧
    weak (singleSwap v hv) v ∉ LinearMap.ker (active base) := by
  constructor
  · rw [LinearMap.mem_ker, weak_eq_gauge, active, LinearMap.comp_apply, gauge_twice]
    funext ⟨u, p⟩
    cases p <;> simp [extract, ActivePort.physical, basis]
  · rw [LinearMap.mem_ker, weak_single, active, LinearMap.comp_apply, gauge_base]
    intro h
    have hc := congrFun h (v, ActivePort.c)
    simp [extract, ActivePort.physical, basis] at hc

/-- Separate scalar state and residual transports with zero reduced return give a common factor. -/
theorem rank_one_transport (σ : Gauge n) (δ : ℝ) :
    factor.comp (defect σ δ) = (LinearMap.id - (0 : ℝ →ₗ[ℝ] ℝ)).comp target ∧
    (LinearMap.id : ℝ →ₗ[ℝ] ℝ).comp (target (n := n)) = target := by
  simp [factor_defect]

theorem target_kernel_not_invariant (σ : Gauge n) (δ : ℝ) :
    ∃ x ∈ LinearMap.ker (target (n := n)), returnMap σ δ x ∉ LinearMap.ker target := by
  refine ⟨basis (0, .c), ?_, ?_⟩
  · simp [LinearMap.mem_ker, basis]
  · simp only [LinearMap.mem_ker, target_apply, returnMap, LinearMap.comp_apply, gauge_root,
      base_apply, seamIndex, child, block, basis]
    norm_num [show Port.a ≠ Port.c by decide, show Port.b ≠ Port.c by decide]

abbrev Remote (n : ℕ) [NeZero n] := {v : Fin n // v ≠ 0}

private def placeRemote : (Remote n → ℝ) →ₗ[ℝ] State n :=
  LinearMap.pi fun i =>
    if h : i.1 ≠ 0 ∧ i.2 = .d then LinearMap.proj ⟨i.1, h.1⟩ else 0

private theorem placeRemote_apply (f : Remote n → ℝ) (i : Coord n) :
    placeRemote f i = if h : i.1 ≠ 0 ∧ i.2 = .d then f ⟨i.1, h.1⟩ else 0 := by
  simp only [placeRemote, LinearMap.pi_apply]
  split <;> rfl

def insertRemote (σ : Gauge n) : (Remote n → ℝ) →ₗ[ℝ] State n :=
  (gaugeMap σ).comp placeRemote

def readRemote (σ : Gauge n) : State n →ₗ[ℝ] (Remote n → ℝ) :=
  LinearMap.pi fun u => LinearMap.proj (gaugeIndex σ (u.val, .d))

theorem read_insert (σ : Gauge n) (f : Remote n → ℝ) : readRemote σ (insertRemote σ f) = f := by
  funext u
  change gaugeMap σ (gaugeMap σ (placeRemote f)) (u.val, .d) = _
  rw [gauge_twice, placeRemote_apply]
  simp [u.property]

private theorem physical_active_ne_hidden (p : ActivePort) : p.physical ≠ .d := by
  cases p <;> decide

theorem endpoint_kernel_range (σ : Gauge n) :
    LinearMap.ker (defect σ 0) = LinearMap.range (insertRemote σ) := by
  ext x
  constructor
  · intro hx
    obtain ⟨ha, hr⟩ := (endpoint_kernel σ x).mp hx
    refine ⟨readRemote σ x, ?_⟩
    suffices h : placeRemote (readRemote σ x) = gaugeMap σ x from
      (congrArg (gaugeMap σ) h).trans (gauge_twice σ x)
    have atActive (u : Fin n) (p : ActivePort) :
        placeRemote (readRemote σ x) (u, p.physical) = gaugeMap σ x (u, p.physical) := by
      rw [placeRemote_apply]
      simp only [physical_active_ne_hidden, and_false, ↓reduceDIte]
      exact (congrFun ha (u, p)).symm
    funext ⟨u, p⟩
    cases p with
    | a => exact atActive u .a
    | b => exact atActive u .b
    | c => exact atActive u .c
    | l => exact atActive u .l
    | r => exact atActive u .r
    | d =>
      rw [placeRemote_apply]
      by_cases hu : u = 0
      · subst u
        simpa [hidden, hiddenPart] using hr.symm
      · simp [hu, readRemote, gaugeMap, reindex]
  · rintro ⟨f, rfl⟩
    apply (endpoint_kernel σ _).mpr
    constructor
    · simp only [active, insertRemote, LinearMap.comp_apply, gauge_twice]
      funext ⟨u, p⟩
      change placeRemote f (u, p.physical) = 0
      simp [placeRemote_apply, physical_active_ne_hidden]
    · change gaugeMap σ (gaugeMap σ (placeRemote f)) (0, .d) = 0
      rw [gauge_twice, placeRemote_apply]
      simp

private theorem insert_single (σ : Gauge n) (j : Remote n) :
    insertRemote σ (Pi.single j 1) = weak σ j.val := by
  rw [weak_eq_gauge, insertRemote, LinearMap.comp_apply]
  apply congrArg (gaugeMap σ)
  funext ⟨v, p⟩
  rw [placeRemote_apply]
  by_cases h : v ≠ 0 ∧ p = .d
  · obtain ⟨hv, rfl⟩ := h
    by_cases hj : v = j.val
    · subst v
      simp [j.property, basis]
    · have nj : (⟨v, hv⟩ : Remote n) ≠ j := fun e => hj (congrArg Subtype.val e)
      simp [hv, hj, nj, basis]
  · have z : (v, p) ≠ (j.val, .d) := by
      rintro e
      have hv : v = j.val := congrArg Prod.fst e
      exact h ⟨fun zero => j.property (hv.symm.trans zero), congrArg Prod.snd e⟩
    simp [h, basis, z]

/-- In physical coordinates the singular subspace is the span of all switched exterior weak axes. -/
theorem endpoint_kernel_span (σ : Gauge n) :
    LinearMap.ker (defect σ 0) = Submodule.span ℝ (Set.range fun u : Remote n => weak σ u.val) := by
  rw [endpoint_kernel_range]
  apply le_antisymm
  · rintro x ⟨f, rfl⟩
    have expand : f = ∑ u : Remote n, f u • Pi.single u (1 : ℝ) := by
      funext j
      simp [Finset.sum_apply, Pi.smul_apply, Pi.single_apply, smul_eq_mul, mul_ite]
    rw [expand, map_sum]
    apply Submodule.sum_mem
    intro u _
    rw [map_smul, insert_single]
    exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨u, rfl⟩)
  · apply Submodule.span_le.mpr
    rintro _ ⟨u, rfl⟩
    exact ⟨Pi.single u 1, insert_single σ u⟩

theorem endpoint_dimensions (σ : Gauge n) :
    Module.finrank ℝ (LinearMap.ker (defect σ 0)) = n - 1 ∧
    Module.finrank ℝ (LinearMap.range (defect σ 0)) = 5*n + 1 := by
  have inj : Function.Injective (insertRemote σ) := fun f g h =>
    (read_insert σ f).symm.trans ((congrArg (readRemote σ) h).trans (read_insert σ g))
  have dim : Module.finrank ℝ (LinearMap.ker (defect σ 0)) = n - 1 := by
    rw [endpoint_kernel_range, LinearMap.finrank_range_of_inj inj, Module.finrank_pi]
    simp [Remote, Fintype.card_subtype_compl]
  have rank := (defect σ 0).finrank_range_add_finrank_ker
  rw [dim, Module.finrank_pi, Fintype.card_prod, Fintype.card_fin,
    show Fintype.card Port = 6 by decide] at rank
  have hn := NeZero.pos n
  omega

/-- Compatibility at rank loss is exactly one original weak-coordinate zero test per exterior vertex. -/
theorem endpoint_compatible_iff (σ : Gauge n) (b : State n) :
    b ∈ LinearMap.range (defect σ 0) ↔ ∀ v ≠ (0 : Fin n), hidden σ b v = 0 := by
  have sub : LinearMap.range (defect σ 0) ≤ LinearMap.ker (readRemote σ) := by
    rintro _ ⟨x, rfl⟩
    apply LinearMap.mem_ker.mpr
    funext u
    change hidden σ (defect σ 0 x) u.val = 0
    have hn : u.val.val ≠ 0 := fun h => u.property (Fin.ext h)
    simp [hidden_defect, hiddenReturn, hn]
  have onto : Function.Surjective (readRemote σ) := fun f => ⟨insertRemote σ f, read_insert σ f⟩
  have rank := (readRemote σ).finrank_range_add_finrank_ker
  rw [LinearMap.range_eq_top.mpr onto, finrank_top, Module.finrank_pi, Module.finrank_pi,
    Fintype.card_prod, Fintype.card_fin, show Fintype.card Port = 6 by decide] at rank
  simp [Remote, Fintype.card_subtype_compl] at rank
  have eq : LinearMap.range (defect σ 0) = LinearMap.ker (readRemote σ) := by
    apply Submodule.eq_of_le_of_finrank_eq sub
    rw [(endpoint_dimensions σ).2]
    have hn := NeZero.pos n
    omega
  rw [eq, LinearMap.mem_ker]
  exact ⟨fun h v hv => congrFun h ⟨v, hv⟩, fun h => funext fun u => h u.val u.property⟩

theorem euclidean_weak (σ : Gauge n) (x : State n) (v : Fin n) :
    euclidean x (weak σ v) = hidden σ x v := by
  change ∑ j, x j * (if j = gaugeIndex σ (v, .d) then 1 else 0) = x (gaugeIndex σ (v, .d))
  simp [mul_ite]

theorem orthogonal_endpoint_iff (σ : Gauge n) (x : State n) :
    (∀ y ∈ LinearMap.ker (defect σ 0), euclidean x y = 0) ↔
    ∀ v ≠ (0 : Fin n), hidden σ x v = 0 := by
  constructor
  · intro h v hv
    rw [← euclidean_weak]
    apply h
    rw [endpoint_kernel_span]
    exact Submodule.subset_span ⟨⟨v, hv⟩, rfl⟩
  · intro h
    change LinearMap.ker (defect σ 0) ≤ LinearMap.ker (euclidean x)
    rw [endpoint_kernel_span]
    apply Submodule.span_le.mpr
    rintro _ ⟨u, rfl⟩
    exact (euclidean_weak σ x u.val).trans (h u.val u.property)

theorem endpoint_positive_gap (σ : Gauge n) (x : State n)
    (orthogonal : ∀ y ∈ LinearMap.ker (defect σ 0), euclidean x y = 0) :
    1/8 * length x ≤ length (defect σ 0 x) :=
  endpoint_gap σ x ((orthogonal_endpoint_iff σ x).mp orthogonal)

end
end Max.PassiveExteriorFamily

/-- info: 'Max.PassiveExteriorFamily.common_zero_tail' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.PassiveExteriorFamily.common_zero_tail

/-- info: 'Max.PassiveExteriorFamily.joint_passive' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.PassiveExteriorFamily.joint_passive

/-- info: 'Max.PassiveExteriorFamily.least_gain' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.PassiveExteriorFamily.least_gain

/-- info: 'Max.PassiveExteriorFamily.endpoint_dimensions' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.PassiveExteriorFamily.endpoint_dimensions

/-- info: 'Max.PassiveExteriorFamily.endpoint_positive_gap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.PassiveExteriorFamily.endpoint_positive_gap

/-- info: 'Max.PassiveExteriorFamily.growing_switch' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.PassiveExteriorFamily.growing_switch

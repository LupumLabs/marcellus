import Max.Whitney.PositiveExteriorPathPassive
import Max.BackwardEuler.PassiveExteriorFamilyEnergy

/-! Exact full-defect gain, physical endpoint kernels, and the effect of a remote switch. -/

namespace Max.PositiveExteriorPath

open PassiveExteriorFamily (energy euclidean euclidean_metric energy_eq_zero length length_sq length_nonneg)

set_option autoImplicit false
noncomputable section

variable {n : ℕ} [NeZero n]

private theorem length_le_mul {ι κ : Type*} [Fintype ι] [Fintype κ] {x : ι → ℝ} {y : κ → ℝ} {c : ℝ}
    (hc : 0 ≤ c) (h : energy x ≤ c ^ 2 * energy y) : length x ≤ c * length y := by
  apply (sq_le_sq₀ (length_nonneg _) (mul_nonneg hc (length_nonneg _))).mp
  simpa only [mul_pow, length_sq] using h

private theorem length_sub_bound {ι : Type*} [Fintype ι] (x y : ι → ℝ) :
    length x - length y ≤ length (x - y) :=
  norm_sub_norm_le (WithLp.toLp 2 x : EuclideanSpace ℝ ι) (WithLp.toLp 2 y)

private theorem length_eq_zero {ι : Type*} [Fintype ι] {x : ι → ℝ} : length x = 0 ↔ x = 0 := by
  constructor
  · intro h
    apply energy_eq_zero.mp
    rw [← length_sq, h, zero_pow (by decide : 2 ≠ 0)]
  · rintro rfl
    simp [length]

/-- The sparse active selector reads one original coordinate at each vertex. -/
def activeCoordinates (F : Path n) : State n →ₗ[ℝ] (Fin n → ℝ) :=
  LinearMap.pi fun j => LinearMap.proj (j, port F j .a)

theorem active_target (F : Path n) (x : State n) : target x = activeCoordinates F x 0 / 2 := by
  change target x = x (0, port F 0 .a) / 2
  rw [port_root, target_apply]

/-- The target-visible part of the return is a signed left shift with zero terminal row. -/
def activeReturn (F : Path n) : (Fin n → ℝ) →ₗ[ℝ] (Fin n → ℝ) :=
  LinearMap.pi fun j => if hj : j.val + 1 < n then coeff F j.val • LinearMap.proj ⟨j.val + 1, hj⟩ else 0

theorem selected_return (F : Path n) (x : State n) :
    activeCoordinates F (returned F x) = activeReturn F (activeCoordinates F x) := by
  funext j
  change returned F x (j, port F j .a) = _
  rw [returned_active]
  by_cases h : j.val + 1 < n
  · simp [activeReturn, activeCoordinates, read, reader, h, smul_eq_mul]
  · simp [activeReturn, read, reader, h]

theorem active_transport (F : Path n) (x : State n) :
    activeCoordinates F (defect F x) = activeCoordinates F x - activeReturn F (activeCoordinates F x) := by
  rw [← feedback_defect_eq, PassiveFeedback.feedbackDefect_apply, scattering_apply]
  change activeCoordinates F (x - returned F x) = _
  rw [map_sub, selected_return]

theorem active_coordinates_bound (F : Path n) (x : State n) :
    length (activeCoordinates F x) ≤ length x := by
  have h : energy (activeCoordinates F x) ≤ (1 : ℝ)^2 * energy x := by
    rw [one_pow, one_mul, energy_blocks F x, energy]
    apply Finset.sum_le_sum
    intro j _
    change x (j, port F j .a)^2 ≤ _
    exact le_add_of_nonneg_right (sq_nonneg _) |>.trans (le_add_of_nonneg_right (sq_nonneg _))
  simpa using length_le_mul zero_le_one h

private theorem selected_activeOnly (F : Path n) (z : Fin n → ℝ) :
    activeCoordinates F (activeOnly F z) = z := by
  funext j
  change activeOnly F z (j, port F j .a) = z j
  simp

/-- Each active input has one image of the registered magnitude, with the root column zero. -/
theorem active_return_energy (F : Path n) (z : Fin n → ℝ) :
    energy (activeReturn F z) = ∑ j, (incomingAttenuation F j * z j)^2 := by
  have h : returned F (activeOnly F z) = activeOnly F (activeReturn F z) := by
    apply state_ext F
    intro j p
    cases p with
    | a =>
      have he := congrFun (selected_return F (activeOnly F z)) j
      rw [selected_activeOnly] at he
      simp only [activeOnly_apply]
      exact he
    | b => rw [returned_dummy]; simp [activeOnly]
    | c => rw [returned_weak]; simp
  calc
    energy (activeReturn F z) = energy (returned F (activeOnly F z)) := by
      rw [h, energy_activeOnly]
      rfl
    _ = _ := by
      change energy (seam F (childInterior F (activeOnly F z))) = _
      rw [seam_isometry, energy_blocks F]
      apply Finset.sum_congr rfl
      intro j _
      rw [child_interior_active, child_interior_dummy, child_interior_weak]
      simp

theorem active_energy_contraction (F : Path n) (z : Fin n → ℝ) :
    energy (activeReturn F z) ≤ (1 / 2 : ℝ)^2 * energy z := by
  rw [active_return_energy, energy, Finset.mul_sum]
  apply Finset.sum_le_sum
  intro j _
  rw [mul_pow]
  have h := incoming_attenuation_range F j
  exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ h.1 h.2 2) (sq_nonneg _)

theorem active_contraction (F : Path n) (z : Fin n → ℝ) :
    length (activeReturn F z) ≤ (1 / 2 : ℝ) * length z :=
  length_le_mul (by norm_num) (active_energy_contraction F z)

/-- The one-step loss in the active space is diagonal in the physical active columns. -/
theorem active_loss (F : Path n) (z : Fin n → ℝ) :
    energy z - energy (activeReturn F z) = ∑ j, (1 - (incomingAttenuation F j)^2) * (z j)^2 := by
  rw [active_return_energy, energy, ← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro j _
  ring

theorem active_loss_lower (F : Path n) (z : Fin n → ℝ) :
    (3 / 4 : ℝ) * energy z ≤ energy z - energy (activeReturn F z) := by
  linarith only [active_energy_contraction F z]

theorem active_gap (F : Path n) (z : Fin n → ℝ) :
    (1 / 2 : ℝ) * length z ≤ length (z - activeReturn F z) := by
  have h := length_sub_bound z (activeReturn F z)
  linarith only [h, active_contraction F z]

private theorem returned_energy_bound (F : Path n) {δ : ℝ} (hδ : δ ≤ 1 / 2)
    (hweak : ∀ j, δ ≤ F.weak j) (x : State n) :
    energy (returned F x) ≤ (1 - δ)^2 * energy x := by
  change energy (seam F (childInterior F x)) ≤ _
  rw [seam_isometry, energy_blocks F (childInterior F x), energy_blocks F x, Finset.mul_sum]
  apply Finset.sum_le_sum
  intro j _
  rw [child_interior_active, child_interior_dummy, child_interior_weak]
  have hq := incoming_attenuation_range F j
  have hq' : incomingAttenuation F j ≤ 1 - δ := by linarith only [hq.2, hδ]
  have hs : 0 ≤ 1 - F.weak j := sub_nonneg.mpr (F.weak_le_one j)
  have hs' : 1 - F.weak j ≤ 1 - δ := sub_le_sub_left (hweak j) 1
  simp only [zero_pow (by decide : 2 ≠ 0), zero_add, mul_pow, mul_add]
  exact add_le_add
    ((mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hq.1 hq' 2) (sq_nonneg _)).trans
      (le_add_of_nonneg_right (mul_nonneg (sq_nonneg _) (sq_nonneg _))))
    (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hs hs' 2) (sq_nonneg _))

/-- The lower gain is measured on the complete original defect in its Euclidean metric. -/
theorem gap_lower (F : Path n) {δ : ℝ} (hδ : δ ≤ 1 / 2) (hweak : ∀ j, δ ≤ F.weak j)
    (x : State n) : δ * length x ≤ length (defect F x) := by
  have h := length_sub_bound x (returned F x)
  have hr := length_le_mul (by linarith only [hδ] : 0 ≤ 1 - δ) (returned_energy_bound F hδ hweak x)
  rw [← feedback_defect_eq, PassiveFeedback.feedbackDefect_apply, scattering_apply]
  change δ * length x ≤ length (x - returned F x)
  linarith only [h, hr]

/-- Unit state at one original physical coordinate. -/
def portAxis (F : Path n) (j : Fin n) (p : Port) : State n := Pi.single (j, port F j p) 1

@[simp] theorem port_axis_apply (F : Path n) (v j : Fin n) (p q : Port) :
    portAxis F v p (j, port F j q) = if j = v ∧ q = p then 1 else 0 := by
  by_cases h : j = v
  · subst j
    have hport : port F v q = port F v p ↔ q = p :=
      ⟨fun hp => by simpa only [port_involutive] using congrArg (port F v) hp, congrArg _⟩
    simp [portAxis, Pi.single_apply, hport]
  · simp [portAxis, h]

theorem port_axis_length (F : Path n) (j : Fin n) (p : Port) : length (portAxis F j p) = 1 := by
  apply (sq_eq_sq₀ (length_nonneg _) (by norm_num : (0 : ℝ) ≤ 1)).mp
  rw [length_sq]
  unfold energy portAxis
  rw [Finset.sum_eq_single (j, port F j p)]
  · simp
  · intro i _ hi
    simp [hi]
  · simp

private theorem read_port_axis (F : Path n) (v : Fin n) (k : ℕ) (p q : Port) :
    read F (portAxis F v p) k q = if k = v.val ∧ q = p then 1 else 0 := by
  by_cases h : k < n
  · have eq : (⟨k, h⟩ : Fin n) = v ↔ k = v.val := Fin.ext_iff
    rw [show k = (⟨k, h⟩ : Fin n).val from rfl, read_fin, port_axis_apply]
    simp only [eq]
  · rw [read_of_ge F _ (Nat.le_of_not_gt h)]
    have hv : k ≠ v.val := by intro e; exact h (e ▸ v.isLt)
    simp [hv]

theorem weak_axis_defect (F : Path n) (v : Fin n) :
    defect F (portAxis F v .c) = F.weak v • portAxis F v .c := by
  apply state_ext F
  intro j p
  change defect F (portAxis F v .c) (j, port F j p) = F.weak v * portAxis F v .c (j, port F j p)
  cases p with
  | a => rw [defect_active, read_port_axis]; simp
  | b => rw [port_b, defect_dummy, ← port_b F j]; simp only [port_axis_apply]; simp
  | c => rw [defect_weak, port_axis_apply]; by_cases h : j = v <;> simp [h]

private theorem length_smul {ι : Type*} [Fintype ι] (a : ℝ) (x : ι → ℝ) :
    length (a • x) = |a| * length x := by
  change ‖a • (WithLp.toLp 2 x : EuclideanSpace ℝ ι)‖ = _
  rw [norm_smul, Real.norm_eq_abs]
  rfl

/-- Weak losses are fixed at one including the halo vertex, then all equal `δ`. -/
def closingPath (F : Path n) (h : ℕ) (δ : ℝ) (hδ : δ ∈ Set.Icc 0 (1 / 2 : ℝ)) : Path n :=
  { F with
    weak := fun j => if j.val ≤ h then 1 else δ
    weak_nonneg := fun j => by
      split
      · norm_num
      · exact hδ.1
    weak_le_one := fun j => by
      split
      · rfl
      · linarith only [hδ.2]
    root_weak := by simp }

theorem closing_weak (F : Path n) (h : ℕ) (δ : ℝ) (hδ : δ ∈ Set.Icc 0 (1 / 2 : ℝ)) (j : Fin n) :
    (closingPath F h δ hδ).weak j = if j.val ≤ h then 1 else δ := rfl

/-- The complete defect has least gain `δ`, attained by the first remote weak axis. -/
theorem closing_gap (F : Path n) (h : ℕ) (δ : ℝ) (hδ : δ ∈ Set.Icc 0 (1 / 2 : ℝ)) (hn : h + 2 ≤ n) :
    let G := closingPath F h δ hδ
    (∀ x, δ * length x ≤ length (defect G x)) ∧ ∃ x, length x = 1 ∧ length (defect G x) = δ := by
  let G := closingPath F h δ hδ
  constructor
  · apply gap_lower G hδ.2
    intro j
    rw [closing_weak]
    split
    · linarith only [hδ.2]
    · rfl
  · let j : Fin n := ⟨h + 1, by omega⟩
    have hw : G.weak j = δ := if_neg (by dsimp [j]; omega)
    refine ⟨portAxis G j .c, port_axis_length G j .c, ?_⟩
    rw [weak_axis_defect, hw, length_smul, port_axis_length, abs_of_nonneg hδ.1, mul_one]

/-- The exact kernel is supported on the original weak axes with zero loss. -/
theorem ker_defect_iff (F : Path n) (x : State n) :
    x ∈ LinearMap.ker (defect F) ↔ ∀ j, x (j, port F j .a) = 0 ∧ x (j, .b) = 0 ∧
      (F.weak j ≠ 0 → x (j, port F j .c) = 0) := by
  rw [LinearMap.mem_ker]
  constructor
  · intro hx j
    have h := active_gap F (activeCoordinates F x)
    rw [← active_transport, hx, map_zero] at h
    have hz : length (0 : Fin n → ℝ) = 0 := length_eq_zero.mpr rfl
    have ha : activeCoordinates F x = 0 := by
      apply length_eq_zero.mp
      linarith only [h, hz, length_nonneg (activeCoordinates F x)]
    have hb := congrFun hx (j, Port.b)
    have hw := congrFun hx (j, port F j .c)
    rw [defect_dummy] at hb
    rw [defect_weak] at hw
    exact ⟨congrFun ha j, hb, fun hne => (mul_eq_zero.mp hw).resolve_left hne⟩
  · intro hx
    apply state_ext F
    intro j p
    cases p with
    | a =>
      have hz : read F x (j.val + 1) .a = 0 := by
        by_cases h : j.val + 1 < n
        · rw [show j.val + 1 = (⟨j.val + 1, h⟩ : Fin n).val from rfl, read_fin]
          exact (hx _).1
        · exact read_of_ge F x (Nat.le_of_not_gt h) .a
      rw [defect_active, (hx j).1, hz, mul_zero, sub_zero]
      rfl
    | b => rw [port_b, defect_dummy]; exact (hx j).2.1
    | c =>
      rw [defect_weak]
      by_cases h : F.weak j = 0
      · rw [h, zero_mul]; rfl
      · rw [(hx j).2.2 h, mul_zero]; rfl

theorem closing_kernel (F : Path n) (h : ℕ) (x : State n) :
    let G := closingPath F h 0 (by norm_num)
    x ∈ LinearMap.ker (defect G) ↔ ∀ j, x (j, port G j .a) = 0 ∧ x (j, .b) = 0 ∧
      (j.val ≤ h → x (j, port G j .c) = 0) := by
  dsimp only
  rw [ker_defect_iff]
  simp [closing_weak]

private def remoteWeakEmbedding (F : Path n) (h : ℕ) :
    ({j : Fin n // h < j.val} → ℝ) →ₗ[ℝ] State n :=
  LinearMap.pi fun i =>
    if hi : h < i.1.val ∧ port F i.1 i.2 = .c then LinearMap.proj ⟨i.1, hi.1⟩ else 0

private theorem remote_embed_apply (F : Path n) (h : ℕ) (f : {j : Fin n // h < j.val} → ℝ)
    (j : Fin n) (p : Port) : remoteWeakEmbedding F h f (j, port F j p) =
      if hj : h < j.val ∧ p = .c then f ⟨j, hj.1⟩ else 0 := by
  simp only [remoteWeakEmbedding, LinearMap.pi_apply, port_involutive]
  split <;> rfl

private theorem remote_embed_injective (F : Path n) (h : ℕ) :
    Function.Injective (remoteWeakEmbedding F h) := by
  intro f g he
  funext j
  have eq := congrFun he (j.val, port F j.val .c)
  rw [remote_embed_apply, remote_embed_apply] at eq
  simpa [j.property] using eq

private theorem closing_kernel_range (F : Path n) (h : ℕ) :
    let G := closingPath F h 0 (by norm_num)
    LinearMap.ker (defect G) = LinearMap.range (remoteWeakEmbedding G h) := by
  let G := closingPath F h 0 (by norm_num)
  ext x
  constructor
  · intro hx
    let f (j : {j : Fin n // h < j.val}) := x (j.val, port G j.val .c)
    refine ⟨f, state_ext G fun j p => ?_⟩
    have hk := (closing_kernel F h x).mp hx j
    rw [remote_embed_apply]
    cases p with
    | a =>
      have ha : x (j, port G j .a) = 0 := hk.1
      simp [ha]
    | b => simp [hk.2.1]
    | c =>
      by_cases hj : h < j.val
      · simp [f, hj]
      · have hc : x (j, port G j .c) = 0 := hk.2.2 (le_of_not_gt hj)
        simp [hj, hc]
  · rintro ⟨f, rfl⟩
    apply (closing_kernel F h _).mpr
    intro j
    refine ⟨?_, ?_, ?_⟩
    · rw [remote_embed_apply]; simp
    · rw [← port_b G j, remote_embed_apply]; simp
    · intro hj
      rw [remote_embed_apply]; simp [not_lt.mpr hj]

/-- The singular endpoint loses exactly one dimension per weak axis beyond the halo. -/
theorem closing_endpoint_dimensions (F : Path n) (h : ℕ) (hn : h + 1 ≤ n) :
    let G := closingPath F h 0 (by norm_num)
    Module.finrank ℝ (LinearMap.ker (defect G)) = n - (h + 1) ∧
      Module.finrank ℝ (LinearMap.range (defect G)) = 2 * n + (h + 1) := by
  let G := closingPath F h 0 (by norm_num)
  have c : Fintype.card {j : Fin n // h < j.val} = n - (h + 1) := by
    have complement : (fun j : Fin n => h < j.val) = (fun j => ¬ j.val < h + 1) :=
      funext fun _ => propext (by omega)
    simp only [Fintype.card_subtype, complement]
    have eq := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (Fin n)))
      (p := fun j => j.val < h + 1)
    simp only [Fin.card_filter_val_lt, Finset.card_univ, Fintype.card_fin, min_eq_right hn] at eq
    omega
  have k : Module.finrank ℝ (LinearMap.ker (defect G)) = n - (h + 1) := by
    rw [closing_kernel_range, LinearMap.finrank_range_of_inj (remote_embed_injective G h),
      Module.finrank_fintype_fun_eq_card, c]
  have rn := (defect G).finrank_range_add_finrank_ker
  rw [k, Module.finrank_fintype_fun_eq_card, Fintype.card_prod, Fintype.card_fin,
    show Fintype.card Port = 3 by decide] at rn
  refine ⟨k, ?_⟩
  change Module.finrank ℝ (LinearMap.range (defect G)) = 2 * n + (h + 1)
  omega

theorem closing_positive_full_rank (F : Path n) (h : ℕ) (δ : ℝ) (hδ : δ ∈ Set.Icc 0 (1 / 2 : ℝ))
    (hpos : 0 < δ) (hn : h + 2 ≤ n) :
    Module.finrank ℝ (LinearMap.range (defect (closingPath F h δ hδ))) = 3 * n := by
  let G := closingPath F h δ hδ
  have inj : Function.Injective (defect G) := LinearMap.ker_eq_bot.mp (by
    rw [Submodule.eq_bot_iff]
    intro x hx
    have hl := (closing_gap F h δ hδ hn).1 x
    rw [LinearMap.mem_ker.mp hx, show length (0 : State n) = 0 from length_eq_zero.mpr rfl] at hl
    apply length_eq_zero.mp
    by_contra hx'
    exact (not_lt_of_ge hl) (mul_pos hpos (lt_of_le_of_ne (length_nonneg x) (Ne.symm hx'))))
  rw [LinearMap.finrank_range_of_inj inj, Module.finrank_fintype_fun_eq_card,
    Fintype.card_prod, Fintype.card_fin, show Fintype.card Port = 3 by decide, mul_comm]

theorem target_kills_kernel (F : Path n) : LinearMap.ker (defect F) ≤ LinearMap.ker (target (n := n)) := by
  intro x hx
  have h := ((ker_defect_iff F x).mp hx 0).1
  rw [port_root] at h
  rw [LinearMap.mem_ker, target_apply, h, zero_div]

private theorem euclidean_axis (F : Path n) (j : Fin n) (p : Port) (x : State n) :
    euclidean (portAxis F j p) x = x (j, port F j p) := by
  change (∑ i, portAxis F j p i * x i) = _
  rw [Finset.sum_eq_single (j, port F j p)]
  · simp [portAxis]
  · intro i _ hi
    simp [portAxis, hi]
  · simp

/-- A load is compatible exactly when it vanishes on every original zero-loss weak row. -/
theorem compatible_load_iff (F : Path n) (b : State n) :
    b ∈ LinearMap.range (defect F) ↔ ∀ j, F.weak j = 0 → b (j, port F j .c) = 0 := by
  have hr := PassiveFeedback.range_feedbackDefect euclidean_metric euclidean_metric
    (scattering_passive F) (seam_preserves F)
  rw [feedback_defect_eq] at hr
  rw [hr]
  change (∀ x ∈ LinearMap.ker (defect F), euclidean x b = 0) ↔ _
  constructor
  · intro h j hj
    have ha : portAxis F j .c ∈ LinearMap.ker (defect F) := by
      rw [LinearMap.mem_ker, weak_axis_defect, hj, zero_smul]
    simpa only [euclidean_axis] using h _ ha
  · intro h x hx
    change (∑ i, x i * b i) = 0
    apply Finset.sum_eq_zero
    rintro ⟨j, p⟩ _
    have hz := (ker_defect_iff F x).mp hx j
    have hp := port_involutive F j p
    cases e : port F j p with
    | a => rw [e] at hp; rw [← hp, hz.1, zero_mul]
    | b => rw [e, port_b] at hp; rw [← hp, hz.2.1, zero_mul]
    | c =>
      rw [e] at hp
      rw [← hp]
      by_cases hj : F.weak j = 0
      · rw [h j hj, mul_zero]
      · rw [hz.2.2 hj, zero_mul]

theorem closing_compatible_load (F : Path n) (h : ℕ) (b : State n) :
    let G := closingPath F h 0 (by norm_num)
    b ∈ LinearMap.range (defect G) ↔ ∀ j, h < j.val → b (j, port G j .c) = 0 := by
  dsimp only
  rw [compatible_load_iff]
  simp [closing_weak]

private theorem read_returned_active (F : Path n) (x : State n) (j : ℕ) :
    read F (returned F x) j .a = coeff F j * read F x (j + 1) .a := by
  by_cases hj : j < n
  · rw [show j = (⟨j, hj⟩ : Fin n).val from rfl, read_fin, returned_active]
  · simp [read_of_ge F _ (Nat.le_of_not_gt hj), read_of_ge F x (j := j + 1) (by omega)]

theorem target_iterate (F : Path n) (x : State n) (k : ℕ) :
    target ((returned F ^ k) x) = alpha F k * read F x k .a / 2 := by
  induction k generalizing x with
  | zero => simp [target_read F]
  | succ k ih =>
    rw [pow_succ]
    change target ((returned F ^ k) (returned F x)) = _
    rw [ih, read_returned_active, alpha_succ]
    ring

/-- The active physical impulse first reaches the target after exactly its distance to the root. -/
theorem active_first_arrival (F : Path n) (j : Fin n) :
    (∀ k < j.val, target ((returned F ^ k) (portAxis F j .a)) = 0) ∧
      target ((returned F ^ j.val) (portAxis F j .a)) = alpha F j.val / 2 := by
  constructor
  · intro k hk
    rw [target_iterate, read_port_axis]
    simp [ne_of_lt hk]
  · rw [target_iterate, read_port_axis]
    simp

/-- Flip exactly one nonroot physical a/c assignment while retaining the same edge and weak data. -/
def switchAt (F : Path n) (j : Fin n) (hj : j ≠ 0) : Path n :=
  { F with
    swapped := fun i => if i = j then !F.swapped i else F.swapped i
    root_swap := by simp [Ne.symm hj, F.root_swap] }

theorem switch_at_bit (F : Path n) (j : Fin n) (hj : j ≠ 0) :
    (switchAt F j hj).swapped j ≠ F.swapped j := by
  cases h : F.swapped j <;> simp [switchAt, h]

theorem switch_away_bit (F : Path n) (j i : Fin n) (hj : j ≠ 0) (hi : i ≠ j) :
    (switchAt F j hj).swapped i = F.swapped i := by simp [switchAt, hi]

theorem weak_axis_becomes_active (F G : Path n) (j : Fin n) (hs : F.swapped j ≠ G.swapped j) :
    portAxis F j .c = portAxis G j .a := by
  cases hf : F.swapped j <;> cases hg : G.swapped j <;> simp_all [portAxis, port, exchange]

theorem physical_kernel_changes (F G : Path n) (j : Fin n) (hw : F.weak j = 0)
    (hs : F.swapped j ≠ G.swapped j) : LinearMap.ker (defect F) ≠ LinearMap.ker (defect G) := by
  intro hk
  have h : portAxis F j .c ∈ LinearMap.ker (defect F) := by
    rw [LinearMap.mem_ker, weak_axis_defect, hw, zero_smul]
  rw [hk, weak_axis_becomes_active F G j hs] at h
  have hz := ((ker_defect_iff G _).mp h j).1
  simp at hz

/-- Invariance under the switched return forces a formerly weak axis to become target-visible. -/
theorem no_common_invisible_kernel (F G : Path n) (j : Fin n) (hw : F.weak j = 0)
    (hs : F.swapped j ≠ G.swapped j) :
    ¬ ∃ K : Submodule ℝ (State n), LinearMap.ker (defect F) ≤ K ∧ K ≤ LinearMap.ker target ∧
      ∀ x ∈ K, returned G x ∈ K := by
  rintro ⟨K, contains, invisible, invariant⟩
  have h : portAxis F j .c ∈ LinearMap.ker (defect F) := by
    rw [LinearMap.mem_ker, weak_axis_defect, hw, zero_smul]
  have ha := contains h
  rw [weak_axis_becomes_active F G j hs] at ha
  have orbit (k : ℕ) : (returned G ^ k) (portAxis G j .a) ∈ K := by
    induction k with
    | zero => simpa using ha
    | succ k ih =>
      rw [pow_succ']
      exact invariant _ ih
  have hz := LinearMap.mem_ker.mp (invisible (orbit j.val))
  rw [(active_first_arrival G j).2, div_eq_zero_iff] at hz
  exact hz.elim (alpha_ne_zero G j.isLt) (by norm_num)

theorem closing_remote_switch (F : Path n) (h : ℕ) (j : Fin n) (hj : j ≠ 0) (hr : h < j.val) :
    let G := closingPath F h 0 (by norm_num)
    let H := switchAt G j hj
    LinearMap.ker (defect G) ≠ LinearMap.ker (defect H) ∧
      (¬ ∃ K : Submodule ℝ (State n), LinearMap.ker (defect G) ≤ K ∧ K ≤ LinearMap.ker target ∧
        ∀ x ∈ K, returned H x ∈ K) := by
  let G := closingPath F h 0 (by norm_num)
  let H := switchAt G j hj
  have hw : G.weak j = 0 := if_neg (not_le.mpr hr)
  have hs : G.swapped j ≠ H.swapped j := Ne.symm (switch_at_bit G j hj)
  exact ⟨physical_kernel_changes G H j hw hs, no_common_invisible_kernel G H j hw hs⟩

end
end Max.PositiveExteriorPath

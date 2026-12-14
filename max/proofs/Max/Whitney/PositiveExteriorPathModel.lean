import Max.BackwardEuler.PassiveExteriorFamilyModel

/-! The positive three-port exterior path in its original physical coordinates. -/

namespace Max.PositiveExteriorPath

set_option autoImplicit false
noncomputable section

inductive Port | a | b | c
  deriving DecidableEq, Fintype

abbrev Coord (n : ℕ) := Fin n × Port
abbrev State (n : ℕ) := Coord n → ℝ

/-- The edge index `j` joins vertices `j` and `j+1`. Its coefficient includes the seam sign. -/
structure Path (n : ℕ) [NeZero n] where
  swapped : Fin n → Bool
  root_swap : swapped 0 = false
  edge : Fin (n - 1) → ℝ
  edge_ne : ∀ i, edge i ≠ 0
  edge_bound : ∀ i, |edge i| ≤ 1 / 2
  weak : Fin n → ℝ
  weak_nonneg : ∀ j, 0 ≤ weak j
  weak_le_one : ∀ j, weak j ≤ 1
  root_weak : weak 0 = 1

variable {n : ℕ} [NeZero n]

def exchange : Port → Port
  | .a => .c
  | .b => .b
  | .c => .a

/-- Physical identifier of a logical port. The same bit determines the inverse lookup. -/
def port (F : Path n) (j : Fin n) (p : Port) : Port :=
  if F.swapped j then exchange p else p

@[simp] theorem port_involutive (F : Path n) (j : Fin n) (p : Port) :
    port F j (port F j p) = p := by
  cases h : F.swapped j <;> cases p <;> simp [port, h, exchange]

@[simp] theorem port_root (F : Path n) (p : Port) : port F 0 p = p := by simp [port, F.root_swap]

@[simp] theorem port_b (F : Path n) (j : Fin n) : port F j .b = .b := by
  cases h : F.swapped j <;> simp [port, h, exchange]

theorem state_ext (F : Path n) {x y : State n}
    (eq : ∀ j p, x (j, port F j p) = y (j, port F j p)) : x = y := by
  funext ⟨j, p⟩
  simpa using eq j (port F j p)

/-- Zero extension makes the terminal edge and terminal state explicit. -/
def coeff (F : Path n) (j : ℕ) : ℝ := if h : j < n - 1 then F.edge ⟨j, h⟩ else 0

theorem coeff_bound (F : Path n) (j : ℕ) : |coeff F j| ≤ 1 / 2 := by
  unfold coeff
  split
  · exact F.edge_bound _
  · norm_num

theorem coeff_ne (F : Path n) {j : ℕ} (hj : j < n - 1) : coeff F j ≠ 0 := by
  simpa [coeff, hj] using F.edge_ne ⟨j, hj⟩

def reader (F : Path n) (j : ℕ) (p : Port) : State n →ₗ[ℝ] ℝ :=
  if h : j < n then LinearMap.proj (⟨j, h⟩, port F ⟨j, h⟩ p) else 0

def read (F : Path n) (x : State n) (j : ℕ) (p : Port) : ℝ := reader F j p x

@[simp] theorem read_fin (F : Path n) (x : State n) (j : Fin n) (p : Port) :
    read F x j.val p = x (j, port F j p) := by simp [read, reader, j.isLt]

theorem read_of_ge (F : Path n) (x : State n) {j : ℕ} (hj : n ≤ j) (p : Port) :
    read F x j p = 0 := by simp [read, reader, not_lt.mpr hj]

/-- The returned difference in physical row order. At each vertex one row uses the next
physical active column, one is the dummy identity, and one has the weak coefficient. -/
def defect (F : Path n) : State n →ₗ[ℝ] State n :=
  LinearMap.pi fun i => match port F i.1 i.2 with
    | .a => LinearMap.proj (i.1, port F i.1 .a) - coeff F i.1.val • reader F (i.1.val + 1) .a
    | .b => LinearMap.proj (i.1, .b)
    | .c => F.weak i.1 • LinearMap.proj (i.1, port F i.1 .c)

@[simp] theorem defect_active (F : Path n) (x : State n) (j : Fin n) :
    defect F x (j, port F j .a) =
      x (j, port F j .a) - coeff F j.val * read F x (j.val + 1) .a := by
  simp [defect, smul_eq_mul, read]

@[simp] theorem defect_dummy (F : Path n) (x : State n) (j : Fin n) :
    defect F x (j, .b) = x (j, .b) := by simp [defect]

@[simp] theorem defect_weak (F : Path n) (x : State n) (j : Fin n) :
    defect F x (j, port F j .c) = F.weak j * x (j, port F j .c) := by
  simp [defect, smul_eq_mul]

theorem read_defect_active (F : Path n) (x : State n) (j : ℕ) :
    read F (defect F x) j .a = read F x j .a - coeff F j * read F x (j + 1) .a := by
  by_cases hj : j < n
  · have at_j (z : State n) : read F z j .a = z (⟨j, hj⟩, port F ⟨j, hj⟩ .a) :=
      read_fin F z ⟨j, hj⟩ .a
    rw [at_j, at_j]
    exact defect_active F x ⟨j, hj⟩
  · simp [read_of_ge F _ (Nat.le_of_not_gt hj), read_of_ge F x (j := j + 1) (by omega)]

def target : State n →ₗ[ℝ] ℝ := (1 / 2 : ℝ) • LinearMap.proj (0, Port.a)

@[simp] theorem target_apply (x : State n) : target x = x (0, .a) / 2 := by
  simp [target, smul_eq_mul, div_eq_inv_mul]

theorem target_read (F : Path n) (x : State n) : target x = read F x 0 .a / 2 := by
  have hn : 0 < n := Nat.pos_of_ne_zero (NeZero.ne n)
  simp [target_apply, read, reader, hn, show (⟨0, hn⟩ : Fin n) = 0 from Fin.ext rfl]

/-- All three original residual rows at vertices strictly below `h` are retained. -/
def mask (h : ℕ) : State n →ₗ[ℝ] State n :=
  LinearMap.pi fun i => if i.1.val < h then LinearMap.proj i else 0

omit [NeZero n] in
@[simp] theorem mask_apply (h : ℕ) (x : State n) (i : Coord n) :
    mask h x i = if i.1.val < h then x i else 0 := by
  simp only [mask, LinearMap.pi_apply]
  split <;> rfl

/-- Ordered signed product along the unique path from the root to vertex `j`. -/
def alpha (F : Path n) (j : ℕ) : ℝ := ∏ i ∈ Finset.range j, coeff F i

@[simp] theorem alpha_zero (F : Path n) : alpha F 0 = 1 := by simp [alpha]

theorem alpha_succ (F : Path n) (j : ℕ) :
    alpha F (j + 1) = alpha F j * coeff F j := Finset.prod_range_succ _ _

theorem alpha_ne_zero (F : Path n) {j : ℕ} (hj : j < n) : alpha F j ≠ 0 := by
  apply Finset.prod_ne_zero_iff.mpr
  intro i hi
  have hi' := Finset.mem_range.mp hi
  exact coeff_ne F (by omega)

theorem alpha_bound (F : Path n) (j : ℕ) : |alpha F j| ≤ (1 / 2 : ℝ)^j := by
  induction j with
  | zero => simp
  | succ j ih =>
    rw [alpha_succ, abs_mul, pow_succ]
    exact mul_le_mul ih (coeff_bound F _) (abs_nonneg _) (by positivity)

def factor (F : Path n) (h : ℕ) : State n →ₗ[ℝ] ℝ :=
  (1 / 2 : ℝ) • ∑ j ∈ Finset.range h, alpha F j • reader F j .a

theorem factor_apply (F : Path n) (h : ℕ) (r : State n) :
    factor F h r = (1 / 2) * ∑ j ∈ Finset.range h, alpha F j * read F r j .a := by
  simp [factor, read, LinearMap.sum_apply, smul_eq_mul]

theorem energy_blocks (F : Path n) (x : State n) :
    PassiveExteriorFamily.energy x = ∑ j,
      (x (j, port F j .a)^2 + x (j, port F j .b)^2 + x (j, port F j .c)^2) := by
  simp only [PassiveExteriorFamily.energy, Fintype.sum_prod_type]
  apply Finset.sum_congr rfl
  intro j _
  have univ_ports : (Finset.univ : Finset Port) = {.a, .b, .c} := by decide
  rw [univ_ports]
  cases h : F.swapped j <;> simp [port, h, exchange] <;> ring

/-- Embed arbitrary active values in their original physical coordinates. -/
def activeOnly (F : Path n) (z : Fin n → ℝ) : State n :=
  fun i => if port F i.1 i.2 = .a then z i.1 else 0

@[simp] theorem activeOnly_apply (F : Path n) (z : Fin n → ℝ) (j : Fin n) (p : Port) :
    activeOnly F z (j, port F j p) = if p = .a then z j else 0 := by simp [activeOnly]

theorem energy_activeOnly (F : Path n) (z : Fin n → ℝ) :
    PassiveExteriorFamily.energy (activeOnly F z) = ∑ j, z j ^ 2 := by
  rw [energy_blocks F]
  simp only [activeOnly_apply]
  simp

/-- Backward substitution on the active rows, including the zero terminal value. -/
def backsolve (F : Path n) (z : Fin n → ℝ) (j : ℕ) : ℝ :=
  if hj : j < n then z ⟨j, hj⟩ + coeff F j * backsolve F z (j + 1) else 0
termination_by n - j
decreasing_by omega

private theorem read_backsolve (F : Path n) (z : Fin n → ℝ) (j : ℕ) :
    read F (activeOnly F (fun i => backsolve F z i.val)) j .a = backsolve F z j := by
  by_cases hj : j < n
  · change read F _ (⟨j, hj⟩ : Fin n).val .a = _
    rw [read_fin, activeOnly_apply]
    rfl
  · rw [read_of_ge F _ (Nat.le_of_not_gt hj), backsolve]
    simp [hj]

/-- Even at singular weak endpoints, every pure active residual is compatible. -/
theorem active_preimage (F : Path n) (z : Fin n → ℝ) : ∃ x, defect F x = activeOnly F z := by
  refine ⟨activeOnly F (fun i => backsolve F z i.val), state_ext F fun j p => ?_⟩
  cases p with
  | a =>
    rw [defect_active, activeOnly_apply, activeOnly_apply, read_backsolve, backsolve]
    simp [j.isLt]
  | b => simp [activeOnly, port_b]
  | c => simp

end
end Max.PositiveExteriorPath

/-- info: 'Max.PositiveExteriorPath.active_preimage' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.PositiveExteriorPath.active_preimage

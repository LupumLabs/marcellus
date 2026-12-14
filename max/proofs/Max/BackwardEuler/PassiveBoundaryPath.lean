import Max.BackwardEuler.LocalFeedbackBoundary
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Logic.Equiv.Fin.Rotate
import Mathlib.Tactic

/-! The passive boundary path in its registered Euclidean physical coordinates. A path has
`n+1` vertices. The port order is positive from root to tip, then negative from
tip to root. At each port the two Bool indices are the physical u,v coordinates. -/

namespace Max.PassiveBoundaryPath

open Finset
open scoped BigOperators

abbrev Port (n : ℕ) := Fin (2 * n + 2)
abbrev Mode (n : ℕ) := EuclideanSpace ℝ (Port n)
abbrev State (n : ℕ) := EuclideanSpace ℝ (Port n × Bool)

variable {n : ℕ}

/-- Zero-based physical owner, so the graph distance from the root is its value. -/
def owner (i : Port n) : Fin (n+1) :=
  ⟨min i.val i.rev.val, by
    have hi := i.isLt
    change min i.val (2 * n + 2 - (i.val + 1)) < n + 1
    omega⟩

def plus (j : Fin (n+1)) : Port n := ⟨j.val, by have := j.isLt; omega⟩

@[simp] theorem owner_plus (j : Fin (n+1)) : owner (plus j) = j := by
  apply Fin.ext
  change min j.val (2*n+2-(j.val+1)) = j.val
  have := j.isLt
  omega

@[simp] theorem owner_rev (i : Port n) : owner i.rev = owner i := by
  apply Fin.ext
  simp [owner, min_comm]

/-- Source port for one closed row. The outgoing seam source is its reversal. -/
def step (n : ℕ) : Equiv.Perm (Port n) := finRotate _
def seam (n : ℕ) : Equiv.Perm (Port n) := (step n).trans Fin.revPerm

noncomputable section

def visible : State n →ₗ[ℝ] Mode n where
  toFun x := WithLp.toLp 2 fun i => (3*x (i,false) + 4*x (i,true))/5
  map_add' x y := by ext i; dsimp; ring
  map_smul' a x := by ext i; dsimp; ring

def hidden (x : State n) : Mode n :=
  WithLp.toLp 2 fun i => (-4*x (i,false) + 3*x (i,true))/5

def physical (z h : Mode n) : State n := WithLp.toLp 2 fun (i,b) =>
  if b then (4*z i + 3*h i)/5 else (3*z i - 4*h i)/5

@[simp] theorem visible_physical (z h : Mode n) : visible (physical z h) = z := by
  ext i
  change (3*((3*z i-4*h i)/5)+4*((4*z i+3*h i)/5))/5 = _
  ring

@[simp] theorem hidden_physical (z h : Mode n) : hidden (physical z h) = h := by
  ext i
  change (-4*((3*z i-4*h i)/5)+3*((4*z i+3*h i)/5))/5 = _
  ring

theorem physical_modes (x : State n) : physical (visible x) (hidden x) = x := by
  ext ⟨i,b⟩
  cases b <;> dsimp [physical,visible,hidden] <;> ring

theorem mode_energy (x : State n) : ‖x‖^2 = ‖visible x‖^2 + ‖hidden x‖^2 := by
  simp only [EuclideanSpace.real_norm_sq_eq, Fintype.sum_prod_type, Fintype.sum_bool,
    ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  change _ = ((3*x (i,false)+4*x (i,true))/5)^2 + ((-4*x (i,false)+3*x (i,true))/5)^2
  ring

theorem projection_bound (x : State n) : ‖visible x‖ ≤ ‖x‖ := by
  have := mode_energy x
  nlinarith [norm_nonneg x, sq_nonneg ‖hidden x‖, norm_nonneg (visible x)]

def route (p : Equiv.Perm (Port n)) : Mode n →ₗ[ℝ] Mode n where
  toFun x := WithLp.toLp 2 fun i => x (p i)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem route_isometry (p : Equiv.Perm (Port n)) (x : Mode n) : ‖route p x‖ = ‖x‖ := by
  apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  simp only [EuclideanSpace.real_norm_sq_eq]
  exact Equiv.sum_comp p fun i => x i ^ 2

def seamReturn (x : State n) : State n := WithLp.toLp 2 fun (i,b) => x (seam n i,b)

theorem seam_isometry (x : State n) : ‖seamReturn x‖ = ‖x‖ := by
  apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  simp only [EuclideanSpace.real_norm_sq_eq, Fintype.sum_prod_type]
  exact Equiv.sum_comp (seam n) fun i => ∑ b, x (i,b)^2

@[simp] theorem seam_visible (x : State n) :
    visible (seamReturn x) = route (seam n) (visible x) := rfl
@[simp] theorem seam_hidden (x : State n) :
    hidden (seamReturn x) = route (seam n) (hidden x) := rfl

/-- The two-mode physical direction-changing block, including its off-diagonal. -/
theorem physical_child_channels (q t u v : ℝ) :
    let z := (3*u+4*v)/5
    let h := (-4*u+3*v)/5
    (3*(q*z)-4*(t*h))/5 = (9*q+16*t)/25*u + (12*(q-t))/25*v ∧
    (4*(q*z)+3*(t*h))/5 = (12*(q-t))/25*u + (16*q+9*t)/25*v := by
  dsimp
  constructor <;> ring

/-- The child at the root emits a/2 into the negative travelling port. -/
def childZ (a : ℝ) (z : Mode n) : Mode n := WithLp.toLp 2 fun i =>
  z i.rev / 2 + if i.rev = 0 then a/2 else 0

def childH (t : Fin (n+1) → ℝ) (h : Mode n) : Mode n := WithLp.toLp 2 fun i =>
  t (owner i) * h i.rev

def scatter (t : Fin (n+1) → ℝ) (a : ℝ) (x : State n) : State n :=
  physical (childZ a (visible x)) (childH t (hidden x))

def output (z : Mode n) : ℝ := z 0 / 2

def target (x : State n) : ℝ := output (visible x)

def closed (t : Fin (n+1) → ℝ) (x : State n) : State n := seamReturn (scatter t 0 x)
def defect (t : Fin (n+1) → ℝ) (x : State n) : State n := x - closed t x

def observed (n : ℕ) : Mode n →ₗ[ℝ] Mode n := (1/2 : ℝ) • route (step n)

theorem closed_visible (t : Fin (n+1) → ℝ) (x : State n) :
    visible (closed t x) = observed n (visible x) := by
  simp only [closed, seam_visible, scatter, visible_physical]
  ext i
  change (_ / 2 + (if ((step n i).rev).rev = 0 then (0:ℝ)/2 else 0)) = 1/2 * _
  simp [div_eq_inv_mul, seam, route]

theorem closed_hidden (t : Fin (n+1) → ℝ) (x : State n) (i : Port n) :
    hidden (closed t x) i = t (owner (step n i)) * hidden x (step n i) := by
  simp only [closed, seam_hidden, scatter, hidden_physical]
  change t (owner (step n i).rev) * hidden x ((step n i).rev).rev = _
  simp

theorem quotient (t : Fin (n+1) → ℝ) (x : State n) :
    visible (defect t x) = visible x - observed n (visible x) := by
  rw [defect, map_sub, closed_visible]

theorem observed_norm (z : Mode n) : ‖observed n z‖ = (1/2 : ℝ) * ‖z‖ := by
  change ‖(1/2 : ℝ) • route _ z‖ = _
  rw [norm_smul, route_isometry]
  norm_num


/-- One local root block. Its drive and internal columns are tested jointly. -/
theorem root_block_passive (a z : ℝ) : (z/2)^2 + (z/2+a/2)^2 ≤ a^2 + z^2 := by
  nlinarith [sq_nonneg (a-z), sq_nonneg a, sq_nonneg z]

theorem childZ_energy (a : ℝ) (z : Mode n) :
    (output z)^2 + ‖childZ a z‖^2 ≤ a^2 + ‖z‖^2 := by
  have reindex : ‖childZ a z‖^2 =
      ∑ i : Port n, (z i/2 + if i = 0 then a/2 else 0)^2 := by
    rw [EuclideanSpace.real_norm_sq_eq]
    exact Equiv.sum_comp Fin.revPerm (fun i : Port n => (z i/2 + if i = 0 then a/2 else 0)^2)
  rw [reindex, EuclideanSpace.real_norm_sq_eq]
  have localBound (i : Port n) :
      (if i = 0 then (output z)^2 else 0) + (z i/2 + if i = 0 then a/2 else 0)^2 ≤
        (if i = 0 then a^2 else 0) + (z i)^2 := by
    by_cases hi : i = 0
    · subst i; simpa [output] using root_block_passive a (z 0)
    · simp only [hi, if_false, zero_add, add_zero]; nlinarith [sq_nonneg (z i)]
  simpa [Finset.sum_add_distrib] using Finset.sum_le_sum (s := Finset.univ) (fun i _ => localBound i)

theorem childH_energy (t : Fin (n+1) → ℝ) (ht : ∀ j, t j ∈ Set.Icc 0 1) (h : Mode n) :
    ‖childH t h‖^2 ≤ ‖h‖^2 := by
  rw [EuclideanSpace.real_norm_sq_eq, EuclideanSpace.real_norm_sq_eq,
    ← Equiv.sum_comp Fin.revPerm (fun i : Port n => h i ^ 2)]
  apply Finset.sum_le_sum
  intro i _
  change (t (owner i) * h i.rev)^2 ≤ (h i.rev)^2
  rw [mul_pow]
  have hj := ht (owner i)
  exact mul_le_of_le_one_left (sq_nonneg _) (by nlinarith [mul_nonneg hj.1 (sub_nonneg.mpr hj.2)])

/-- Full passivity of the assembled scattering, including its external drive column. -/
theorem scattering_passive (t : Fin (n+1) → ℝ) (ht : ∀ j, t j ∈ Set.Icc 0 1)
    (a : ℝ) (x : State n) :
    (target x)^2 + ‖seamReturn (scatter t a x)‖^2 ≤ a^2 + ‖x‖^2 := by
  rw [seam_isometry, mode_energy (scatter t a x), mode_energy x]
  simp only [scatter, visible_physical, hidden_physical, target]
  linarith [childZ_energy a (visible x), childH_energy t ht (hidden x)]

/-- The model with uniform hidden amplitude has this exact hidden block. -/
theorem uniform_hidden (δ : ℝ) (x : State n) :
    hidden (closed (fun _ => 1-δ) x) = (1-δ) • route (step n) (hidden x) := by
  ext i
  exact closed_hidden _ _ i

theorem uniform_closed_norm (δ : ℝ) (hδ : δ ∈ Set.Icc 0 (1/2 : ℝ)) (x : State n) :
    ‖closed (fun _ => 1-δ) x‖ ≤ (1-δ)*‖x‖ := by
  have ht : 0 ≤ 1-δ := by linarith [hδ.2]
  apply (sq_le_sq₀ (norm_nonneg _) (mul_nonneg ht (norm_nonneg x))).mp
  rw [mode_energy, closed_visible, observed_norm, uniform_hidden, norm_smul, route_isometry,
    Real.norm_eq_abs, abs_of_nonneg ht]
  simp only [mul_pow, mode_energy x, mul_add]
  gcongr
  linarith [hδ.2]

/-- Lower singular gain in the original physical Euclidean coordinates. -/
theorem gap_lower (δ : ℝ) (hδ : δ ∈ Set.Icc 0 (1/2 : ℝ)) (x : State n) :
    δ * ‖x‖ ≤ ‖defect (fun _ => 1-δ) x‖ := by
  have h := norm_sub_norm_le x (closed (fun _ => 1-δ) x)
  unfold defect
  linarith [uniform_closed_norm δ hδ x]

def hiddenConstant (n : ℕ) : State n := physical 0 (WithLp.toLp 2 fun _ => 1)

theorem hiddenConstant_ne : hiddenConstant n ≠ 0 := by
  intro h
  have he := congrArg (fun x : State n => x (0,false)) h
  change (3*0-4*1)/5 = (0:ℝ) at he
  norm_num at he

theorem hiddenConstant_defect (δ : ℝ) :
    defect (fun _ => 1-δ) (hiddenConstant n) = δ • hiddenConstant n := by
  have hz := closed_visible (fun _ : Fin (n+1) => 1-δ) (hiddenConstant n)
  have hh := uniform_hidden δ (hiddenConstant n)
  rw [hiddenConstant, visible_physical, map_zero] at hz
  rw [hiddenConstant, hidden_physical] at hh
  unfold defect
  rw [← physical_modes (closed _ _)]
  unfold hiddenConstant
  rw [hz, hh]
  ext ⟨i,b⟩
  cases b <;> dsimp [physical, route] <;> ring

/-- An attained least gain, including the singular endpoint. -/
theorem gap_attained (δ : ℝ) (hδ : 0 ≤ δ) :
    hiddenConstant n ≠ 0 ∧
      ‖defect (fun _ => 1-δ) (hiddenConstant n)‖ = δ * ‖hiddenConstant n‖ := by
  exact ⟨hiddenConstant_ne, by rw [hiddenConstant_defect, norm_smul, Real.norm_eq_abs, abs_of_nonneg hδ]⟩

theorem endpoint_kernel :
    hiddenConstant n ≠ 0 ∧ defect (fun _ => 1) (hiddenConstant n) = 0 := by
  exact ⟨hiddenConstant_ne, by simpa using (hiddenConstant_defect (n := n) 0)⟩

theorem observed_resolvent (t : Fin (n+1) → ℝ) (x : State n) :
    ‖visible x‖ ≤ 2 * ‖defect t x‖ := by
  have h := norm_sub_norm_le (visible x) (observed n (visible x))
  rw [← quotient t x, observed_norm] at h
  linarith [projection_bound (defect t x)]

theorem target_descent (t : Fin (n+1) → ℝ) (x : State n) (hx : defect t x = 0) :
    target x = 0 := by
  have h := observed_resolvent t x
  simp [hx] at h
  simp [target, output, h]



/-- The k-term quotient polynomial as a scalar row on physical residuals.
The cycle iterate makes this definition total even when the path is short. -/
def factorAt (i : Port n) (k : ℕ) (b : State n) : ℝ :=
  (∑ l ∈ range k, (1/2 : ℝ)^l * visible b ((step n)^[l] i))/2

def factor (k : ℕ) (b : State n) : ℝ := factorAt 0 k b

theorem geometric_row (z : Mode n) (i : Port n) (k : ℕ) :
    (WeakBlockTarget.geometric (observed n) k z) i =
      ∑ l ∈ range k, (1/2 : ℝ)^l * z ((step n)^[l] i) := by
  induction k generalizing i with
  | zero => simp [WeakBlockTarget.geometric]
  | succ k ih =>
    change z i + 1/2 * ((WeakBlockTarget.geometric (observed n) k z) (step n i)) = _
    rw [ih, Finset.sum_range_succ', Finset.mul_sum]
    simp only [Function.iterate_zero_apply, pow_zero, one_mul, Function.iterate_succ_apply, pow_succ']
    rw [add_comm]
    congr 1
    apply Finset.sum_congr rfl
    intro _ _
    ring

theorem factor_geometric (k : ℕ) (b : State n) :
    factor k b = output (WeakBlockTarget.geometric (observed n) k (visible b)) := by
  simp [factor, factorAt, output, geometric_row]

theorem residual_row (t : Fin (n+1) → ℝ) (x : State n) (i : Port n) :
    visible (defect t x) i = visible x i - 1/2 * visible x (step n i) := by
  rw [quotient]
  rfl

theorem telescoping (t : Fin (n+1) → ℝ) (x : State n) (k : ℕ) :
    target x - factor k (defect t x) =
      (1/2 : ℝ)^(k+1) * visible x ((step n)^[k] 0) := by
  induction k with
  | zero => simp [factor, factorAt, target, output]; ring
  | succ k ih =>
    unfold factor factorAt at *
    rw [Finset.sum_range_succ, residual_row, Function.iterate_succ_apply', pow_succ _ (k+1)]
    rw [pow_succ] at ih
    rw [pow_succ]
    linarith only [ih]

theorem step_iterate_root (l : ℕ) (hl : l < 2*n+2) :
    ((step n)^[l] 0) = (⟨l,hl⟩ : Port n) := by
  have h := congrFun (finCycle_eq_finRotate_iterate (k := (⟨l,hl⟩ : Port n))) 0
  simpa [step, finCycle] using h.symm

def prefixPlus (n k : ℕ) (hk : k ≤ n+1) (l : Fin k) : Port n :=
  plus ⟨l.val, lt_of_lt_of_le l.isLt hk⟩

/-- On an unwrapped prefix the physical row reads precisely the positive pair at
each retained vertex. In the report the one-based vertex number is l+1. -/
theorem physical_prefix (k : ℕ) (hk : k ≤ n+1) (b : State n) :
    factor k b = (∑ l : Fin k, (1/2 : ℝ)^l.val *
      ((3*b (prefixPlus n k hk l,false) + 4*b (prefixPlus n k hk l,true))/5))/2 := by
  unfold factor factorAt
  rw [← Fin.sum_univ_eq_sum_range]
  congr 1
  apply Finset.sum_congr rfl
  intro i _
  rw [step_iterate_root i.val (by have := i.isLt; omega)]
  rfl

def trace (j : Fin (n+1)) (x : State n) : ℝ := visible x (plus j)

theorem prefix_replay (t : Fin (n+1) → ℝ) (x : State n) (k : ℕ) (hk : k < n+1) :
    target x - factor k (defect t x) = (1/2 : ℝ)^(k+1) * trace ⟨k,hk⟩ x := by
  rw [telescoping, step_iterate_root k (by omega)]
  rfl

theorem scalar_trace (j : Fin (n+1)) (x : State n) :
    trace j x = (3*x (plus j,false) + 4*x (plus j,true))/5 := rfl



/-- One source pair and the identity slot are all a physical residual row reads. -/
def stencil (s : Port n × Bool) : Finset (Port n × Bool) :=
  {s, (step n s.1,false), (step n s.1,true)}

theorem card_stencil (s : Port n × Bool) : (stencil s).card ≤ 3 := by
  unfold stencil
  exact (Finset.card_insert_le _ _).trans
    (Nat.succ_le_succ ((Finset.card_insert_le _ _).trans (by simp)))

def transported (b : Bool) (t u v : ℝ) : ℝ :=
  if b then 12*(1/2-t)/25*u + (16*(1/2)+9*t)/25*v
  else (9*(1/2)+16*t)/25*u + 12*(1/2-t)/25*v

theorem original_row (t : Fin (n+1) → ℝ) (x : State n) (i : Port n) (b : Bool) :
    defect t x (i,b) = x (i,b) - transported b (t (owner (step n i)))
      (x (step n i,false)) (x (step n i,true)) := by
  change x (i,b) - closed t x (i,b) = _
  rw [← physical_modes (closed t x), closed_visible]
  cases b <;>
    dsimp only [physical, WithLp.ofLp_toLp, Bool.false_eq_true, if_false, if_true] <;>
    rw [closed_hidden] <;>
    dsimp [transported, observed, route, visible, hidden] <;> ring

theorem original_row_local (t : Fin (n+1) → ℝ) (x y : State n) (s : Port n × Bool)
    (agree : ∀ j ∈ stencil s, x j = y j) : defect t x s = defect t y s := by
  rcases s with ⟨i,b⟩
  rw [original_row, original_row]
  rw [agree (i,b) (by simp [stencil]), agree (step n i,false) (by simp [stencil]),
    agree (step n i,true) (by simp [stencil])]

theorem adjacent_owners (i : Port n) :
    (owner (step n i)).val ≤ (owner i).val + 1 ∧
      (owner i).val ≤ (owner (step n i)).val + 1 := by
  have hs := coe_finRotate (n := 2*n+1) i
  change ((step n i).val) = _ at hs
  change min (step n i).val (2*n+2-((step n i).val+1)) ≤ min i.val (2*n+2-(i.val+1))+1 ∧
    min i.val (2*n+2-(i.val+1)) ≤ min (step n i).val (2*n+2-((step n i).val+1))+1
  rw [hs]
  split
  · rename_i h; subst i; simp
  · have := i.isLt; omega

theorem stencil_collar (k : ℕ) (s j : Port n × Bool) (hs : (owner s.1).val < k)
    (hj : j ∈ stencil s) : (owner j.1).val ≤ k := by
  simp only [stencil, mem_insert, mem_singleton] at hj
  rcases hj with rfl | rfl | rfl
  · omega
  all_goals exact (adjacent_owners _).1.trans (by omega)

/-- The negative and positive ports of a physical owner. -/
def ownedPort (j : Fin (n+1)) (negative : Bool) : Port n :=
  if negative then (plus j).rev else plus j

@[simp] theorem owner_ownedPort (j : Fin (n+1)) (d : Bool) : owner (ownedPort j d) = j := by
  cases d <;> simp [ownedPort]

private theorem plus_ne_rev_plus (j l : Fin (n+1)) : plus j ≠ (plus l).rev := by
  intro he
  have hh := congrArg Fin.val he
  change j.val = 2*n+2-(l.val+1) at hh
  have := j.isLt
  have := l.isLt
  omega

private theorem ownedPort_injective {j l : Fin (n+1)} {d e : Bool}
    (he : ownedPort j d = ownedPort l e) : j = l ∧ d = e := by
  have hj := congrArg owner he
  simp only [owner_ownedPort] at hj
  subst l
  refine ⟨rfl, ?_⟩
  cases d <;> cases e <;> first | rfl | exact (plus_ne_rev_plus j j he).elim |
    exact (plus_ne_rev_plus j j he.symm).elim

private def retainedEmbedding (n k : ℕ) (hk : k ≤ n+1) :
    (Fin k × Bool × Bool) ↪ (Port n × Bool) where
  toFun s := (ownedPort ⟨s.1.val, lt_of_lt_of_le s.1.isLt hk⟩ s.2.1, s.2.2)
  inj' := by
    rintro ⟨i,d,b⟩ ⟨j,e,c⟩ h
    obtain ⟨hl, rfl⟩ := ownedPort_injective (congrArg Prod.fst h)
    have hij : i = j := Fin.ext (congrArg (fun u : Fin (n+1) => u.val) hl)
    have hbc : b = c := congrArg Prod.snd h
    subst_vars
    rfl

def retainedSlots (n k : ℕ) (hk : k ≤ n+1) : Finset (Port n × Bool) :=
  Finset.univ.map (retainedEmbedding n k hk)

private def factorEmbedding (n k : ℕ) (hk : k ≤ n+1) :
    (Fin k × Bool) ↪ (Port n × Bool) where
  toFun s := (prefixPlus n k hk s.1, s.2)
  inj' := by
    rintro ⟨i,b⟩ ⟨j,c⟩ h
    exact Prod.ext (Fin.ext (congrArg (fun a : Port n × Bool => a.1.val) h)) (congrArg (fun u : Port n × Bool => u.2) h)

def factorSlots (n k : ℕ) (hk : k ≤ n+1) : Finset (Port n × Bool) :=
  Finset.univ.map (factorEmbedding n k hk)

def traceSlots (n k : ℕ) (hk : k < n+1) : Finset (Port n × Bool) :=
  {(plus ⟨k,hk⟩,false), (plus ⟨k,hk⟩,true)}

theorem card_retainedSlots (n k : ℕ) (hk : k ≤ n+1) :
    (retainedSlots n k hk).card = 4*k := by simp [retainedSlots]; omega

theorem card_factorSlots (n k : ℕ) (hk : k ≤ n+1) :
    (factorSlots n k hk).card = 2*k := by simp [factorSlots]; omega

theorem card_traceSlots (n k : ℕ) (hk : k < n+1) : (traceSlots n k hk).card = 2 := by
  simp [traceSlots]

theorem mem_retainedSlots {k : ℕ} {hk : k ≤ n+1} {s : Port n × Bool} :
    s ∈ retainedSlots n k hk ↔ (owner s.1).val < k := by
  constructor
  · rintro hs
    obtain ⟨⟨i,d,b⟩, _, rfl⟩ := Finset.mem_map.mp hs
    change (owner (ownedPort _ d)).val < k
    rw [owner_ownedPort]
    exact i.isLt
  · rcases s with ⟨p,b⟩
    intro hp
    let j := owner p
    have jh : j.val < k := hp
    have hpos : plus j = p ∨ (plus j).rev = p := by
      by_cases h : p.val ≤ n
      · left; apply Fin.ext
        change min p.val (2*n+2-(p.val+1)) = p.val
        omega
      · right; apply Fin.ext
        change 2*n+2-(min p.val (2*n+2-(p.val+1))+1) = p.val
        have := p.isLt
        omega
    rcases hpos with he | he
    · exact Finset.mem_map.mpr ⟨(⟨j.val,jh⟩,false,b), mem_univ _, Prod.ext he rfl⟩
    · exact Finset.mem_map.mpr ⟨(⟨j.val,jh⟩,true,b), mem_univ _, Prod.ext he rfl⟩

theorem mem_factorSlots {k : ℕ} {hk : k ≤ n+1} {s : Port n × Bool} :
    s ∈ factorSlots n k hk ↔ s.1.val < k := by
  constructor
  · intro hs
    obtain ⟨⟨i,b⟩, _, rfl⟩ := Finset.mem_map.mp hs
    exact i.isLt
  · intro h
    exact Finset.mem_map.mpr ⟨(⟨s.1.val,h⟩,s.2), mem_univ _, Prod.ext (Fin.ext rfl) rfl⟩

theorem replay_radius (n k : ℕ) (hk : k ≤ n+1) (s j : Port n × Bool)
    (hs : s ∈ retainedSlots n k hk) (hj : j ∈ stencil s) : (owner j.1).val ≤ k :=
  stencil_collar k s j (mem_retainedSlots.mp hs) hj

/-- On a short graph the same ten terms may wrap. They read only registered
graph coordinates, all of whose owners have distance at most nine. -/
theorem short_path_support (hn : n+1 ≤ 10) (l : ℕ) (s : Port n × Bool) :
    (owner ((step n)^[l] 0)).val ≤ 9 ∧
      ∀ j ∈ stencil s, (owner j.1).val ≤ 9 := by
  constructor
  · have := (owner ((step n)^[l] 0)).isLt; omega
  · intro j _
    have := (owner j.1).isLt
    omega



/-- A unit physical impulse exposes the actual scalar row coefficient. -/
def impulse (s : Port n × Bool) : State n :=
  WithLp.toLp 2 fun j => if j = s then 1 else 0

def channelWeight (b : Bool) : ℝ := if b then 4/5 else 3/5

@[simp] theorem channelWeight_pos (b : Bool) : 0 < channelWeight b := by
  cases b <;> norm_num [channelWeight]

theorem visible_impulse (s : Port n × Bool) (i : Port n) :
    visible (impulse s) i = if i = s.1 then channelWeight s.2 else 0 := by
  rcases s with ⟨p,b⟩
  by_cases h : i = p <;> cases b <;> simp [visible, impulse, channelWeight, h]

theorem factor_coefficient (k : ℕ) (hk : k ≤ n+1) (s : Port n × Bool) :
    factor k (impulse s) =
      if s.1.val < k then (1/2 : ℝ)^(s.1.val+1) * channelWeight s.2 else 0 := by
  rw [factor, factorAt, ← Fin.sum_univ_eq_sum_range]
  have hit (l : Fin k) : (step n)^[l.val] 0 = s.1 ↔ l.val = s.1.val := by
    rw [step_iterate_root l.val (by have := l.isLt; omega)]
    exact Fin.ext_iff
  simp_rw [visible_impulse, hit]
  by_cases hs : s.1.val < k
  · let j : Fin k := ⟨s.1.val,hs⟩
    have eq (l : Fin k) : l.val = s.1.val ↔ l = j := by
      change l.val = j.val ↔ l = j
      exact Fin.ext_iff.symm
    simp_rw [eq, mul_ite, mul_zero]
    simp [hs, j, pow_succ]
    ring
  · have miss (l : Fin k) : l.val ≠ s.1.val := by have := l.isLt; omega
    simp [miss, hs]

theorem support_factor (k : ℕ) (hk : k ≤ n+1) (s : Port n × Bool) :
    factor k (impulse s) ≠ 0 ↔ s ∈ factorSlots n k hk := by
  rw [factor_coefficient k hk, mem_factorSlots]
  split_ifs with hs
  · exact iff_of_true (mul_ne_zero (by positivity) (channelWeight_pos _).ne') hs
  · simp [hs]

theorem support_trace (k : ℕ) (hk : k < n+1) (s : Port n × Bool) :
    trace ⟨k,hk⟩ (impulse s) ≠ 0 ↔ s ∈ traceSlots n k hk := by
  unfold trace
  rw [visible_impulse]
  rcases s with ⟨i,b⟩
  by_cases hi : plus (⟨k,hk⟩ : Fin (n+1)) = i
  · subst i; cases b <;> norm_num [traceSlots, channelWeight]
  · cases b <;> simp [traceSlots, hi, Ne.symm hi]

/-- A coefficient at radius k-1 is really used. The scalar remainder reads a
nonzero coefficient at distance k, so the two radii are attained. -/
theorem radii_attained (k : ℕ) (hk : k+1 < n+1) :
    ∃ s j : Port n × Bool,
      (owner s.1).val = k ∧ (owner j.1).val = k+1 ∧
      factor (k+1) (impulse s) ≠ 0 ∧
      trace ⟨k+1,hk⟩ (impulse j) ≠ 0 ∧ j ∈ stencil s := by
  let i : Fin (n+1) := ⟨k,by omega⟩
  let l : Fin (n+1) := ⟨k+1,hk⟩
  have hs : step n (plus i) = plus l := finRotate_of_lt (by omega : k < 2*n+1)
  refine ⟨(plus i,false), (plus l,false), ?_, ?_, ?_, ?_, ?_⟩
  · simp [i]
  · simp [l]
  · apply (support_factor _ hk.le _).mpr
    exact mem_factorSlots.mpr (Nat.lt_succ_self k)
  · apply (support_trace _ _ _).mpr
    simp [traceSlots, l]
  · simp [stencil, hs]

def outputMap (n : ℕ) : Mode n →ₗ[ℝ] ℝ where
  toFun := output
  map_add' x y := by change (x 0+y 0)/2 = x 0/2+y 0/2; ring
  map_smul' a x := by change (a*x 0)/2 = a*(x 0/2); ring

theorem observed_factor_eq (k : ℕ) (b : State n) :
    LocalFeedbackBoundary.observedFactor (observed n) (outputMap n) visible k b = factor k b :=
  (factor_geometric k b).symm

/-- The I-A rows define a linear defect on the complete physical residual space. -/
def defectMap (t : Fin (n+1) → ℝ) : State n →ₗ[ℝ] State n where
  toFun := defect t
  map_add' x y := by
    ext ⟨i,b⟩
    change defect t (x+y) (i,b) = defect t x (i,b) + defect t y (i,b)
    simp only [original_row, PiLp.add_apply]
    cases b <;> dsimp [transported] <;> ring
  map_smul' a x := by
    ext ⟨i,b⟩
    change defect t (a • x) (i,b) = a * defect t x (i,b)
    simp only [original_row, PiLp.smul_apply, smul_eq_mul]
    cases b <;> dsimp [transported] <;> ring

theorem linear_quotient (t : Fin (n+1) → ℝ) :
    visible.comp (defectMap t) = (LinearMap.id - observed n).comp visible :=
  LinearMap.ext (quotient t)

/-- The observed-quotient bound holds for every physical state and every hidden amplitude. -/
theorem original_residual_tail (t : Fin (n+1) → ℝ) (x : State n) (k : ℕ) :
    ‖target x - factor k (defect t x)‖ ≤ (1/2 : ℝ)^k * ‖defect t x‖ := by
  have h := LocalFeedbackBoundary.observed_tail (defectMap t) ((outputMap n).comp visible)
    (observed n) visible visible (outputMap n) (linear_quotient t) rfl
    (q := (1/2 : ℝ)) (a := (1/2 : ℝ)) (b := 1) (by norm_num) (by norm_num) (by norm_num)
    (fun z => (observed_norm z).le) (fun b => by simpa using projection_bound b)
    (fun z => by
      change ‖z 0/2‖ ≤ (1/2 : ℝ)*‖z‖
      rw [norm_div]
      norm_num
      have hc : |z 0| ≤ ‖z‖ := PiLp.norm_apply_le z (0 : Port n)
      linarith) k x
  rw [observed_factor_eq] at h
  change ‖target x - factor k (defect t x)‖ ≤ 1/2*1*(1/2 : ℝ)^k/(1-1/2)*‖defect t x‖ at h
  convert h using 1
  ring



theorem thousandth (t : Fin (n+1) → ℝ) (x : State n) :
    ‖target x - factor 10 (defect t x)‖ ≤ (1/1000 : ℝ) * ‖defect t x‖ := by
  apply (original_residual_tail t x 10).trans
  gcongr
  norm_num

def factorMap (n k : ℕ) : State n →ₗ[ℝ] ℝ :=
  LocalFeedbackBoundary.observedFactor (observed n) (outputMap n) visible k

def retainMap (n k : ℕ) (hk : k ≤ n+1) : State n →ₗ[ℝ] State n where
  toFun x := WithLp.toLp 2 fun s => if s ∈ retainedSlots n k hk then x s else 0
  map_add' x y := by
    ext s
    by_cases hs : s ∈ retainedSlots n k hk <;> simp [hs]
  map_smul' a x := by
    ext s
    by_cases hs : s ∈ retainedSlots n k hk <;> simp [hs]

theorem retain_prefix (k : ℕ) (hk : k ≤ n+1) (x : State n) (l : Fin k) (b : Bool) :
    retainMap n k hk x (prefixPlus n k hk l,b) = x (prefixPlus n k hk l,b) := by
  have hm : (prefixPlus n k hk l,b) ∈ retainedSlots n k hk := by
    rw [mem_retainedSlots]
    simp [prefixPlus]
  simp [retainMap, hm]

theorem factor_supported (n k : ℕ) (hk : k ≤ n+1) :
    (factorMap n k).comp (retainMap n k hk) = factorMap n k := by
  apply LinearMap.ext
  intro x
  change (factorMap n k) ((retainMap n k hk) x) = (factorMap n k) x
  unfold factorMap
  rw [observed_factor_eq, observed_factor_eq, physical_prefix k hk, physical_prefix k hk]
  simp only [retain_prefix]

/-- The seam exchanges adjacent opposite travelling directions, with the unused
outgoing negative root and positive tip ports self-returned. -/
theorem seam_interior (j : ℕ) (hj : j < n) :
    seam n (plus ⟨j,by omega⟩) = (plus ⟨j+1,by omega⟩).rev ∧
    seam n (plus ⟨j+1,by omega⟩).rev = plus ⟨j,by omega⟩ := by
  constructor
  · change (finRotate _ (plus _)).rev = _
    exact congrArg Fin.rev (finRotate_of_lt (by omega : j < 2*n+1))
  · change (finRotate _ (plus _).rev).rev = _
    have h : (plus (⟨j+1,by omega⟩ : Fin (n+1))).rev.val < 2*n+1 := by
      change 2*n+2-(j+1+1) < 2*n+1
      omega
    rw [show finRotate _ (plus (⟨j+1,by omega⟩ : Fin (n+1))).rev =
        ⟨_,Nat.succ_lt_succ h⟩ from finRotate_of_lt h]
    apply Fin.ext
    change 2*n+2-((2*n+2-(j+1+1)+1)+1) = j
    omega

theorem seam_endpoints (n : ℕ) :
    seam n (plus (0 : Fin (n+1))).rev = (plus 0).rev ∧
      seam n (plus (Fin.last n)) = plus (Fin.last n) := by
  constructor
  · change (finRotate _ (Fin.last (2*n+1))).rev = _
    rw [finRotate_last]
    rfl
  · change (finRotate _ (plus (Fin.last n))).rev = _
    rw [show finRotate _ (plus (Fin.last n)) = ⟨_,by omega⟩ from
      finRotate_of_lt (by omega : n < 2*n+1)]
    apply Fin.ext
    change 2*n+2-(n+1+1) = n
    omega

theorem ten_slot_counts (n : ℕ) (hn : 10 < n+1) :
    (retainedSlots n 10 hn.le).card = 40 ∧ (factorSlots n 10 hn.le).card = 20 ∧
    (traceSlots n 10 hn).card = 2 := by
  rw [card_retainedSlots, card_factorSlots, card_traceSlots]
  decide



def portEnergy (x : State n) (i : Port n) : ℝ := x (i,false)^2 + x (i,true)^2

theorem port_modes (x : State n) (i : Port n) :
    portEnergy x i = (visible x i)^2 + (hidden x i)^2 := by
  dsimp [portEnergy, visible, hidden]
  ring

/-- Local energy replay for one incoming physical pair, the reversed outgoing pair,
and the root's drive/output block when that input pair is the positive root. -/
theorem child_pair_passive (t : Fin (n+1) → ℝ) (ht : ∀ j, t j ∈ Set.Icc 0 1)
    (a : ℝ) (x : State n) (i : Port n) :
    portEnergy (scatter t a x) i.rev + (if i = 0 then (target x)^2 else 0) ≤
      portEnergy x i + (if i = 0 then a^2 else 0) := by
  rw [port_modes, port_modes]
  simp only [scatter, visible_physical, hidden_physical]
  change ((visible x) i.rev.rev/2 + (if i.rev.rev = 0 then a/2 else 0))^2 +
    (t (owner i.rev)*hidden x i.rev.rev)^2 + _ ≤ _
  simp only [Fin.rev_rev, owner_rev]
  have h₀ := (ht (owner i)).1
  have h₁ := (ht (owner i)).2
  have hh : (t (owner i) * hidden x i)^2 ≤ (hidden x i)^2 := by
    rw [mul_pow]
    exact mul_le_of_le_one_left (sq_nonneg _) (by nlinarith [mul_nonneg h₀ (sub_nonneg.mpr h₁)])
  by_cases hi : i = 0
  · subst i
    simp only [ite_true]
    dsimp only [target, output]
    linarith [root_block_passive a ((visible x) 0)]
  · simp [hi]
    nlinarith [sq_nonneg (visible x i)]

theorem profile_hasTail (n k : ℕ) (hk : k ≤ n+1) (t : Fin (n+1) → ℝ) :
    LocalResidualTarget.HasTail (innerₗ (State n)) (innerₗ ℝ) (defectMap t)
      ((outputMap n).comp visible) (retainMap n k hk) (factorMap n k) (((1/2 : ℝ)^k)^2) := by
  apply LocalFeedbackBoundary.hasTail_of_norm_bound (factor_supported n k hk) (by positivity)
  intro x
  change ‖target x - LocalFeedbackBoundary.observedFactor _ _ visible k (defect t x)‖ ≤ _
  rw [observed_factor_eq]
  exact original_residual_tail t x k



theorem whole_path_mask (n : ℕ) : retainMap n (n+1) le_rfl = LinearMap.id := by
  apply LinearMap.ext
  intro x
  ext s
  have h : s ∈ retainedSlots n (n+1) le_rfl := mem_retainedSlots.mpr (owner s.1).isLt
  simp [retainMap, h]

/-- The short profile retains exactly the entire original graph (at most forty
slots) and evaluates the same ten-term polynomial through any cycle wrap. -/
theorem short_profile_hasTail (n : ℕ) (hn : n+1 ≤ 10) (t : Fin (n+1) → ℝ) :
    (retainedSlots n (n+1) le_rfl).card ≤ 40 ∧
      LocalResidualTarget.HasTail (innerₗ (State n)) (innerₗ ℝ) (defectMap t)
        ((outputMap n).comp visible) (retainMap n (n+1) le_rfl) (factorMap n 10)
        ((1/1000 : ℝ)^2) := by
  constructor
  · rw [card_retainedSlots]
    omega
  · rw [whole_path_mask]
    apply LocalFeedbackBoundary.hasTail_of_norm_bound (LinearMap.comp_id _) (by norm_num)
    intro x
    change ‖target x - LocalFeedbackBoundary.observedFactor _ _ visible 10 (defect t x)‖ ≤ _
    rw [observed_factor_eq]
    exact thousandth t x


end
end Max.PassiveBoundaryPath
/-- info: 'Max.PassiveBoundaryPath.scattering_passive' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.PassiveBoundaryPath.scattering_passive

/-- info: 'Max.PassiveBoundaryPath.linear_quotient' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.PassiveBoundaryPath.linear_quotient

/-- info: 'Max.PassiveBoundaryPath.gap_lower' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.PassiveBoundaryPath.gap_lower

/-- info: 'Max.PassiveBoundaryPath.gap_attained' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.PassiveBoundaryPath.gap_attained

/-- info: 'Max.PassiveBoundaryPath.endpoint_kernel' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.PassiveBoundaryPath.endpoint_kernel

/-- info: 'Max.PassiveBoundaryPath.target_descent' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.PassiveBoundaryPath.target_descent

/-- info: 'Max.PassiveBoundaryPath.original_residual_tail' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.PassiveBoundaryPath.original_residual_tail

/-- info: 'Max.PassiveBoundaryPath.prefix_replay' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.PassiveBoundaryPath.prefix_replay

/-- info: 'Max.PassiveBoundaryPath.support_factor' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.PassiveBoundaryPath.support_factor

/-- info: 'Max.PassiveBoundaryPath.support_trace' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.PassiveBoundaryPath.support_trace

/-- info: 'Max.PassiveBoundaryPath.radii_attained' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.PassiveBoundaryPath.radii_attained

/-- info: 'Max.PassiveBoundaryPath.replay_radius' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.PassiveBoundaryPath.replay_radius

/-- info: 'Max.PassiveBoundaryPath.profile_hasTail' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.PassiveBoundaryPath.profile_hasTail

/-- info: 'Max.PassiveBoundaryPath.short_profile_hasTail' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.PassiveBoundaryPath.short_profile_hasTail

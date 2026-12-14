import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Endpoint control for backward transport on the two meshes

A kernel row transports a terminal node to nodes on the preceding mesh.
The coordinate below is distance to the chosen wall. All nodes, including
both pinned endpoints, participate until the final strip is measured.
-/

namespace Navier.FrozenAnchorSpan.Reached

open scoped BigOperators
noncomputable section

variable {ι : Type*} [Fintype ι]

def barrier (R x : ℝ) : ℝ := R ^ 2 / (R + x) ^ 2

theorem barrier_nonneg (R x : ℝ) : 0 ≤ barrier R x := by
  unfold barrier
  positivity

private theorem inverse_square_majorant {z : ℝ} (lo : -(1 / 2) ≤ z) :
    1 / (1 + z) ^ 2 ≤ 1 - 2 * z + 16 * z ^ 2 := by
  have den : 0 < 1 + z := by linarith
  apply (div_le_iff₀ (sq_pos_of_pos den)).mpr
  have c : 3 + 2 * z ≤ 16 * (1 + z) ^ 2 := by nlinarith [sq_nonneg (z + 1 / 2)]
  nlinarith [mul_le_mul_of_nonneg_left c (sq_nonneg z)]

/-- The generic hypotheses are local to one actual stencil row. A martingale
remap has zero first moment. Evolution may drift towards the wall at a rate
proportional to its distance from that wall. -/
structure RowLaw (h x : ℝ) (y k : ι → ℝ) : Prop where
  nonneg : ∀ j, 0 ≤ k j
  unit : ∑ j, k j = 1
  drift : -(h * x / 20) ≤ ∑ j, k j * (y j - x)
  jump : ∀ j, k j ≠ 0 → |y j - x| ≤ 4 * h / 3

private theorem barrier_point {h R x y : ℝ} (hh : 0 < h) (hR : 0 < R)
    (hx : 0 ≤ x) (hy : 0 ≤ y) (small : 8 * h / 3 ≤ R) (scale : 16 * h ≤ R ^ 2)
    (near : |y - x| ≤ 4 * h / 3) :
    barrier R y ≤ barrier R x * ((1 + 16 * h / 9) - (2 / (R + x)) * (y - x)) := by
  let z := (y - x) / (R + x)
  have den : 0 < R + x := by positivity
  have den' : 0 < R + y := by positivity
  have nl := (abs_le.mp near).1
  have lo : -(1 / 2) ≤ z := (le_div_iff₀ den).mpr (by linarith)
  have zsq : z ^ 2 ≤ h / 9 := by
    dsimp only [z]
    rw [div_pow]
    apply (div_le_iff₀ (sq_pos_of_pos den)).mpr
    have b : (y - x) ^ 2 ≤ (4 * h / 3) ^ 2 := by
      simpa only [sq_abs] using (sq_le_sq₀ (abs_nonneg _) (by positivity)).mpr near
    have d : 16 * h ≤ (R + x) ^ 2 := by nlinarith [mul_nonneg hR.le hx,sq_nonneg x]
    nlinarith [mul_le_mul_of_nonneg_left d hh.le]
  have identity : barrier R y = barrier R x * (1 / (1 + z) ^ 2) := by
    dsimp only [barrier,z]
    field_simp [den.ne',den'.ne']
    ring
  rw [identity]
  apply mul_le_mul_of_nonneg_left _ (barrier_nonneg ..)
  apply le_trans (inverse_square_majorant lo)
  have same : 2 * z = (2 / (R + x)) * (y - x) := by dsimp only [z]; ring
  linarith

theorem RowLaw.barrier_bound {h R x : ℝ} {y k : ι → ℝ} (law : RowLaw h x y k)
    (hh : 0 < h) (hR : 0 < R) (hx : 0 ≤ x) (hy : ∀ j, 0 ≤ y j)
    (small : 8 * h / 3 ≤ R) (scale : 16 * h ≤ R ^ 2) :
    ∑ j, k j * barrier R (y j) ≤ (1 + 2 * h) * barrier R x := by
  let d := 2 / (R + x)
  let c := 1 + 16 * h / 9
  have den : 0 < R + x := by positivity
  have each (j : ι) : k j * barrier R (y j) ≤
      barrier R x * (c * k j - d * (k j * (y j - x))) := by
    by_cases zero : k j = 0
    · simp [zero]
    · have b := barrier_point hh hR hx (hy j) small scale (law.jump j zero)
      calc
        _ ≤ k j * (barrier R x * (c - d * (y j - x))) :=
          mul_le_mul_of_nonneg_left b (law.nonneg j)
        _ = _ := by ring
  calc
    _ ≤ ∑ j, barrier R x * (c * k j - d * (k j * (y j - x))) :=
      Finset.sum_le_sum fun j _ => each j
    _ = barrier R x * (c - d * ∑ j, k j * (y j - x)) := by
      rw [← Finset.mul_sum,Finset.sum_sub_distrib,← Finset.mul_sum,← Finset.mul_sum,law.unit,mul_one]
    _ ≤ _ := by
      rw [mul_comm (1 + 2 * h)]
      apply mul_le_mul_of_nonneg_left _ (barrier_nonneg ..)
      have positive : 0 ≤ d := by dsimp [d]; positivity
      have drift := mul_le_mul_of_nonneg_left law.drift positive
      have loss : d * (h * x / 20) ≤ h / 10 := by
        dsimp only [d]
        rw [div_mul_eq_mul_div]
        apply (div_le_iff₀ den).mpr
        nlinarith [mul_nonneg hR.le hh.le]
      dsimp only [c]
      linarith

def push (p : ι → ℝ) (K : ι → ι → ℝ) (j : ι) : ℝ := ∑ i, p i * K i j

def weighted (R : ℝ) (x p : ι → ℝ) := ∑ i, |p i| * barrier R (x i)

theorem weighted_push {h R : ℝ} {x y : ι → ℝ} {K : ι → ι → ℝ} (p : ι → ℝ)
    (law : ∀ i, RowLaw h (x i) y (K i)) (hh : 0 < h) (hR : 0 < R)
    (hx : ∀ i, 0 ≤ x i) (hy : ∀ i, 0 ≤ y i) (small : 8 * h / 3 ≤ R)
    (scale : 16 * h ≤ R ^ 2) :
    weighted R y (push p K) ≤ (1 + 2 * h) * weighted R x p := by
  unfold weighted
  calc
    _ ≤ ∑ j, ∑ i, |p i| * (K i j * barrier R (y j)) := by
      apply Finset.sum_le_sum
      intro j _
      unfold push
      have tri := Finset.abs_sum_le_sum_abs (fun i => p i * K i j) Finset.univ
      calc
        _ ≤ (∑ i, |p i * K i j|) * barrier R (y j) :=
          mul_le_mul_of_nonneg_right tri (barrier_nonneg ..)
        _ = _ := by simp only [Finset.sum_mul,abs_mul,abs_of_nonneg ((law _).nonneg _),mul_assoc]
    _ = ∑ i, |p i| * ∑ j, K i j * barrier R (y j) := by rw [Finset.sum_comm]; simp [Finset.mul_sum]
    _ ≤ ∑ i, |p i| * ((1 + 2 * h) * barrier R (x i)) := by
      exact Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left
        ((law i).barrier_bound hh hR (hx i) hy small scale) (abs_nonneg _)
    _ = _ := by simp only [Finset.mul_sum]; apply Finset.sum_congr rfl; intros; ring

/-- The product is in backward chronological order. A chain starts from the
actual terminal hats and advances through each full, partial, or remap row. -/
inductive Chain (h : ℝ) (terminal hats : ι → ℝ) : ℕ → (ι → ℝ) → (ι → ℝ) → Prop where
  | start : Chain h terminal hats 0 terminal hats
  | step {n x p} (previous : Chain h terminal hats n x p) (y : ι → ℝ) (K : ι → ι → ℝ)
      (hx : ∀ i, 0 ≤ x i) (hy : ∀ j, 0 ≤ y j)
      (law : ∀ i, RowLaw h (x i) y (K i)) : Chain h terminal hats (n + 1) y (push p K)

theorem Chain.weighted_bound {h R : ℝ} {terminal hats x p : ι → ℝ} {n : ℕ}
    (chain : Chain h terminal hats n x p) (hh : 0 < h) (hR : 0 < R)
    (small : 8 * h / 3 ≤ R) (scale : 16 * h ≤ R ^ 2) :
    weighted R x p ≤ (1 + 2 * h) ^ n * weighted R terminal hats := by
  induction chain with
  | start => simp
  | step previous y K hx hy law ih =>
    apply le_trans (weighted_push _ law hh hR hx hy small scale)
    rw [pow_succ, mul_right_comm]
    simpa only [mul_comm (1 + 2 * h),mul_assoc] using
      mul_le_mul_of_nonneg_left ih (by positivity : 0 ≤ 1 + 2 * h)

def stripMass (r : ℝ) (x p : ι → ℝ) := ∑ i, if x i ≤ r then |p i| else 0

theorem stripMass_le {r R : ℝ} (x p : ι → ℝ) (hx : ∀ i, 0 ≤ x i)
    (hR : 0 < R) (width : r ≤ R) : stripMass r x p ≤ 4 * weighted R x p := by
  simp only [stripMass,weighted,Finset.mul_sum]
  apply Finset.sum_le_sum
  intro i _
  by_cases inside : x i ≤ r
  · rw [if_pos inside]
    have den : 0 < R + x i := by linarith [hx i]
    have b : 1 / 4 ≤ barrier R (x i) := by
      apply (le_div_iff₀ (sq_pos_of_pos den)).mpr
      have sq := (sq_le_sq₀ den.le (by positivity : 0 ≤ 2 * R)).mpr (by linarith : R + x i ≤ 2 * R)
      nlinarith
    nlinarith [mul_le_mul_of_nonneg_left b (abs_nonneg (p i))]
  · rw [if_neg inside]
    positivity [barrier_nonneg R (x i)]

/-- Summing the barrier on the terminal mesh costs its physical width. The
exceptional cells need only the true lower mesh spacing, including at a wall. -/
private theorem barrier_interval {h R u v : ℝ} (hh : 0 < h) (hR : 0 < R) (hu : 0 ≤ u)
    (gap : 2 * h / 3 ≤ v - u) :
    h / 2 * barrier R v ≤ 3 * R ^ 2 / 4 * (1 / (R + u) - 1 / (R + v)) := by
  have hu' : 0 < R + u := by positivity
  have hv' : 0 < R + v := by linarith
  have diff : 0 ≤ v - u := by linarith
  calc
    _ = (h / 2) * (R ^ 2 / (R + v) ^ 2) := rfl
    _ ≤ (3 / 4 * (v - u)) * (R ^ 2 / (R + v) ^ 2) := by
      apply mul_le_mul_of_nonneg_right _ (by positivity)
      linarith
    _ = (3 * R ^ 2 / 4) * ((v - u) / (R + v) ^ 2) := by ring
    _ ≤ (3 * R ^ 2 / 4) * ((v - u) / ((R + u) * (R + v))) := by
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      apply div_le_div_of_nonneg_left diff (mul_pos hu' hv')
      rw [sq]
      exact mul_le_mul_of_nonneg_right (by linarith) hv'.le
    _ = _ := by field_simp; ring

theorem terminal_weighted {n : ℕ} (order : Fin (n + 1) ≃ ι) (node : ℕ → ℝ)
    {terminal hats : ι → ℝ} (coordinates : ∀ i, terminal (order i) = node i)
    {h R : ℝ} (hh : 0 < h) (hR : 0 < R) (wall : node 0 = 0)
    (inside : ∀ i ≤ n, 0 ≤ node i) (gap : ∀ i < n, 2 * h / 3 ≤ node (i + 1) - node i)
    (hat : ∀ i, |hats i| ≤ h / 2) : weighted R terminal hats ≤ h / 2 + 3 * R / 4 := by
  let C := 3 * R ^ 2 / 4
  have tail : (∑ i ∈ Finset.range n, h / 2 * barrier R (node (i + 1))) ≤
      C * (1 / (R + node 0) - 1 / (R + node n)) := by
    rw [← Finset.sum_range_sub' (fun i => 1 / (R + node i)),Finset.mul_sum]
    exact Finset.sum_le_sum fun i hi => barrier_interval hh hR
      (inside i (Finset.mem_range.mp hi).le) (gap i (Finset.mem_range.mp hi))
  calc
    _ = ∑ i : Fin (n + 1), |hats (order i)| * barrier R (terminal (order i)) :=
      (order.sum_comp _).symm
    _ ≤ ∑ i : Fin (n + 1), h / 2 * barrier R (node i) := by
      exact Finset.sum_le_sum fun i _ => (coordinates i) ▸
        mul_le_mul_of_nonneg_right (hat (order i)) (barrier_nonneg R (terminal (order i)))
    _ = (∑ i ∈ Finset.range n, h / 2 * barrier R (node (i + 1))) + h / 2 := by
      rw [Fin.sum_univ_eq_sum_range (fun i => h / 2 * barrier R (node i)),Finset.sum_range_succ']
      simp [wall,barrier,hR.ne']
    _ ≤ _ := by
      have loss : 0 ≤ C * (1 / (R + node n)) := by
        dsimp only [C]
        have hnode := inside n le_rfl
        positivity
      have start : C * (1 / (R + node 0)) = 3 * R / 4 := by
        dsimp only [C]
        rw [wall,add_zero]
        field_simp
      linarith [mul_sub C (1 / (R + node 0)) (1 / (R + node n))]

/-- Quantitative absolute wall mass, including the endpoint atom. Either
orientation of the terminal node labels can be supplied via `order`. -/
theorem Chain.wall_strip {n stages : ℕ} {terminal hats x p : ι → ℝ} {h r : ℝ}
    (chain : Chain h terminal hats stages x p) (hh : 0 < h) (unitWidth : h ≤ 1) (hr : 0 ≤ r)
    (duration : (stages : ℝ) * h ≤ 1) (hx : ∀ i, 0 ≤ x i)
    (order : Fin (n + 1) ≃ ι) (node : ℕ → ℝ) (coordinates : ∀ i, terminal (order i) = node i)
    (wall : node 0 = 0) (inside : ∀ i ≤ n, 0 ≤ node i)
    (gap : ∀ i < n, 2 * h / 3 ≤ node (i + 1) - node i) (hat : ∀ i, |hats i| ≤ h / 2) :
    stripMass r x p ≤ 4 * Real.exp 2 * (h / 2 + 3 * (r + 4 * Real.sqrt h) / 4) := by
  let R := r + 4 * Real.sqrt h
  have root := Real.sq_sqrt hh.le
  have pos := Real.sqrt_pos.mpr hh
  have hR : 0 < R := by dsimp only [R]; positivity
  have rootOne := Real.sqrt_le_one.mpr unitWidth
  have small : 8 * h / 3 ≤ R := by dsimp only [R]; nlinarith [mul_nonneg pos.le (sub_nonneg.mpr rootOne)]
  have scale : 16 * h ≤ R ^ 2 := by dsimp only [R]; nlinarith [mul_nonneg hr pos.le,sq_nonneg r]
  have expBound : (1 + 2 * h) ^ stages ≤ Real.exp 2 := by
    calc
      _ ≤ (Real.exp (2 * h)) ^ stages := by
        apply pow_le_pow_left₀ (by positivity)
        linarith [Real.add_one_le_exp (2 * h)]
      _ = Real.exp ((stages : ℝ) * (2 * h)) := (Real.exp_nat_mul ..).symm
      _ ≤ Real.exp 2 := Real.exp_le_exp.mpr (by linarith)
  have mass := terminal_weighted order node coordinates hh hR wall inside gap hat
  have nonneg : 0 ≤ weighted R terminal hats :=
    Finset.sum_nonneg fun i _ => mul_nonneg (abs_nonneg _) (barrier_nonneg ..)
  have weight := (chain.weighted_bound hh hR small scale).trans
    (mul_le_mul expBound mass nonneg (Real.exp_nonneg _))
  have strip := stripMass_le x p hx hR (show r ≤ R by dsimp only [R]; linarith)
  calc
    _ ≤ 4 * weighted R x p := strip
    _ ≤ 4 * (Real.exp 2 * (h / 2 + 3 * R / 4)) := by linarith
    _ = _ := by ring

/-! ### Local certificates on actual evolution and remap rows -/

inductive Side where | left | right

def Side.distance : Side → ℝ → ℝ
  | .left, x => x
  | .right, x => 1 - x

theorem Side.nonneg (side : Side) {x : ℝ} (lo : 0 ≤ x) (hi : x ≤ 1) : 0 ≤ side.distance x := by
  cases side <;> simp_all [distance]

theorem Side.jump (side : Side) (x y : ℝ) : |side.distance y - side.distance x| = |y - x| := by
  cases side with
  | left => rfl
  | right =>
    change |1 - y - (1 - x)| = _
    rw [show 1 - y - (1 - x) = -(y - x) by ring,abs_neg]

variable [DecidableEq ι]

/-- Row with explicitly named source nodes. Repeated indices accumulate
their weights, so the same definition covers an identity endpoint row. -/
def taps {σ : Type*} [Fintype σ] (atNode : σ → ι) (w : σ → ℝ) (j : ι) : ℝ :=
  ∑ s, if atNode s = j then w s else 0

theorem taps_pair {σ : Type*} [Fintype σ] (atNode : σ → ι) (w : σ → ℝ) (v : ι → ℝ) :
    ∑ j, taps atNode w j * v j = ∑ s, w s * v (atNode s) := by
  simp only [taps,Finset.sum_mul]
  rw [Finset.sum_comm]
  simp [ite_mul]

theorem taps_law {σ : Type*} [Fintype σ] (atNode : σ → ι) (w : σ → ℝ)
    {h x : ℝ} (y : ι → ℝ) (prob : ∀ s, 0 ≤ w s) (unit : ∑ s, w s = 1)
    (mean : -(h * x / 20) ≤ ∑ s, w s * (y (atNode s) - x))
    (jump : ∀ s, |y (atNode s) - x| ≤ 4 * h / 3) : RowLaw h x y (taps atNode w) := by
  refine ⟨fun j => Finset.sum_nonneg fun s _ => by split_ifs <;> simp_all, ?_, ?_, ?_⟩
  · simpa only [mul_one] using (taps_pair atNode w (fun _ => 1)).trans (by simpa using unit)
  · rwa [taps_pair]
  · intro j supported
    by_contra far
    apply supported
    apply Finset.sum_eq_zero
    intro s _
    by_cases equal : atNode s = j
    · exact False.elim (far (equal ▸ jump s))
    · simp [equal]

theorem endpoint_law (side : Side) (nodes : ι → ℝ) (i : ι) {h : ℝ} (hh : 0 ≤ h)
    (lo : 0 ≤ nodes i) (hi : nodes i ≤ 1) :
    RowLaw h (side.distance (nodes i)) (fun j => side.distance (nodes j))
      (fun j => if i = j then 1 else 0) := by
  refine ⟨fun j => by split_ifs <;> norm_num, by simp, ?_, ?_⟩
  · simp only [ite_mul,one_mul,zero_mul,Finset.sum_ite_eq,Finset.mem_univ,if_true,sub_self]
    have := mul_nonneg hh (side.nonneg lo hi)
    linarith
  · intro j support
    by_cases eq : i = j
    · simp only [eq,sub_self,abs_zero]
      positivity
    · simp [eq] at support

def q (x : ℝ) := x * (1 - x) / 2

private theorem q_bound {x : ℝ} (lo : 0 ≤ x) (hi : x ≤ 1) :
    0 ≤ q x ∧ q x ≤ 1 / 8 := by
  unfold q
  exact ⟨by positivity [sub_nonneg.mpr hi],by nlinarith [sq_nonneg (x - 1 / 2)]⟩

private theorem q_wall (side : Side) (x : ℝ) :
    2 * q x ≤ side.distance x := by
  cases side <;> simp only [q,Side.distance] <;> nlinarith [sq_nonneg x,sq_nonneg (1 - x)]

def alpha (s d κ x m : ℝ) := s / d * κ * (1 / 4 + q x * m)
def beta (s d κ x m : ℝ) := s / d * κ * (1 / 4 - q x * m)

private theorem weight_bounds {h s d κ c : ℝ} (hh : 0 < h) (hs : 0 ≤ s) (step : s ≤ h)
    (width : 2 * h / 3 ≤ d) (lam : 0 ≤ κ) (cap : κ ≤ 1 / 20)
    (lo : 0 ≤ c) (hi : c ≤ 1) : 0 ≤ s / d * κ * c ∧ s / d * κ * c ≤ 3 / 40 := by
  have hd : 0 < d := by linarith
  have factor : s / d ≤ 3 / 2 := (div_le_iff₀ hd).mpr (by linarith)
  refine ⟨by positivity, ?_⟩
  calc
    s / d * κ * c ≤ (3 / 2 : ℝ) * (1 / 20) * 1 := by gcongr
    _ = 3 / 40 := by norm_num

/-- Both adjacent widths and both reached secant means enter the actual
three-point window row. The formula includes a partial final time step. -/
theorem evolution_law (side : Side) (nodes : ι → ℝ) (l c r : ι)
    {x dL dR mL mR κ s h : ℝ} (hh : 0 < h) (hs : 0 ≤ s) (step : s ≤ h)
    (lo : 0 ≤ x) (hi : x ≤ 1) (lam : 0 ≤ κ) (cap : κ ≤ 1 / 20)
    (tubeL : |mL| ≤ 1) (tubeR : |mR| ≤ 1)
    (wl : 2 * h / 3 ≤ dL) (wr : 2 * h / 3 ≤ dR)
    (wl' : dL ≤ 4 * h / 3) (wr' : dR ≤ 4 * h / 3)
    (left : nodes l = x - dL) (center : nodes c = x) (right : nodes r = x + dR) :
    let a := alpha s dL κ x mL
    let b := beta s dR κ x mR
    RowLaw h (side.distance x) (fun j => side.distance (nodes j)) (taps ![l,c,r] ![a,1-a-b,b]) := by
  dsimp only
  let a := alpha s dL κ x mL
  let b := beta s dR κ x mR
  have qB := q_bound lo hi
  have product (m : ℝ) (tube : |m| ≤ 1) : |q x * m| ≤ 1 / 8 := by
    rw [abs_mul,abs_of_nonneg qB.1]
    exact (mul_le_mul_of_nonneg_left tube qB.1).trans (by simpa using qB.2)
  obtain ⟨ml,mh⟩ := abs_le.mp (product mL tubeL)
  obtain ⟨nl,nh⟩ := abs_le.mp (product mR tubeR)
  have aB : 0 ≤ a ∧ a ≤ 3 / 40 := weight_bounds hh hs step wl lam cap (by linarith) (by linarith)
  have bB : 0 ≤ b ∧ b ≤ 3 / 40 := weight_bounds hh hs step wr lam cap (by linarith) (by linarith)
  have dl : 0 < dL := by linarith
  have dr : 0 < dR := by linarith
  have mean : -dL * a + dR * b = -(s * κ * q x * (mL + mR)) := by
    dsimp only [a,b,alpha,beta]
    field_simp
    ring
  have absMean : |-dL * a + dR * b| ≤ h * side.distance x / 20 := by
    rw [mean,abs_neg,abs_mul,abs_mul,abs_mul,abs_of_nonneg hs,abs_of_nonneg lam,abs_of_nonneg qB.1]
    have total : |mL + mR| ≤ 2 := (abs_add_le ..).trans (by linarith)
    have qnn := qB.1
    calc
      _ ≤ h * (1 / 20) * q x * 2 := by gcongr
      _ ≤ h * side.distance x / 20 := by
        nlinarith [mul_le_mul_of_nonneg_left (q_wall side x) hh.le]
  change RowLaw h (side.distance x) _ (taps ![l,c,r] ![a,1-a-b,b])
  apply taps_law
  · intro j
    fin_cases j <;> simp <;> linarith [aB.1,aB.2,bB.1,bB.2]
  · simp [Fin.sum_univ_three]
    ring
  · obtain ⟨lower,upper⟩ := abs_le.mp absMean
    cases side <;> simp [Fin.sum_univ_three,Side.distance,left,center,right] at * <;> linarith
  · intro j
    fin_cases j <;> simp [Side.jump,left,center,right,abs_of_pos dl,abs_of_pos dr,wl',wr']
    positivity

def overlapRow (l r : ι) (w : ℝ) := taps ![l,r] ![1-w,w]

theorem barycentric_law (side : Side) (nodes : ι → ℝ) (l r : ι)
    {h x w : ℝ} (hh : 0 ≤ h) (lo : 0 ≤ x) (hi : x ≤ 1) (wl : 0 ≤ w) (wh : w ≤ 1)
    (exactMean : (1-w) * nodes l + w * nodes r = x)
    (jl : |nodes l - x| ≤ 4 * h / 3) (jr : |nodes r - x| ≤ 4 * h / 3) :
    RowLaw h (side.distance x) (fun j => side.distance (nodes j)) (overlapRow l r w) := by
  apply taps_law
  · intro j
    fin_cases j <;> simp <;> linarith
  · simp [Fin.sum_univ_two]
  · have safe := mul_nonneg hh (side.nonneg lo hi)
    cases side <;> simp [Fin.sum_univ_two,Side.distance] at * <;> nlinarith
  · intro j
    fin_cases j <;> simpa only [Matrix.cons_val_zero,Matrix.cons_val_one,Side.jump] using (by assumption)

/-- For the A row use old nodes `u,u+h` and new node `u+h/3`. For
ordinary B use `x−2h/3,x+h/3`. The exceptional first B row starts at zero. -/
theorem overlap_coordinates (u h : ℝ) :
    (1 - 1/3) * u + (1/3) * (u+h) = u+h/3 ∧
    (1 - 2/3) * (u-2*h/3) + (2/3) * (u+h/3) = u ∧
    (1 - 3/4) * 0 + (3/4) * (4*h/3) = h := by constructor <;> [ring; constructor <;> ring]

theorem overlap_A (side : Side) (nodes : ι → ℝ) (l r : ι) {u h : ℝ} (hh : 0 ≤ h)
    (lo : 0 ≤ u+h/3) (hi : u+h/3 ≤ 1) (left : nodes l = u) (right : nodes r = u+h) :
    RowLaw h (side.distance (u+h/3)) (fun j => side.distance (nodes j)) (overlapRow l r (1/3)) := by
  apply barycentric_law side nodes l r hh lo hi (by norm_num) (by norm_num)
  · simpa only [left,right] using (overlap_coordinates u h).1
  · rw [left,abs_le]; constructor <;> linarith
  · rw [right,abs_le]; constructor <;> linarith

theorem overlap_B (side : Side) (nodes : ι → ℝ) (l r : ι) {x h : ℝ} (hh : 0 ≤ h)
    (lo : 0 ≤ x) (hi : x ≤ 1) (left : nodes l = x-2*h/3) (right : nodes r = x+h/3) :
    RowLaw h (side.distance x) (fun j => side.distance (nodes j)) (overlapRow l r (2/3)) := by
  apply barycentric_law side nodes l r hh lo hi (by norm_num) (by norm_num)
  · simpa only [left,right] using (overlap_coordinates x h).2.1
  · rw [left,abs_le]; constructor <;> linarith
  · rw [right,abs_le]; constructor <;> linarith

theorem overlap_B_first (side : Side) (nodes : ι → ℝ) (l r : ι) {h : ℝ} (hh : 0 ≤ h)
    (hi : h ≤ 1) (left : nodes l = 0) (right : nodes r = 4*h/3) :
    RowLaw h (side.distance h) (fun j => side.distance (nodes j)) (overlapRow l r (3/4)) := by
  apply barycentric_law side nodes l r hh hh hi (by norm_num) (by norm_num)
  · simpa only [left,right] using (overlap_coordinates 0 h).2.2
  · rw [left,abs_le]; constructor <;> linarith
  · rw [right,abs_le]; constructor <;> linarith

/-- Exact hat quadrature, with a missing endpoint interval represented by
zero width. The polynomial expression includes each endpoint correction. -/
def hat (x dL dR : ℝ) :=
  (12 * x - 6) * (dL + dR) / 32 + (dR ^ 2 - dL ^ 2) / 8

theorem hat_bound {h x dL dR : ℝ} (dl : 0 ≤ dL) (dr : 0 ≤ dR)
    (wl : dL ≤ 4 * h / 3) (wr : dR ≤ 4 * h / 3)
    (left : 0 ≤ x - dL) (right : x + dR ≤ 1) : |hat x dL dR| ≤ h / 2 := by
  let f := fun z : ℝ => (12 * z - 6) / 16
  have bound (z : ℝ) (a : 0 ≤ z) (b : z ≤ 1) : |f z| ≤ 3/8 := by
    dsimp [f]
    exact abs_le.mpr ⟨by linarith,by linarith⟩
  have fL := abs_le.mp (bound (x-dL) left (by linarith))
  have fC := abs_le.mp (bound x (by linarith) (by linarith))
  have fR := abs_le.mp (bound (x+dR) (by linarith) right)
  have form : hat x dL dR = (dL * (f (x-dL) + 2 * f x) + dR * (2 * f x + f (x+dR))) / 6 := by
    dsimp [hat,f]
    ring
  rw [form,abs_le]
  constructor
  · nlinarith [mul_nonneg dl (show 0 ≤ f (x-dL) + 2 * f x + 9/8 by linarith),
               mul_nonneg dr (show 0 ≤ 2 * f x + f (x+dR) + 9/8 by linarith)]
  · nlinarith [mul_nonneg dl (show 0 ≤ 9/8 - (f (x-dL) + 2 * f x) by linarith),
               mul_nonneg dr (show 0 ≤ 9/8 - (2 * f x + f (x+dR)) by linarith)]

omit [DecidableEq ι] in
/-- Nodes whose cut dual cells hit an endpoint strip of width `r` have
wall distance at most `r+h/2`. Dropping the pinned endpoint can only
decrease this unsigned mass. -/
theorem cut_strip_nodes {r h : ℝ} (side : Side) (nodes p : ι → ℝ) (cells : Finset ι)
    (touch : ∀ i ∈ cells, ∃ z, |z - nodes i| ≤ h / 2 ∧ side.distance z ≤ r) :
    ∑ i ∈ cells, |p i| ≤ stripMass (r + h/2) (fun i => side.distance (nodes i)) p := by
  classical
  let term := fun i => if side.distance (nodes i) ≤ r + h/2 then |p i| else 0
  calc
    _ = ∑ i ∈ cells, term i := by
      apply Finset.sum_congr rfl
      intro i hi
      obtain ⟨z,near,inside⟩ := touch i hi
      rw [← side.jump] at near
      have := (abs_le.mp near).1
      simp [term,show side.distance (nodes i) ≤ r + h/2 by linarith]
    _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (fun i _ _ => by
      dsimp only [term]
      split_ifs <;> positivity)

/-! ### Exact interior operand for a matched-history product difference -/

/-- `v` may be the cut cube vector already advanced by the earlier history.
Distinct physical parameters contribute a separate viscosity difference.
Endpoint identity rows contribute zero to an evolution difference. -/
theorem evolution_probe_difference (l c r : ι) (v : ι → ℝ) (s κ κ' x dL dR mL mR nL nR : ℝ) :
    let kernel := fun gain u w =>
      let a := alpha s dL gain x u
      let b := beta s dR gain x w
      taps ![l,c,r] ![a,1-a-b,b]
    (∑ j, (kernel κ mL mR j - kernel κ' nL nR j) * v j) =
      s * (κ-κ') / 4 * ((v r-v c)/dR-(v c-v l)/dL) -
      s * q x * ((κ*mL-κ'*nL) * (v c-v l) / dL + (κ*mR-κ'*nR) * (v r-v c) / dR) := by
  dsimp only
  simp [sub_mul,Finset.sum_sub_distrib,taps_pair,Fin.sum_univ_three]
  unfold alpha beta
  ring

/-- Scaled mean primitive of the actual rounded and ideal inputs. -/
def scaledPrimitive (κ rounded ideal x : ℝ) := κ * ((rounded + ideal)/2 - x)

theorem scaledPrimitive_pinned (κ x : ℝ) : scaledPrimitive κ x x x = 0 := by
  unfold scaledPrimitive
  ring

theorem scaled_secant_primitive (κ κ' x d bL bR iL iR bL' bR' iL' iR' : ℝ) (width : d ≠ 0) :
    let zL := scaledPrimitive κ bL iL x - scaledPrimitive κ' bL' iL' x
    let zR := scaledPrimitive κ bR iR (x+d) - scaledPrimitive κ' bR' iR' (x+d)
    (zR-zL)/d =
      κ * (((bR-bL)/d+(iR-iL)/d)/2-1) -
      κ' * (((bR'-bL')/d+(iR'-iL')/d)/2-1) := by
  dsimp only [scaledPrimitive]
  field_simp
  ring

/-- Cell multiplier for the earlier probe's slope when the mean-secant
difference is itself the slope of a pinned primitive. `a i` is the
later transported signed row at node `i` times the physical `q i`. -/
def edgeWeight (a d v : ℕ → ℝ) (i : ℕ) :=
  (a i+a (i+1)) * (v (i+1)-v i) / (d i)^2

private theorem collect_faces (n : ℕ) (a e : ℕ → ℝ) (left : a 0 = 0) (right : a (n+1) = 0) :
    (∑ i ∈ Finset.range n, a (i+1) * (e i+e (i+1))) =
    ∑ i ∈ Finset.range (n+1), (a i+a (i+1))*e i := by
  have l : (∑ i ∈ Finset.range (n+1), a i * e i) = ∑ i ∈ Finset.range n, a (i+1)*e (i+1) := by
    rw [Finset.sum_range_succ']; simp [left]
  have r : (∑ i ∈ Finset.range (n+1), a (i+1)*e i) = ∑ i ∈ Finset.range n, a (i+1)*e i := by
    rw [Finset.sum_range_succ]; simp [right]
  simp only [mul_add,add_mul,Finset.sum_add_distrib,l,r,add_comm]

private theorem pinned_parts (n : ℕ) (z w : ℕ → ℝ) (left : z 0 = 0) (right : z (n+1) = 0) :
    (∑ i ∈ Finset.range (n+1), (z (i+1)-z i)*w i) =
      -(∑ i ∈ Finset.range n, z (i+1)*(w (i+1)-w i)) := by
  have tel := Finset.sum_range_sub (fun i => z i*w i) (n+1)
  have terms (i : ℕ) : z (i+1)*w (i+1)-z i*w i =
      (z (i+1)-z i)*w i + z (i+1)*(w (i+1)-w i) := by ring
  simp only [terms,Finset.sum_add_distrib,left,right,zero_mul,sub_zero] at tel
  rw [Finset.sum_range_succ (fun i => z (i+1)*(w (i+1)-w i)),right,zero_mul,add_zero] at tel
  linarith

/-- After substituting the exact mean difference `(z(i+1)-z i)/d i`
in the adjacent-stencil pairing, a second summation by parts moves the
derivative onto the joint later-row/earlier-probe multiplier. Only the
endpoint traces of the primitive difference and of `q` are used. For two
distinct parameters the scaled primitive is the difference of their
`κ*(mean primitive − x)` and the external prefactor here uses `κ=1`. -/
theorem paired_primitive_defect (n : ℕ) (s κ : ℝ) (a z d v : ℕ → ℝ)
    (a0 : a 0 = 0) (aN : a (n+1) = 0) (z0 : z 0 = 0) (zN : z (n+1) = 0) :
    let cell := fun i => ((z (i+1)-z i)/d i) * (v (i+1)-v i) / d i;
    -(s*κ) * (∑ i ∈ Finset.range n, a (i+1)*(cell i+cell (i+1))) =
      (s*κ) * ∑ i ∈ Finset.range n, z (i+1)*(edgeWeight a d v (i+1)-edgeWeight a d v i) := by
  dsimp only
  rw [collect_faces n a _ a0 aN]
  have regroup (i : ℕ) :
      (a i+a (i+1))*((z (i+1)-z i)/d i * (v (i+1)-v i)/d i) =
      (z (i+1)-z i)*edgeWeight a d v i := by unfold edgeWeight; ring
  simp only [regroup,pinned_parts n z _ z0 zN,neg_mul_neg]

theorem paired_variation_bound (n : ℕ) (s κ : ℝ) (a z d v : ℕ → ℝ) {budget : ℝ}
    (step : 0 ≤ s*κ) (amp : ∀ i < n, |z (i+1)| ≤ budget) :
    |(s*κ) * ∑ i ∈ Finset.range n, z (i+1)*(edgeWeight a d v (i+1)-edgeWeight a d v i)| ≤
      (s*κ) * budget * ∑ i ∈ Finset.range n, |edgeWeight a d v (i+1)-edgeWeight a d v i| := by
  rw [abs_mul,abs_of_nonneg step,mul_assoc (s*κ) budget]
  apply mul_le_mul_of_nonneg_left _ step
  apply le_trans (Finset.abs_sum_le_sum_abs ..)
  rw [Finset.mul_sum]
  apply Finset.sum_le_sum
  intro i hi
  rw [abs_mul]
  exact mul_le_mul_of_nonneg_right (amp i (Finset.mem_range.mp hi)) (abs_nonneg _)

/-! ### Moving-scale control with imposed conservative face forcing

The following control uses a flat reference and prescribes the face word.
It tests which estimates follow from its size. The benchmark also fixes the
physical reference and the ties-to-even branch law.
-/

namespace Control

/-- Difference of the quadratic numerical flux from the flat reference,
including the same discrete viscosity. -/
def flatFlux (κ x a eL eR : ℝ) :=
  κ * q x * ((a * eL) ^ 2 + (a * eR) ^ 2) / 2 - κ * a * (eR - eL) / 4

/-- Incoming primitive template with next amplitude `a+h`. The current
outgoing template comes from the full interpolation on the other mesh. -/
def requiredFace (κ x h a outgoing exact eL eR : ℝ) :=
  a * (outgoing - exact) / h - exact - flatFlux κ x a eL eR

theorem track_exact {h : ℝ} (nonzero : h ≠ 0) (κ x a outgoing exact eL eR : ℝ) :
    a * outgoing - h * (flatFlux κ x a eL eR + requiredFace κ x h a outgoing exact eL eR) =
    (a+h) * exact := by
  unfold requiredFace
  field_simp
  ring

theorem face_cap {κ x h a outgoing exact eL eR : ℝ} (hh : 0 < h)
    (lam : 0 ≤ κ) (cap : κ ≤ 1/20) (lo : 0 ≤ x) (hi : x ≤ 1) (amp : 0 ≤ a) (ampCap : a ≤ 1)
    (height : |exact| ≤ h / 256) (remap : |outgoing - exact| ≤ h^2 / 64)
    (slopeL : eL^2 ≤ h/256) (slopeR : eR^2 ≤ h/256) (jump : |eR-eL| ≤ 11*h/64) :
    |requiredFace κ x h a outgoing exact eL eR| ≤ h/6 := by
  have qB := q_bound lo hi
  have prod (e : ℝ) (bound : e^2 ≤ h/256) : (a*e)^2 ≤ h/256 := by
    rw [mul_pow]
    have sq : a^2 ≤ 1 := by nlinarith [mul_nonneg amp (sub_nonneg.mpr ampCap)]
    exact (mul_le_mul_of_nonneg_right sq (sq_nonneg e)).trans (by simpa using bound)
  have nonlinear : 0 ≤ κ * q x * ((a*eL)^2 + (a*eR)^2) / 2 := by positivity [qB.1]
  have nonlinearCap : κ * q x * ((a*eL)^2 + (a*eR)^2) / 2 ≤ (1/20)*(1/8)*(h/256+h/256)/2 := by
    have qnn := qB.1
    have qmax := qB.2
    gcongr <;> first | exact prod _ slopeL | exact prod _ slopeR
  have diff : |κ*a*(eR-eL)/4| ≤ (1/20)*1*(11*h/64)/4 := by
    rw [abs_div,abs_mul,abs_mul,abs_of_nonneg lam,abs_of_nonneg amp,abs_of_pos (by norm_num : (0:ℝ)<4)]
    gcongr
  have interpol : |a*(outgoing-exact)/h| ≤ h/64 := by
    rw [abs_div,abs_mul,abs_of_nonneg amp,abs_of_pos hh]
    apply (div_le_iff₀ hh).mpr
    nlinarith [mul_le_mul_of_nonneg_right ampCap (abs_nonneg (outgoing-exact))]
  unfold requiredFace flatFlux
  have source := abs_sub (κ*q x*((a*eL)^2+(a*eR)^2)/2) (κ*a*(eR-eL)/4)
  have first := abs_sub (a*(outgoing-exact)/h) exact
  have total := abs_sub (a*(outgoing-exact)/h-exact)
    (κ*q x*((a*eL)^2+(a*eR)^2)/2 - κ*a*(eR-eL)/4)
  rw [abs_of_nonneg nonlinear] at source
  linarith

/-- One period of a continuously differentiable piecewise quadratic,
with triangular derivative. In the control its argument is the fractional
part of `M*x`, mesh width is `1/M²`, and primitive amplitude is `h/64`. -/
def wave (t : ℝ) :=
  if t ≤ 1/4 then 2*t^2 else if t ≤ 3/4 then -2*t^2+2*t-1/4 else 2*(t-1)^2

/-- Ordinary B row in phase coordinates, with `u=1/M` the phase step. -/
def afterB (u t : ℝ) := (wave (t-2*u/3) + 2*wave (t+u/3))/3

def slopeB (u t : ℝ) := afterB u (t+u) - afterB u t

theorem moving_separation {u : ℝ} (pos : 0 < u) (small : u ≤ 1/16) :
    slopeB u (1/8) - slopeB u (7/8) = u := by
  have low (t : ℝ) (ht : t+u/3 ≤ 1/4) :
      afterB u t = (2*(t-2*u/3)^2 + 2*(2*(t+u/3)^2))/3 := by
    simp only [afterB,wave,if_pos ht,if_pos (show t-2*u/3 ≤ 1/4 by linarith)]
  have high (t : ℝ) (ht : 3/4 < t-2*u/3) :
      afterB u t = (2*(t-2*u/3-1)^2 + 2*(2*(t+u/3-1)^2))/3 := by
    have a : ¬ t-2*u/3 ≤ 1/4 := by linarith
    have b : ¬ t+u/3 ≤ 1/4 := by linarith
    have c : ¬ t+u/3 ≤ 3/4 := by linarith
    simp only [afterB,wave,if_neg a,if_neg b,if_neg c,if_neg (not_le.mpr ht)]
  unfold slopeB
  rw [low _ (by linarith), low _ (by linarith), high _ (by linarith), high _ (by linarith)]
  ring

def shiftedSample (m i : ℕ) : ℝ :=
  if i = 0 ∨ i = m*m then 0 else wave (((i%m : ℕ) : ℝ) / m + (1 / (m:ℝ))/3)

/-- Full B map with both pinned endpoints and its exceptional first row. -/
def remapped (m i : ℕ) : ℝ :=
  if i = 0 ∨ i = m*m then shiftedSample m i else
  if i = 1 then (shiftedSample m 0 + 3*shiftedSample m 1)/4
  else (shiftedSample m (i-1) + 2*shiftedSample m i)/3

def measuredSlope (m : ℕ) (gain : ℝ) (i : ℕ) := gain * (remapped m (i+1) - remapped m i)

private theorem tile_lt {m k j : ℕ} (hk : k < m) (hj : j < m) : k*m+j < m*m := by
  have h := Nat.mul_le_mul_right m (Nat.succ_le_of_lt hk)
  rw [Nat.succ_mul] at h
  omega

private theorem sample_in_tile {m k j : ℕ} (hk : k < m) (hj : j < m) (pos : 0 < j) :
    shiftedSample m (k*m+j) = wave ((j:ℝ)/m+(1/(m:ℝ))/3) := by
  have interior := tile_lt hk hj
  simp only [shiftedSample,if_neg (show ¬ (k*m+j=0 ∨ k*m+j=m*m) by omega),
    Nat.mul_add_mod_self_right,Nat.mod_eq_of_lt hj]

private theorem remapped_in_tile {m k j : ℕ} (hk : k < m) (hj : j < m) (pos : 2 ≤ j) :
    remapped m (k*m+j) = afterB (1/(m:ℝ)) ((j:ℝ)/m) := by
  have interior := tile_lt hk hj
  simp only [remapped,show ¬ (k*m+j = 0 ∨ k*m+j = m*m) by omega,if_false,
    show k*m+j ≠ 1 by omega,show k*m+j-1=k*m+(j-1) by omega]
  rw [sample_in_tile hk (show j-1<m by omega) (by omega),sample_in_tile hk hj (by omega)]
  unfold afterB
  rw [Nat.cast_sub (show 1≤j by omega),Nat.cast_one]
  rw [show ((j:ℝ)-1)/(m:ℝ) + (1/(m:ℝ))/3 = (j:ℝ)/m-2*(1/(m:ℝ))/3 by ring]

private theorem slope_in_tile {m k j : ℕ} (gain : ℝ) (hk : k < m) (hj : j+1 < m) (pos : 2 ≤ j) :
    measuredSlope m gain (k*m+j) = gain * slopeB (1/(m:ℝ)) ((j:ℝ)/m) := by
  unfold measuredSlope slopeB
  rw [Nat.add_assoc,remapped_in_tile hk hj (by omega),remapped_in_tile hk (by omega) pos]
  push_cast
  ring_nf

def variation (e : ℕ → ℝ) (l r : ℕ) := ∑ i ∈ Finset.Ico l r, |e (i+1)-e i|

private theorem increment_le_variation (e : ℕ → ℝ) {l a b r : ℕ} (la : l ≤ a) (ab : a ≤ b) (br : b ≤ r) :
    e a - e b ≤ variation e l r := by
  calc
    _ ≤ |e b-e a| := by rw [abs_sub_comm]; exact le_abs_self _
    _ = |∑ i ∈ Finset.Ico a b, (e (i+1)-e i)| := by rw [Finset.sum_Ico_sub e ab]
    _ ≤ ∑ i ∈ Finset.Ico a b, |e (i+1)-e i| := Finset.abs_sum_le_sum_abs ..
    _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg (Finset.Ico_subset_Ico la br) (fun _ _ _ => abs_nonneg _)

/-- For every `M=8k≥16`, at width `N=M²`, the full B-remapped primitive
has slope variation at least its gain. This tests the actual exceptional B
row and pinning while the lower bound uses only two interior cells of each
period. A gain `(j h)/64` at each even window start in the bracket stays
bounded below by `1/256`. The imposed feedback does not assert a rounded branch. -/
theorem persistent_B_variation (k : ℕ) (hk : 2 ≤ k) (gain : ℝ) :
    gain ≤ variation (measuredSlope (8*k) gain) 0 ((8*k)*(8*k)-1) := by
  let m := 8*k
  have positive : 0 < (m:ℝ) := by dsimp [m]; positivity
  have realK : 2 ≤ (k:ℝ) := by exact_mod_cast hk
  have scale : 1/(m:ℝ) ≤ 1/16 := by
    apply (div_le_iff₀ positive).mpr
    dsimp [m]; push_cast; linarith
  have pair (i : ℕ) (hi : i < m) :
      measuredSlope m gain (i*m+k) - measuredSlope m gain (i*m+7*k) = gain * (1/(m:ℝ)) := by
    have first : k+1 < m := by dsimp [m]; omega
    have second : 7*k+1 < m := by dsimp [m]; omega
    rw [slope_in_tile gain hi first hk,slope_in_tile gain hi second (by omega)]
    have pk : 0 < (k:ℝ) := by positivity
    have early : (k:ℝ)/(m:ℝ) = 1/8 := by dsimp [m]; push_cast; field_simp
    have late : ((7*k:ℕ):ℝ)/(m:ℝ) = 7/8 := by dsimp [m]; push_cast; field_simp
    rw [early,late,← mul_sub,moving_separation (one_div_pos.mpr positive) scale]
  have blocks (count : ℕ) (cut : count ≤ m) :
      (count:ℝ) * (gain * (1/(m:ℝ))) ≤ variation (measuredSlope m gain) 0 (count*m-1) := by
    induction count with
    | zero => simp [variation]
    | succ i ih =>
      have hi : i < m := by omega
      have previous := ih hi.le
      have lower : i*m-1 ≤ i*m+k := by omega
      have middle : i*m+k ≤ i*m+7*k := by omega
      have upper : i*m+7*k ≤ (i+1)*m-1 := by
        rw [Nat.add_mul i 1 m,one_mul]
        change i*m+7*k ≤ i*m+8*k-1
        omega
      have add := increment_le_variation (measuredSlope m gain) lower middle upper
      rw [pair i hi] at add
      have joins := Finset.sum_Ico_consecutive (fun j => |measuredSlope m gain (j+1)-measuredSlope m gain j|)
        (Nat.zero_le (i*m-1)) (lower.trans (middle.trans upper))
      unfold variation at previous add ⊢
      rw [← joins,Nat.cast_succ,add_mul,one_mul]
      exact add_le_add previous add
  have total := blocks m le_rfl
  have cancel : (m:ℝ) * (gain * (1/(m:ℝ))) = gain := by field_simp
  rwa [cancel] at total

/-- On `N=(8k)²` the even window starts in `[N/4,5N/8)` are exactly
`16k²+2t` for `t<12k²`. Their contribution already has a positive bound
independent of width, with the imposed amplitude ramp from zero. -/
theorem bracket_variation_lower (k : ℕ) (hk : 2 ≤ k) :
    let m := 8*k
    let h : ℝ := 1 / (64*(k:ℝ)^2)
    let gain := fun t : ℕ => ((16*k*k + 2*t : ℕ) : ℝ) * h / 64
    3/4096 ≤ h * ∑ t ∈ Finset.range (12*k*k),
      variation (measuredSlope m (gain t)) 0 (m*m-1) := by
  dsimp only
  have pos : 0 < (k:ℝ) := by positivity
  have gainLower (t : ℕ) :
      1 / 256 ≤ ((16*k*k + 2*t : ℕ) : ℝ) * (1/(64*(k:ℝ)^2))/64 := by
    push_cast
    field_simp
    nlinarith [Nat.cast_nonneg (α := ℝ) t]
  calc
    (3/4096 : ℝ) = (1/(64*(k:ℝ)^2)) * ∑ _t ∈ Finset.range (12*k*k), (1/256 : ℝ) := by
      simp only [Finset.sum_const,Finset.card_range,nsmul_eq_mul,Nat.cast_mul,Nat.cast_ofNat]
      field_simp
      ring
    _ ≤ _ := by
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      exact Finset.sum_le_sum fun t _ => (gainLower t).trans (persistent_B_variation k hk _)

end Control

end
end Navier.FrozenAnchorSpan.Reached

import Mhd.Bridges.RankOneKypMomentChecker

/-! Compile dual rows by looking up the support of each pencil coefficient.
The two factor orders are combined only after contraction, preserving the orientation
of the mixed tensor. -/

namespace Mhd.RankOneKypMomentCover.Sparse

open RankOneKypMomentRigidity Moments Bernstein
open Mhd.Certificates.PositiveDefinite

/-- Pencil row, column and signed coefficient, for a fixed factor and coordinate. -/
private abbrev Entry := Fin 3 × Fin 3 × ℤ

/-- For each factor and coordinate there are at most three contributing matrix slots. -/
private def slots (a : Dual.PencilId) (k : Fin 4) (x : Fin 8) : List Entry :=
  let r : Fin 4 := match a with
    | .lower14 | .lower23 => 0
    | .upper14 | .upper23 => 1
  let left := match a with
    | .lower14 | .upper14 => true
    | .lower23 | .upper23 => false
  match x.val with
  | 0 => if k = 0 then [(0,0,-5), (1,1,7)] else if k = 3 then [(2,2,5)] else []
  | 2 => if k = 0 then [(1,2,-5), (2,1,-5)] else []
  | 3 =>
    (if k = r then (if left then [(0,0,20)] else [(1,1,-20)]) else []) ++
      (if k = (if left then 0 else 2) then [(0,2,5), (2,0,5)] else [])
  | 4 => if k = r then [(0,0,if left then -20 else 20)] else []
  | 5 => if k = r then [(1,1,if left then -20 else 20)] else []
  | 6 => if left && k == r then [(0,1,10), (1,0,10)] else []
  | 7 => if !left && k == r then [(0,1,10), (1,0,10)] else []
  | _ => []

private def dot (f : Fin 3 → Fin 3 → ℤ) : List Entry → ℤ
  | [] => 0
  | (i,j,c) :: tail => c * f i j + dot f tail

/-- Row-major tensor indices couple the two first slots and the two second slots. -/
private def pair (a b : Dual.PencilId) (v : Fin 3 × Fin 3 → ℤ) : Form :=
  fun k l x y =>
    dot (fun i h => dot (fun j m => v (i,j) * v (h,m)) (slots b l y)) (slots a k x)

private def withY (a : Dual.PencilId) (v : Fin 3 → ℤ) : Form :=
  fun k l x y => if k = 0 ∧ x = 2 then 5 * dot (fun i j => v i * v j) (slots a l y) else 0

private def symm (A : Form) : Form := fun k l x y => A k l x y + A k l y x

private def form : Contraction → Form
  | .minusG₁ => Contraction.minusG₁.form
  | .g₂ => Contraction.g₂.form
  | .self a v => symm (pair a a v)
  | .mixed v => symm (pair .lower14 .lower23 v)
  | .y a v => symm (withY a v)

private def total : List Row → Form
  | [] => 0
  | r :: rs => fun k l x y => r.weight * form r.direction k l x y + total rs k l x y

private def norm : Form :=
  fun k l x y => if k = 0 ∧ l = 0 ∧ x = y then 2 else 0

private def collect (A : Form) : Form :=
  (fun k l => if k ≤ l then A k l else 0) + (fun k l => if k < l then A l k else 0)

/-- Upper triangular in the factors, symmetric in the coordinates. -/
def shifted (rows : List Row) (margin : ℕ) : Form :=
  collect ((-(25 * margin) : ℤ) • norm - total rows)

private def coeffAt (s : List Entry) (i j : Fin 3) :=
  dot (fun h m => if h = i ∧ m = j then 1 else 0) s

private theorem dot_repr (s : List Entry) (f : Fin 3 → Fin 3 → ℤ) :
    dot f s = ∑ i, ∑ j, coeffAt s i j * f i j := by
  unfold coeffAt
  induction s with
  | nil => simp [dot]
  | cons z tail ih =>
    obtain ⟨i,j,c⟩ := z
    simp only [dot, add_mul, Finset.sum_add_distrib, ih, ite_and, mul_ite, ite_mul]
    simp

/-- Check the finite templates independently of all directions and weights. -/
private theorem coeffAt_slots (a : Dual.PencilId) :
    ∀ k x i j, coeffAt (slots a k x) i j = Contraction.pencil a i j k x := by
  cases a <;> decide +kernel

private theorem pair_eq (a b : Dual.PencilId) (v : Fin 3 × Fin 3 → ℤ) :
    symm (pair a b v) = Contraction.pair a b v := by
  funext k l x y
  simp only [symm, pair, dot_repr, coeffAt_slots, Finset.mul_sum, Contraction.pair,
    Contraction.contract, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, product,
    Fintype.sum_prod_type, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun h _ =>
    Finset.sum_congr rfl fun m _ => ?_
  ring

private theorem withY_eq (a : Dual.PencilId) (v : Fin 3 → ℤ) :
    symm (withY a v) = (Contraction.y a v).form := by
  funext k l x y
  simp only [symm, withY, dot_repr, coeffAt_slots, Contraction.form, Contraction.contract,
    Finset.sum_apply, Pi.smul_apply, smul_eq_mul, product, atom]
  by_cases hk : k = 0 <;> by_cases hx : x = 2 <;> by_cases hy : y = 2 <;>
    simp [hk, hx, hy, Finset.mul_sum, ← Finset.sum_add_distrib] <;>
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_ <;> ring

private theorem form_eq (c : Contraction) : form c = c.form := by
  cases c with
  | minusG₁ | g₂ => rfl
  | self a v => exact pair_eq a a v
  | mixed v => exact pair_eq .lower14 .lower23 v
  | y a v => exact withY_eq a v

private theorem total_eq (rows : List Row) :
    total rows =
      ∑ i : Fin rows.length, ((rows.get i).weight : ℤ) • (rows.get i).direction.form := by
  induction rows with
  | nil => simp [total]
  | cons r rows ih =>
    change total (r :: rows) = ∑ i : Fin (rows.length + 1),
      (((r :: rows).get i).weight : ℤ) • ((r :: rows).get i).direction.form
    rw [Fin.sum_univ_succ]
    funext k l x y
    rw [total, ih, form_eq]
    rfl

private theorem norm_eq : norm = ∑ i : Fin 8, product (atom 0 i) (atom 0 i) := by
  funext k l x y
  by_cases hk : k = 0 <;> by_cases hl : l = 0 <;>
    simp [norm, atom, product, Finset.sum_apply, hk, hl, mul_ite,
      Finset.sum_add_distrib, eq_comm]
  split <;> norm_num

private theorem collect_eval (A : Form) (ρ t : ℝ) (x : Fin 8 → ℝ) :
    eval (collect A) ρ t x = eval A ρ t x := by
  rw [collect, eval_add, eval, eval, eval]
  conv_lhs => rhs; rw [Finset.sum_comm]
  simp only [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun l _ => ?_
  rcases le_or_gt k l with h | h
  · simp [h, not_lt.mpr h, quad]
  · simp [h, not_le.mpr h, quad, mul_comm]

/-- Collecting the two factor orders preserves evaluation at every coordinate vector. -/
theorem shifted_eval (rows : List Row) (margin : ℕ) (ρ t : ℝ) (x : Fin 8 → ℝ) :
    eval (shifted rows margin) ρ t x = eval (Replay.shifted rows margin) ρ t x := by
  rw [shifted, collect_eval, norm_eq, total_eq]
  rfl

/-- The coordinate upper triangle suffices because the quadratic evaluator reads
each entry at the sorted coordinate pair. All ordered factor pairs are checked. -/
theorem shifted_upper_eval (rows : List Row) (margin : ℕ) (A : Form)
    (h : ∀ k l i j, i ≤ j → shifted rows margin k l i j = A k l i j)
    (ρ t : ℝ) (x : Fin 8 → ℝ) :
    eval A ρ t x = eval (Replay.shifted rows margin) ρ t x := by
  rw [← shifted_eval]
  simp only [eval, quad, h _ _ _ _ min_le_max]

end Mhd.RankOneKypMomentCover.Sparse

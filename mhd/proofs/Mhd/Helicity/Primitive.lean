import Mhd.Helicity.Periodic

/-! A periodic line integral with two seam corrections.
    Coordinates are cyclically permuted so the long direction comes first. -/

namespace Mhd.PeriodicHelicity

open Finset
set_option autoImplicit false

variable {n m l : ℕ} [NeZero n] [NeZero m] [NeZero l]

def next (i : Fin n) : Fin n :=
  if h : i.val + 1 < n then ⟨i.val + 1,h⟩ else 0

def cut (i : Fin n) : ℤ := if i.val + 1 < n then 0 else 1

def partialSum (f : Fin n → ℤ) (i : Fin n) : ℤ :=
  ∑ j ∈ univ.filter (fun j : Fin n => j.val < i.val), f j

theorem jump (f : Fin n → ℤ) (i : Fin n) :
    partialSum f (next i) - partialSum f i = f i - cut i * ∑ j, f j := by
  by_cases h : i.val + 1 < n
  · have ins : univ.filter (fun j : Fin n => j.val < i.val + 1) =
        insert i (univ.filter fun j : Fin n => j.val < i.val) := by
      ext j
      simp only [mem_filter, mem_univ, true_and, mem_insert, Fin.ext_iff]
      omega
    simp only [partialSum, next, dif_pos h, cut, if_pos h, ins, zero_mul]
    rw [sum_insert (by simp)]
    ring
  · have ins : (univ : Finset (Fin n)) =
        insert i (univ.filter fun j : Fin n => j.val < i.val) := by
      ext j
      simp only [mem_filter, mem_univ, true_and, mem_insert, Fin.ext_iff]
      exact iff_of_true trivial (by omega)
    have total : ∑ j, f j = f i + partialSum f i := by
      conv => lhs; rw [ins, sum_insert (by simp)]
      rfl
    rw [total, next, dif_neg h, cut, if_neg h]
    have zero : partialSum f 0 = 0 := by simp [partialSum]
    rw [zero]
    ring

theorem cycle (f : Fin n → ℤ) : (∑ i, (f (next i) - f i)) = 0 := by
  have inj : Function.Injective (@next n _) := by
    intro i j h
    unfold next at h
    split_ifs at h <;> simp only [Fin.ext_iff, Fin.val_zero] at * <;> omega
  let e := Equiv.ofBijective _ (Finite.injective_iff_bijective.mp inj)
  rw [sum_sub_distrib, show ∑ i, f (next i) = ∑ i, f i from e.sum_comp f, sub_self]

theorem telescope (f : Fin n → ℤ) (i : Fin n) :
    partialSum (fun j => f (next j) - f j) i = f i - f 0 := by
  obtain ⟨k,h⟩ := i
  induction k with
  | zero => simp [partialSum]
  | succ k ih =>
    let j : Fin n := ⟨k, by omega⟩
    have hl : j.val + 1 < n := h
    have inc := jump (fun t => f (next t) - f t) j
    have hj : next j = ⟨k+1,h⟩ := dif_pos hl
    rw [hj, cut, if_pos hl, zero_mul, sub_zero] at inc
    have hi : partialSum (fun t => f (next t) - f t) j = f j - f 0 := ih j.isLt
    omega

abbrev Field (n m l : ℕ) := Fin n → Fin m → Fin l → ℤ

def Solenoidal (x y z : Field n m l) : Prop :=
  ∀ i j k, x (next i) j k - x i j k + (y i (next j) k - y i j k) +
    (z i j (next k) - z i j k) = 0

def Centered (x : Field n m l) : Prop := (∑ i, ∑ j, ∑ k, x i j k) = 0

theorem plane_zero (x y z : Field n m l) (hd : Solenoidal x y z)
    (hx : Centered x) (i : Fin n) : (∑ j, ∑ k, x i j k) = 0 := by
  let plane (r : Fin n) := ∑ j, ∑ k, x r j k
  have equal (r : Fin n) : plane (next r) - plane r = 0 := by
    have hy : (∑ j, ∑ k, (y r (next j) k - y r j k)) = 0 := by
      rw [sum_comm]
      exact sum_eq_zero fun k _ => cycle (fun j => y r j k)
    have hz : (∑ j, ∑ k, (z r j (next k) - z r j k)) = 0 :=
      sum_eq_zero fun j _ => cycle (z r j)
    have sum : (∑ j, ∑ k, (x (next r) j k - x r j k + (y r (next j) k - y r j k) +
        (z r j (next k) - z r j k))) = 0 :=
      sum_eq_zero fun j _ => sum_eq_zero fun k _ => hd r j k
    simp only [sum_add_distrib, hy, hz, add_zero] at sum
    simpa only [plane, sum_sub_distrib] using sum
  have constant (r : Fin n) : plane r = plane 0 := by
    have hr := telescope plane r
    simpa [partialSum, equal, sub_eq_zero] using hr.symm
  have zero : ∑ r, plane r = 0 := hx
  simp only [constant, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul] at zero
  change plane i = 0
  rw [constant]
  exact (mul_eq_zero.mp zero).resolve_left (by exact_mod_cast NeZero.ne n)

def line (x : Field n m l) (j : Fin m) (k : Fin l) : ℤ := ∑ i, x i j k

theorem transverse (x y z : Field n m l) (hd : Solenoidal x y z)
    (j : Fin m) (k : Fin l) :
    line y (next j) k - line y j k + (line z j (next k) - line z j k) = 0 := by
  have sum : (∑ i, (x (next i) j k - x i j k + (y i (next j) k - y i j k) +
      (z i j (next k) - z i j k))) = 0 := sum_eq_zero fun i _ => hd i j k
  simp only [sum_add_distrib] at sum
  rw [cycle (fun i => x i j k), zero_add] at sum
  simpa only [line, sum_sub_distrib] using sum

def turn (x : Field n m l) : Field m l n := fun j k i => x i j k

theorem Solenoidal.turn {x y z : Field n m l} (hd : Solenoidal x y z) :
    Solenoidal (turn y) (turn z) (turn x) := by
  intro j k i
  unfold Mhd.PeriodicHelicity.turn
  have := hd i j k
  omega

omit [NeZero n] [NeZero m] [NeZero l] in
theorem Centered.turn {x : Field n m l} (hx : Centered x) : Centered (turn x) := by
  unfold Centered Mhd.PeriodicHelicity.turn
  calc
    _ = ∑ j, ∑ i, ∑ k, x i j k := sum_congr rfl fun _ _ => sum_comm
    _ = 0 := sum_comm.trans hx

/-- The edge at the final x-cut absorbs the net transverse fluxes of the
    whole line. It is a two-dimensional primitive on the yz torus. -/
def boundary (y z : Field n m l) (j : Fin m) (k : Fin l) : ℤ :=
  partialSum (line y 0) k - partialSum (fun r => line z r k) j

theorem boundary_jump (x y z : Field n m l) (hd : Solenoidal x y z)
    (hy : Centered y) (hz : Centered z) (j : Fin m) (k : Fin l) :
    boundary y z (next j) k - boundary y z j k = -line z j k ∧
    boundary y z j (next k) - boundary y z j k = line y j k := by
  have zeroY : ∑ t, line y 0 t = 0 := plane_zero _ _ _ hd.turn hy.turn 0
  have zeroZ : ∑ r, line z r k = 0 := by
    unfold line
    rw [sum_comm]
    exact plane_zero _ _ _ hd.turn.turn hz.turn.turn k
  have sy := jump (line y 0) k
  have sz := jump (fun r => line z r k) j
  rw [zeroY, mul_zero, sub_zero] at sy
  rw [zeroZ, mul_zero, sub_zero] at sz
  have transport : partialSum (fun r => line z r (next k)) j -
      partialSum (fun r => line z r k) j = -(line y j k - line y 0 k) := by
    rw [← telescope (fun r => line y r k) j]
    unfold partialSum
    rw [← sum_sub_distrib, ← sum_neg_distrib]
    refine sum_congr rfl fun r _ => ?_
    have := transverse x y z hd r k
    omega
  unfold boundary
  constructor <;> omega

/-- Edge integrals at the lower vertex (i,j,k). -/
def potential (x y z : Field n m l) (i : Fin n) (j : Fin m) (k : Fin l) : ℤ × ℤ × ℤ :=
  (cut i * boundary y z j k,
   partialSum (fun r => z r j k) i -
      cut j * partialSum (fun t => ∑ r, x 0 r t) k,
   partialSum (fun r => x 0 r k) j - partialSum (fun r => y r j k) i)

/-- The reconstructed transverse components agree even on the last x-edge. -/
theorem recovered_transverse (x y z : Field n m l) (hd : Solenoidal x y z)
    (hy : Centered y) (hz : Centered z) (i : Fin n) (j : Fin m) (k : Fin l) :
    let a := potential x y z
    (a i j (next k)).1 - (a i j k).1 - ((a (next i) j k).2.2 - (a i j k).2.2) = y i j k ∧
    (a (next i) j k).2.1 - (a i j k).2.1 - ((a i (next j) k).1 - (a i j k).1) = z i j k := by
  obtain ⟨bz, by'⟩ := boundary_jump x y z hd hy hz j k
  have sy := jump (fun r => y r j k) i
  have sz := jump (fun r => z r j k) i
  unfold line at bz by'
  dsimp only [potential]
  constructor
  · rw [← mul_sub, by']
    omega
  · rw [← mul_sub, bz, mul_neg]
    omega

theorem recovered_longitudinal (x y z : Field n m l) (hd : Solenoidal x y z)
    (hx : Centered x) (i : Fin n) (j : Fin m) (k : Fin l) :
    let a := potential x y z
    (a i (next j) k).2.2 - (a i j k).2.2 - ((a i j (next k)).2.1 - (a i j k).2.1) =
      x i j k := by
  have zeroX : (∑ t, ∑ r, x 0 r t) = 0 := sum_comm.trans (plane_zero x y z hd hx 0)
  have sx := jump (fun t => ∑ r, x 0 r t) k
  rw [zeroX, mul_zero, sub_zero] at sx
  have sy := jump (fun r => x 0 r k) j
  have along :
      (partialSum (fun r => y r (next j) k) i - partialSum (fun r => y r j k) i) +
      (partialSum (fun r => z r j (next k)) i - partialSum (fun r => z r j k) i) =
      -(x i j k - x 0 j k) := by
    rw [← telescope (fun r => x r j k) i]
    unfold partialSum
    rw [← sum_sub_distrib, ← sum_sub_distrib, ← sum_add_distrib, ← sum_neg_distrib]
    refine sum_congr rfl fun r _ => ?_
    have := hd r j k
    omega
  have scaled := congrArg (fun t => cut j * t) sx
  rw [mul_sub] at scaled
  dsimp only [potential]
  omega

def center (x : Field n m l) : Field n m l :=
  fun i j k => (n : ℤ) * m * l * x i j k - ∑ a, ∑ b, ∑ c, x a b c

omit [NeZero n] [NeZero m] [NeZero l] in
theorem centered (x : Field n m l) : Centered (center x) := by
  simp only [Centered, center, sum_sub_distrib, ← mul_sum, sum_const, card_univ,
    Fintype.card_fin, nsmul_eq_mul]
  ring

theorem centered_closed (x y z : Field n m l) (hd : Solenoidal x y z) :
    Solenoidal (center x) (center y) (center z) := by
  intro i j k
  simp only [center, sub_sub_sub_cancel_right, ← mul_sub, ← mul_add, hd i j k, mul_zero]

def edges (a : Fin n → Fin m → Fin l → ℤ × ℤ × ℤ)
    (i : Fin n) (j : Fin m) (k : Fin l) : E × E × E :=
  let u := next i
  let v := next j
  let w := next k
  (⟨(a i j k).1, (a i v k).1, (a i j w).1, (a i v w).1⟩,
   ⟨(a i j k).2.1, (a i j w).2.1, (a u j k).2.1, (a u j w).2.1⟩,
   ⟨(a i j k).2.2, (a u j k).2.2, (a i v k).2.2, (a u v k).2.2⟩)

open Aeneas.Std Result Mhd.Generated.PeriodicHelicity

/-- For solenoidal fields the periodic primitive reconstructs every centered
    face exactly. Centered numerators use the grid size as a denominator. -/
theorem reconstruction (x y z : Field n m l) (hd : Solenoidal x y z)
    (i : Fin n) (j : Fin m) (k : Fin l) :
    let e := edges (potential (center x) (center y) (center z)) i j k
    ∃ a b c : F, curl integer e.2.1 e.2.2 = ok a ∧ curl integer e.2.2 e.1 = ok b ∧
      curl integer e.1 e.2.1 = ok c ∧ a.lower = center x i j k ∧
      b.lower = center y i j k ∧ c.lower = center z i j k := by
  have hc := centered_closed x y z hd
  have hx := recovered_longitudinal _ _ _ hc (centered x) i j k
  have hyz := recovered_transverse _ _ _ hc (centered y) (centered z) i j k
  intro e
  exact ⟨_, _, _, curl_spec _ _, curl_spec _ _, curl_spec _ _, hx, hyz⟩

end Mhd.PeriodicHelicity

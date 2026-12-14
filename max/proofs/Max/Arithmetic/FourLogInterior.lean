import Max.Arithmetic.FourLogWordMinimum

/-!
. With positive weights and a word-sized product, a local minimum
off the coordinate crossings extends to both neighboring shifts.

Scale the columns by their exponents. On each row the absolute values
then have equal increments, and their sum dominates three times the
absolute value of the relation. At a cheaper neighbor each off-diagonal
product is at most half the original height product.
-/

namespace Max.Arithmetic.FourLogSeed

open FourLogProjection FourLogDescent FourLogMinors FourLogProducer FourLogExponentScan
open FourLogShear FourLogPinned FourLogWidth FourLogReplay FourLogWordCuts

set_option autoImplicit false

variable {h : Fin 4 → ℕ} {k j : ℤ} {u v p q c : Vector4} {f : Family}

private lemma away (hk : k ∉ candidates u v) (i : Fin 4) :
    (u i).natAbs ≤ (combine u v k 1 i).natAbs := by
  let w : Fin 4 → ℕ := fun j => if i = j then 1 else 0
  have pick (z : Vector4) : cost w z = (z i).natAbs := by
    fin_cases i <;> simp [w, cost]
  have hm := midpoint (h := w) hk
  simp only [pick, combine, sub_mul, add_mul, one_mul] at hm ⊢
  omega

private lemma pair_le (hh : ∀ i, 0 < h i) (z : Vector4) {i j : Fin 4} (ne : i ≠ j) :
    (z i).natAbs + (z j).natAbs ≤ cost h z := by
  have hi := Nat.le_mul_of_pos_right (z i).natAbs (hh i)
  have hj := Nat.le_mul_of_pos_right (z j).natAbs (hh j)
  have hm := Finset.sum_le_sum_of_subset (f := fun r => (z r).natAbs * h r)
    (show ({i, j} : Finset (Fin 4)) ⊆ Finset.univ by simp)
  apply (Nat.add_le_add hi hj).trans
  simpa [ne, Fin.sum_univ_four, cost, add_assoc] using hm

-- Two distinct nonzero rows each contribute at least the opposite exponent.
private lemma large (hh : ∀ i, 0 < h i) (s : Seed p q c) (w : Vector4) (b : ℕ)
    (lo : ∀ i, b * (c i).natAbs ≤ (w i).natAbs)
    (zero : ∀ i, c i = 0 → (w i).natAbs = b * (s.mate i).natAbs) :
    2 * b ≤ cost h w := by
  have nz : ∃ i j, minor c s.mate i j ≠ 0 := by
    by_contra! all
    have hb := s.basis
    simp [content, all] at hb
  obtain ⟨i, j, hij⟩ := nz
  have ne : i ≠ j := by rintro rfl; simp [minor] at hij
  have row (r) (hr : c r = 0 → s.mate r ≠ 0) : b ≤ (w r).natAbs := by
    by_cases hc : c r = 0
    · rw [zero r hc]
      exact Nat.le_mul_of_pos_right _ (Int.natAbs_pos.mpr (hr hc))
    exact (Nat.le_mul_of_pos_right _ (Int.natAbs_pos.mpr hc)).trans (lo r)
  rw [two_mul]
  exact (Nat.add_le_add (row i (by intro hi hz; simp [minor, hi, hz] at hij))
    (row j (by intro hj hz; simp [minor, hj, hz] at hij))).trans (pair_le hh _ ne)

-- (A + B)^2 ≤ 9AB/2 since neither scaled height exceeds twice the other.
private lemma square_bound {A B C a b : ℕ}
    (ha : A ≤ B + C) (hb : B ≤ A + C) (hc : 3 * C ≤ A + B)
    (hs : 2 * (a + b) ≤ A + B + C) : 2 * a * b ≤ A * B := by
  have ha' : B ≤ 2 * A := by omega
  have hb' : A ≤ 2 * B := by omega
  have hs' : 3 * (a + b) ≤ 2 * (A + B) := by omega
  zify at ha' hb' hs' ⊢
  nlinarith only [mul_nonneg (sub_nonneg.mpr ha') (sub_nonneg.mpr hb'),
    sq_nonneg ((a : ℤ) - b), pow_le_pow_left₀ (by positivity) hs' 2]

private lemma abs_step {a b d : ℤ} (ha : d.natAbs ≤ a.natAbs)
    (hb : d.natAbs ≤ b.natAbs) (hc : (a + b).natAbs ≤ d.natAbs) :
    3 * (a + b).natAbs ≤ a.natAbs + b.natAbs ∧
      (a + d).natAbs + b.natAbs = a.natAbs + (b - d).natAbs := by
  omega

private def lhs (f : Family) (k : ℤ) : Vector4 := fun i => f.x * (f.eval k).u i
private def rhs (f : Family) (k : ℤ) : Vector4 := fun i => f.y * (f.eval k).v i

private lemma cost_lhs (h : Fin 4 → ℕ) (f : Family) (k : ℤ) :
    cost h (lhs f k) = f.x.natAbs * cost h (f.eval k).u := by
  simp only [lhs, cost, Int.natAbs_mul, mul_add, mul_assoc]

private lemma cost_rhs (h : Fin 4 → ℕ) (f : Family) (k : ℤ) :
    cost h (rhs f k) = f.y.natAbs * cost h (f.eval k).v := by
  simp only [rhs, cost, Int.natAbs_mul, mul_add, mul_assoc]

private lemma weighted {a b c : Vector4} (h : Fin 4 → ℕ)
    (he : ∀ i, (a i).natAbs ≤ (b i).natAbs + (c i).natAbs) :
    cost h a ≤ cost h b + cost h c := by
  have hi (i) := Nat.mul_le_mul_right (h i) (he i)
  simp only [add_mul] at hi
  unfold cost
  linarith only [hi 0, hi 1, hi 2, hi 3]

private lemma weighted_step {a b c v w : Vector4} (h : Fin 4 → ℕ)
    (he : ∀ i, 3 * (c i).natAbs ≤ (a i).natAbs + (b i).natAbs ∧
      (v i).natAbs + (b i).natAbs = (a i).natAbs + (w i).natAbs) :
    3 * cost h c ≤ cost h a + cost h b ∧
      cost h v + cost h b = cost h a + cost h w := by
  have hi (i) := Nat.mul_le_mul_right (h i) (he i).1
  have hj (i) := congrArg (· * h i) (he i).2
  simp only [add_mul, mul_assoc] at hi hj
  unfold cost
  constructor
  · linarith only [hi 0, hi 1, hi 2, hi 3]
  · linarith only [hj 0, hj 1, hj 2, hj 3]

private lemma omitted (hk : k ∉ shifts f.a f.b f.u f.v) :
    k ∉ candidates f.u f.a ∧ k ∉ candidates f.v f.b := by
  simp only [shifts, candidates, List.tail_cons, List.mem_cons, List.mem_append, not_or] at hk ⊢
  exact ⟨⟨hk.1, hk.2.1⟩, hk.1, hk.2.2⟩

private lemma abs_delta (x : ℤ) (u v : Vector4) (i : Fin 4) (near : j = k - 1 ∨ j = k + 1) :
    (x * combine u v j 1 i - x * combine u v k 1 i).natAbs = (x * u i).natAbs := by
  have he : x * combine u v j 1 i - x * combine u v k 1 i = (j - k) * (x * u i) := by
    unfold combine
    ring
  rw [he, Int.natAbs_mul, show (j - k).natAbs = 1 by omega, one_mul]

private lemma shift (hk : k ∉ shifts f.a f.b f.u f.v)
    (rel : ∀ m, (f.eval m).relation = c)
    (step : ∀ i, (c i).natAbs ≤ (f.x * f.u i).natAbs)
    (near : j = k - 1 ∨ j = k + 1) (h : Fin 4 → ℕ) :
    3 * cost h c ≤ cost h (lhs f k) + cost h (rhs f k) ∧
      cost h (lhs f j) + cost h (rhs f k) = cost h (lhs f k) + cost h (rhs f j) := by
  obtain ⟨hu, hv⟩ := omitted hk
  apply weighted_step h
  intro i
  have hs (m) : lhs f m i + rhs f m i = c i := congrFun (rel m) i
  let d := lhs f j i - lhs f k i
  have hd : rhs f k i - d = rhs f j i := by
    unfold d
    have := hs k
    have := hs j
    omega
  have he : d.natAbs = (f.x * f.u i).natAbs := abs_delta f.x f.u f.a i near
  have he' : d.natAbs = (f.y * f.v i).natAbs := by
    rw [show d = -(rhs f j i - rhs f k i) by omega, Int.natAbs_neg]
    exact abs_delta f.y f.v f.b i near
  have hh := abs_step (a := lhs f k i) (b := rhs f k i) (d := d)
    (by rw [he, lhs, Int.natAbs_mul, Int.natAbs_mul]; exact Nat.mul_le_mul_left _ (away hu i))
    (by rw [he', rhs, Int.natAbs_mul, Int.natAbs_mul]; exact Nat.mul_le_mul_left _ (away hv i))
    (by rw [hs, he]; exact step i)
  rwa [hs, show lhs f k i + d = lhs f j i by unfold d; omega, hd] at hh

private lemma cross_half (hh : ∀ i, 0 < h i) (rel : ∀ m, (f.eval m).relation = c)
    (hx : 0 < f.x.natAbs) (hy : 0 < f.y.natAbs)
    (hc : 3 * cost h c ≤ cost h (lhs f k) + cost h (rhs f k))
    (hu : cost h (f.eval j).u ≤ cost h (f.eval k).u)
    (hv : cost h (f.eval j).v ≤ cost h (f.eval k).v)
    {i r : Fin 4} (ne : i ≠ r) :
    2 * ((f.eval j).u i * (f.eval j).v r).natAbs ≤ (f.eval k).product h := by
  have hs (m l) : lhs f m l + rhs f m l = c l := congrFun (rel m) l
  have left (m l) : (lhs f m l).natAbs ≤ (rhs f m l).natAbs + (c l).natAbs := by
    have := hs m l
    omega
  have right (m l) : (rhs f m l).natAbs ≤ (lhs f m l).natAbs + (c l).natAbs := by
    have := hs m l
    omega
  have hm : 2 * ((lhs f j i).natAbs + (rhs f j r).natAbs) ≤
      cost h (lhs f k) + cost h (rhs f k) + cost h c := by
    have hl := left j i
    have hr := right j r
    have hl' := pair_le hh (lhs f j) ne
    have hr' := pair_le hh (rhs f j) ne
    have hp := pair_le hh c ne
    have hv' : cost h (rhs f j) ≤ cost h (rhs f k) := by
      rw [cost_rhs, cost_rhs]
      exact Nat.mul_le_mul_left _ hv
    have hu' : cost h (lhs f j) ≤ cost h (lhs f k) := by
      rw [cost_lhs, cost_lhs]
      exact Nat.mul_le_mul_left _ hu
    omega
  have bound := square_bound (weighted h (left k)) (weighted h (right k)) hc hm
  rw [cost_lhs, cost_rhs, lhs, rhs, Int.natAbs_mul, Int.natAbs_mul] at bound
  apply Nat.le_of_mul_le_mul_left _ (Nat.mul_pos hx hy)
  rw [Int.natAbs_mul, Terms.product]
  convert bound using 1 <;> ring

private lemma single_le (hh : ∀ i, 0 < h i) (w : Vector4) (i : Fin 4) :
    (w i).natAbs ≤ cost h w := by
  by_cases hi : i = 0
  · exact (Nat.le_add_right _ _).trans (pair_le hh w (i := i) (j := 1) (by omega))
  exact (Nat.le_add_right _ _).trans (pair_le hh w hi)

private lemma fits_half {z : ℤ} {n : ℕ} (cap : n < 2 ^ 128) (hz : 2 * z.natAbs ≤ n) :
    fits z := by
  unfold fits
  omega

private lemma store_row {x : ℤ} {w : Vector4} {a b : ℕ}
    (hh : ∀ i, 0 < h i) (hx : 0 < x.natAbs)
    (hw : cost h w ≤ a) (hb : 2 * x.natAbs ≤ b) (cap : a * b < 2 ^ 128) (i : Fin 4) :
    fits (w i) ∧ fits (x * w i) := by
  have hmul := Nat.mul_le_mul ((single_le hh w i).trans hw) hb
  have hhalf : 2 * (x * w i).natAbs ≤ a * b := by
    rw [Int.natAbs_mul]
    convert hmul using 1
    ring
  refine ⟨fits_half cap (le_trans ?_ hhalf), fits_half cap hhalf⟩
  rw [Int.natAbs_mul]
  exact Nat.mul_le_mul_left _ (Nat.le_mul_of_pos_left _ hx)

private lemma ready (hh : ∀ i, 0 < h i) (rel : ∀ m, (f.eval m).relation = c)
    (fixed : Fixed f) (hx : 0 < f.x.natAbs) (hy : 0 < f.y.natAbs)
    (lowU : 2 * f.y.natAbs ≤ cost h (f.eval k).u)
    (lowV : 2 * f.x.natAbs ≤ cost h (f.eval k).v)
    (ok : Ready h (f.eval k)) (cap : (f.eval k).product h < 2 ^ 128)
    (hc : 3 * cost h c ≤ cost h (lhs f k) + cost h (rhs f k))
    (hu : cost h (f.eval j).u ≤ cost h (f.eval k).u)
    (hv : cost h (f.eval j).v ≤ cost h (f.eval k).v) :
    Ready h (f.eval j) := by
  have su := store_row hh hx hu lowV cap
  have sv := store_row hh hy hv lowU ((mul_comm _ _).trans_lt cap)
  exact ⟨⟨ok.store.x, ok.store.y, fun i => (su i).1, fun i => (sv i).1⟩,
    ⟨hu.trans_lt ok.safe.first, hv.trans_lt ok.safe.second, fun i => (su i).2, fun i => (sv i).2,
      fun _ _ ne => fits_half cap (cross_half hh rel hx hy hc hu hv ne),
      (fixed_order fixed j).mpr ((fixed_order fixed k).mp ok.safe.det)⟩⟩

private lemma shape (s : Seed p q c) (x y k : ℤ) :
    let f := (s.family x y).orient
    ∀ i, (f.u i).natAbs = f.y.natAbs * (c i).natAbs ∧
      (f.v i).natAbs = f.x.natAbs * (c i).natAbs ∧
      (c i = 0 → ((f.eval k).u i).natAbs = f.y.natAbs * (s.mate i).natAbs ∧
        ((f.eval k).v i).natAbs = f.x.natAbs * (s.mate i).natAbs) := by
  intro f i
  unfold f Family.orient
  split <;> simp [Family.swap, Seed.family, Family.eval, combine, Int.natAbs_mul]
  all_goals intro h; simp [h, Int.natAbs_mul]

/-- Either a ready neighbor strictly improves the product or both neighbors
are ready and cost no more. The relation and exponent cap need no word bounds. -/
theorem Seed.interior (s : Seed p q c) {E : ℕ} {x y k : ℤ} {h : Fin 4 → ℕ}
    (he : Eligible E x y) (hh : ∀ i, 0 < h i) :
    let f := (s.family x y).orient
    let P := fun j => (f.eval j).product h
    let R := fun j => Ready h (f.eval j)
    k ∉ shifts f.a f.b f.u f.v → R k → P k < 2 ^ 128 →
      (R (k - 1) ∧ P (k - 1) < P k) ∨ (R (k + 1) ∧ P (k + 1) < P k) ∨
      (R (k - 1) ∧ P (k - 1) ≤ P k ∧ R (k + 1) ∧ P (k + 1) ≤ P k) := by
  intro f P R hk ok cap
  have cert (m) : Candidate p q c (f.eval m) :=
    (Family.fits_orient (s.family_spec he m)).1
  have rel (m) : (f.eval m).relation = c := (cert m).relation
  have hx : 0 < f.x.natAbs := Int.natAbs_pos.mpr (cert k).first
  have hy : 0 < f.y.natAbs := Int.natAbs_pos.mpr (cert k).second
  have fixed : Fixed f := Family.fixed_orient (family_fixed s x y)
  obtain ⟨hu, hv⟩ := omitted hk
  have data := shape s x y k
  have lowU : 2 * f.y.natAbs ≤ cost h (f.eval k).u :=
    large hh s _ _ (fun i => (data i).1.ge.trans (away hu i)) (fun i e => ((data i).2.2 e).1)
  have lowV : 2 * f.x.natAbs ≤ cost h (f.eval k).v :=
    large hh s _ _ (fun i => (data i).2.1.ge.trans (away hv i)) (fun i e => ((data i).2.2 e).2)
  have step (i) : (c i).natAbs ≤ (f.x * f.u i).natAbs := by
    rw [Int.natAbs_mul, (data i).1]
    exact (Nat.le_mul_of_pos_left _ hy).trans (Nat.le_mul_of_pos_left _ hx)
  let U (m) := cost h (f.eval m).u
  let V (m) := cost h (f.eval m).v
  have move (m) (near : m = k - 1 ∨ m = k + 1) (le : U m ≤ U k) :
      R m ∧ P m ≤ P k ∧ (U m < U k → P m < P k) := by
    obtain ⟨hc, balance⟩ := shift hk rel step near h
    rw [cost_lhs, cost_lhs, cost_rhs, cost_rhs] at balance
    have le' : V m ≤ V k := by
      apply Nat.le_of_mul_le_mul_left _ hy
      exact Nat.le_of_add_le_add_left (balance.symm.trans_le
        (Nat.add_le_add_right (Nat.mul_le_mul_left f.x.natAbs le) _))
    refine ⟨ready hh rel fixed hx hy lowU lowV ok cap hc le le', Nat.mul_le_mul le le', ?_⟩
    intro lt
    have pos : 0 < V k := lt_of_lt_of_le (by omega) lowV
    exact (Nat.mul_le_mul_left _ le').trans_lt (Nat.mul_lt_mul_of_pos_right lt pos)
  have mid : U (k - 1) + U (k + 1) = 2 * U k := midpoint hu
  by_cases hl : U (k - 1) < U k
  · obtain ⟨hr, _, hp⟩ := move _ (.inl rfl) hl.le
    exact .inl ⟨hr, hp hl⟩
  by_cases hr : U (k + 1) < U k
  · obtain ⟨hs, _, hp⟩ := move _ (.inr rfl) hr.le
    exact .inr (.inl ⟨hs, hp hr⟩)
  obtain ⟨ha, hb, _⟩ := move _ (.inl rfl) (by omega)
  obtain ⟨hc, hd, _⟩ := move _ (.inr rfl) (by omega)
  exact .inr (.inr ⟨ha, hb, hc, hd⟩)

end Max.Arithmetic.FourLogSeed

import Max.Arithmetic.DyadicJetCornerValuationDefs
import Max.Arithmetic.DyadicJetSpectrum

/-!. Valuations of leading and displaced minors of the signed Hankel matrix. -/

namespace Max.Arithmetic.DyadicJetCornerValuation

open Matrix Polynomial DyadicJetVandermonde
open DyadicJetWeighted (hankel)

set_option autoImplicit false

noncomputable section

/-- Record nonvanishing because padicValRat assigns zero to zero. -/
private def Depth (q : ℚ) (v : ℤ) : Prop := q ≠ 0 ∧ padicValRat 2 q = v

variable {q t : ℚ} {v w : ℤ}

private lemma Depth.mul (hq : Depth q v) (ht : Depth t w) : Depth (q*t) (v+w) :=
  ⟨mul_ne_zero hq.1 ht.1, by rw [padicValRat.mul hq.1 ht.1, hq.2, ht.2]⟩

private lemma Depth.div (hq : Depth q v) (ht : Depth t w) : Depth (q/t) (v-w) :=
  ⟨div_ne_zero hq.1 ht.1, by rw [padicValRat.div hq.1 ht.1, hq.2, ht.2]⟩

private lemma Depth.pow (hq : Depth q v) (a : ℕ) : Depth (q^a) (a*v) :=
  ⟨pow_ne_zero a hq.1, by rw [padicValRat.pow, hq.2]⟩

private lemma Depth.inv (hq : Depth q v) : Depth q⁻¹ (-v) :=
  ⟨inv_ne_zero hq.1, by rw [padicValRat.inv, hq.2]⟩

private lemma Depth.prod {ι : Type} [Fintype ι] {f : ι → ℚ} {g : ι → ℤ}
    (h : ∀ i, Depth (f i) (g i)) : Depth (∏ i, f i) (∑ i, g i) := by
  classical
  suffices ∀ s : Finset ι, Depth (∏ i ∈ s, f i) (∑ i ∈ s, g i) from this _
  intro s
  induction s using Finset.induction_on with
  | empty => simp [Depth]
  | @insert i s hi ih =>
    rw [Finset.prod_insert hi, Finset.sum_insert hi]
    exact (h i).mul ih

private lemma nat_depth {a : ℕ} (ha : a ≠ 0) : Depth a (padicValNat 2 a) :=
  ⟨Nat.cast_ne_zero.mpr ha, padicValRat.of_nat⟩

private lemma half_depth (z : ℤ) : Depth ((z : ℚ) + 1/2) (-1) := by
  have nodvd : ¬ (↑(2 : ℕ) : ℤ) ∣ 2*z+1 := by norm_num
  have h : Depth ((↑(2*z+1 : ℤ)) : ℚ) 0 := by
    refine ⟨Int.cast_ne_zero.mpr (by omega), ?_⟩
    rw [padicValRat.of_int, padicValInt.eq_zero_of_not_dvd nodvd, Nat.cast_zero]
  have h2 : Depth 2 1 := by simpa [padicValNat_self] using nat_depth (a := 2) (by decide)
  have e := h.div h2
  rw [show ((↑(2*z+1 : ℤ)) : ℚ) / 2 = (z : ℚ) + 1/2 by push_cast; ring] at e
  exact e

private lemma rise_depth (z : ℤ) (m : ℕ) :
    Depth ((ascPochhammer ℚ m).eval (z + 1/2)) (-(m : ℤ)) := by
  induction m with
  | zero => simp [Depth]
  | succ m ih =>
    rw [ascPochhammer_succ_eval, Nat.cast_succ, neg_add]
    have e := half_depth (z+m)
    rw [Int.cast_add, Int.cast_natCast, add_right_comm] at e
    exact ih.mul e

private def fac (x : ℕ) : ℤ := padicValNat 2 x.factorial

theorem half_weight_depth (z : ℤ) (m : ℕ) :
    weight ((z : ℚ) + 1/2) m ≠ 0 ∧
    padicValRat 2 (weight ((z : ℚ) + 1/2) m) = -(m : ℤ) - padicValNat 2 m.factorial :=
  (rise_depth z m).div (nat_depth (Nat.factorial_ne_zero m))

private lemma weight_depth (k i x : ℕ) :
    Depth (weight ((k : ℚ) + 1/2 - i) x) (-(x : ℤ) - fac x) := by
  rw [show (k : ℚ) + 1/2 - i = (↑((k : ℤ) - i) : ℚ) + 1/2 by push_cast; ring]
  exact half_weight_depth _ _

private def scale (k : ℕ) : ℚ := 9/80 * (64/9 : ℚ)⁻¹ ^ k
private def step : ℚ := -(64/9 : ℚ)⁻¹

private lemma const_depth {a e : ℕ} (ha : a ≠ 0) (h : 2^e ∣ a) (h' : ¬ 2^(e+1) ∣ a) :
    Depth (a : ℚ) e := by
  rw [← DyadicJetEndpoint.valuation_eq h h']
  exact nat_depth ha

private lemma nine : Depth 9 0 := by
  simpa using const_depth (a := 9) (e := 0) (by decide) (by decide) (by decide)

private lemma c_inv : Depth ((64/9 : ℚ)⁻¹) (-6) := by
  have h : Depth 64 6 := by
    simpa using const_depth (a := 64) (e := 6) (by decide) (by decide) (by decide)
  simpa using (h.div nine).inv

private lemma scale_depth (k : ℕ) : Depth (scale k) (-4 - 6*(k : ℤ)) := by
  have h : Depth 80 4 := by
    simpa using const_depth (a := 80) (e := 4) (by decide) (by decide) (by decide)
  rw [show -4 - 6*(k : ℤ) = (0-4)+k*(-6) by ring]
  exact (nine.div h).mul (c_inv.pow k)

private lemma step_depth : Depth step (-6) :=
  ⟨neg_ne_zero.mpr c_inv.1, (padicValRat.neg _).trans c_inv.2⟩

variable {n i d h : ℕ}

private def totalFac (r : ℕ) : ℤ := ∑ x ∈ Finset.range r, fac x

private lemma sum_ref (i : ℕ) (f : ℕ → ℤ) :
    ∑ j, f (reference i j) = ∑ x ∈ Finset.range (i+1), f x :=
  (Equiv.sum_comp Fin.revPerm (fun j : Fin (i+1) => f j.val)).trans
    (Fin.sum_univ_eq_sum_range f _)

private def unscaled (k i d h : ℕ) : ℚ :=
  (corner ((k : ℚ) + 1/2) (shifted i d h)).det

private def leadingVal (i d : ℕ) : ℤ :=
  -((i : ℤ)+1) * d - totalFac (d+(i+1)) + totalFac d + totalFac (i+1)

private lemma unscaled_depth (k i d : ℕ) :
    Depth (unscaled k i d 0) (leadingVal i d) := by
  rw [unscaled, leading]
  let a (j : Fin (i+1)) := reference i j
  have e := (Depth.prod (fun j => weight_depth k i (a j+d))).div
    (Depth.prod (fun j => weight_depth k i (a j)))
  convert e using 1
  unfold a
  rw [← Finset.sum_sub_distrib, Finset.sum_congr rfl (g := fun j =>
    -(d : ℤ) - fac (d + reference i j) + fac (reference i j)) (by
      intro j _
      rw [Nat.add_comm (reference i j) d, Nat.cast_add]
      ring), Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_const,
    Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, sum_ref i (fun x => fac (d+x)),
    sum_ref i fac]
  unfold leadingVal totalFac
  rw [Finset.sum_range_add, Nat.cast_succ]
  ring

private def bonus (i d h : ℕ) : ℤ :=
  (padicValNat 2 (d.descFactorial h) : ℤ) + padicValNat 2 ((h+i).choose h)

private lemma displaced_depth (k i d h : ℕ) (hh : h ≤ d) :
    Depth (unscaled k i d h) (leadingVal i d + h + bonus i d h) := by
  have rise := rise_depth ((k : ℤ)-i+(d-h : ℕ)) h
  rw [show (↑((k : ℤ)-i+(d-h : ℕ)) : ℚ) + 1/2 =
      (k : ℚ) + 1/2 - i + (d-h : ℕ) by push_cast; ring] at rise
  have rat := ((nat_depth (Nat.descFactorial_pos.mpr hh).ne').mul
    (nat_depth (Nat.choose_pos (Nat.le_add_right h i)).ne')).div rise
  rw [← shift_ratio ℚ k i d h hh] at rat
  have lead := unscaled_depth k i d
  have e := rat.mul lead
  unfold unscaled at lead e
  rw [div_mul_cancel₀ _ lead.1] at e
  rw [show leadingVal i d + h + bonus i d h =
    bonus i d h - -(h : ℤ) + leadingVal i d by ring]
  exact e

private lemma signed_entry (k : ℕ) (y z : Fin n) (x : ℕ) (hx : x = n-1-y.val) :
    hankel n (base k) y z =
      (scale k * step ^ x) * ((step ^ z.val)⁻¹ * entry ((k : ℚ)+1/2) x z.val) := by
  rw [hankel, Matrix.of_apply, entry]
  by_cases hz : z.val ≤ x
  · rw [if_pos hz, if_pos (show y.val+z.val < n by omega),
      show n-1-(y.val+z.val) = x-z.val by omega]
    have e : step ^ (x-z.val) = step ^ x * (step ^ z.val)⁻¹ := by
      rw [← div_eq_mul_inv, eq_div_iff (pow_ne_zero _ step_depth.1), ← pow_add,
        Nat.sub_add_cancel hz]
    change scale k * step ^ (x-z.val) * _ = _
    rw [e]
    ring
  rw [if_neg hz, if_neg (show ¬ y.val+z.val < n by omega), mul_zero, mul_zero]

private lemma reverse_depth {M : Matrix (Fin (i+1)) (Fin (i+1)) ℚ}
    (e : Depth (M.submatrix id Fin.revPerm).det v) : Depth M.det v := by
  rw [det_permute'] at e
  rcases Int.units_eq_one_or (Equiv.Perm.sign (Fin.revPerm (n := i+1))) with h | h <;>
    simpa [Depth, h] using e

private lemma scaled_depth (k : ℕ) (r : Fin (i+1) → Fin n) (hi : i+1 ≤ n)
    (hx : ∀ j, shifted i d h j = n-1-(r j).val)
    (hv : Depth (unscaled k i d h) v) :
    Depth ((hankel n (base k)).submatrix r (Fin.castLE hi)).det
      ((∑ j, (-4 - 6*(k : ℤ) + (shifted i d h j : ℤ)*(-6) -
        (reference i j : ℤ)*(-6))) + v) := by
  let M := (hankel n (base k)).submatrix r (Fin.castLE hi)
  let A := corner ((k : ℚ)+1/2) (shifted i d h)
  let R (j : Fin (i+1)) := scale k * step ^ shifted i d h j
  let C (j : Fin (i+1)) := (step ^ reference i j)⁻¹
  let B := Matrix.of fun a b => C b * A a b
  have e : M.submatrix id Fin.revPerm = Matrix.of fun a b => R a * B a b := by
    ext a b
    exact signed_entry k (r a) (Fin.castLE hi b.rev) _ (hx a)
  apply reverse_depth (M := M)
  rw [e, det_mul_column R B, show B = Matrix.of fun a b => C b * A a b from rfl,
    det_mul_row C A, ← mul_assoc, ← Finset.prod_mul_distrib]
  apply Depth.mul _ hv
  apply Depth.prod
  intro j
  rw [sub_eq_add_neg]
  exact ((scale_depth k).mul (step_depth.pow _)).mul (step_depth.pow _).inv

private def detVal (n k r : ℕ) : ℤ :=
  (r : ℤ) * (-4 - 6*k - 7*(n-r : ℤ)) - totalFac n + totalFac (n-r) + totalFac r

private lemma shifted_depth_aux (k : ℕ) (j : Fin n) (hij : i ≤ j.val)
    (hd : d = n-(i+1)) (hh : h = j.val-i) :
    Depth (shiftedDet (hankel n (base k)) j hij)
      (detVal n k (i+1) + 7*h + bonus i d h) := by
  let r : Fin (i+1) → Fin n := Fin.lastCases j (Fin.castLE (show i ≤ n by omega))
  have hr (a) : shifted i d h a = n-1-(r a).val := by
    cases a using Fin.lastCases with
    | last => simp only [shifted, r, Fin.lastCases_last]; omega
    | cast a =>
      simp only [shifted, r, Fin.lastCases_castSucc, Fin.val_castLE, Fin.val_rev]
      omega
  have e := scaled_depth k r (by omega) hr (displaced_depth k i d h (by omega))
  convert e using 1
  · rfl
  rw [Fin.sum_univ_castSucc]
  have f (a : Fin i) :
      -4 - 6*(k : ℤ) + (shifted i d h a.castSucc : ℤ)*(-6) -
        (reference i a.castSucc : ℤ)*(-6) = -4 - 6*k - 6*d := by
    simp only [shifted, reference, Fin.lastCases_castSucc, Fin.rev_castSucc, Fin.val_succ,
      Nat.cast_add, Nat.cast_one]
    ring
  simp only [f, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  simp only [shifted,
    Fin.lastCases_last, reference, Fin.rev_last, Fin.val_zero, Nat.cast_zero,
    Nat.cast_sub (show h ≤ d by omega), detVal, leadingVal, Nat.cast_succ]
  rw [show d+(i+1) = n by omega, ← hd, show (n : ℤ) = d+(i+1 : ℤ) by omega]
  ring

private lemma leading_depth_aux (k : ℕ) {r : ℕ} (hr : r ≤ n) :
    Depth (leadingDet (hankel n (base k)) hr) (detVal n k r) := by
  cases r with
  | zero => simp [Depth, leadingDet, detVal, totalFac]
  | succ i =>
    have e := shifted_depth_aux k (⟨i, hr⟩ : Fin n) (le_refl i) rfl
      (show 0 = i-i by omega)
    have row : (Fin.lastCases (motive := fun _ : Fin (i+1) => Fin n) ⟨i, hr⟩
        (Fin.castLE (show i ≤ n by omega))) = Fin.castLE hr := by
      funext j
      cases j using Fin.lastCases with
      | last => simp; rfl
      | cast j => simp
    simpa [shiftedDet, row, leadingDet, bonus] using e

theorem leading_ne {r : ℕ} (hr : r ≤ n) :
    leadingDet (hankel n (base (n/2))) hr ≠ 0 :=
  (leading_depth_aux _ hr).1

private lemma totalFac_succ (r : ℕ) : totalFac (r+1) = totalFac r + fac r :=
  Finset.sum_range_succ _ _

/-- The consecutive leading ratio, including the empty denominator at i = 0. -/
theorem pivot_depth (hi : i < n) :
    padicValRat 2 (leadingDet (hankel n (base (n/2))) hi /
      leadingDet (hankel n (base (n/2))) hi.le) = -DyadicJetSpectrum.scalar n i := by
  rw [((leading_depth_aux (n/2) hi).div (leading_depth_aux _ hi.le)).2]
  unfold detVal DyadicJetSpectrum.scalar
  rw [Nat.cast_succ, totalFac_succ i, show n-i = n-(i+1)+1 by omega,
    totalFac_succ (n-(i+1)), show n-(i+1) = n-1-i by omega]
  unfold fac
  ring

theorem leading_depth {r : ℕ} (hr : r ≤ n) :
    padicValRat 2 (leadingDet (hankel n (base (n/2))) hr) =
      -(∑ i ∈ Finset.range r, DyadicJetSpectrum.scalar n i) := by
  induction r with
  | zero => simp [leadingDet]
  | succ i ih =>
    have e := pivot_depth (n := n) (i := i) hr
    rw [padicValRat.div (leading_ne _) (leading_ne _), ih] at e
    rw [Finset.sum_range_succ]
    omega

theorem shifted_ne (j : Fin n) (hij : i ≤ j.val) :
    shiftedDet (hankel n (base (n/2))) j hij ≠ 0 :=
  (shifted_depth_aux _ j hij rfl rfl).1

/-- Extra depth from a falling factorial and the displaced Vandermonde factors. -/
theorem shift_depth (j : Fin n) (hij : i ≤ j.val) :
    padicValRat 2 (shiftedDet (hankel n (base (n/2))) j hij /
      leadingDet (hankel n (base (n/2))) (show i+1 ≤ n by omega)) =
      7 * ((j.val : ℤ) - i) + padicValNat 2 ((n-(i+1)).descFactorial (j.val-i)) +
        padicValNat 2 (j.val.choose (j.val-i)) := by
  rw [((shifted_depth_aux (n/2) j hij rfl rfl).div
    (leading_depth_aux _ (show i+1 ≤ n by omega))).2, Nat.cast_sub hij]
  unfold bonus
  rw [Nat.sub_add_cancel hij]
  ring

theorem shift_bound (j : Fin n) (hij : i ≤ j.val) :
    7 * ((j.val : ℤ) - i) ≤
      padicValRat 2 (shiftedDet (hankel n (base (n/2))) j hij /
        leadingDet (hankel n (base (n/2))) (show i+1 ≤ n by omega)) := by
  rw [shift_depth]
  omega

end
end Max.Arithmetic.DyadicJetCornerValuation

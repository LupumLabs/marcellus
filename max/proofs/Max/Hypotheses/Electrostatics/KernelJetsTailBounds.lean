import Max.Hypotheses.Electrostatics.KernelJetsTailSeriesBasic

/-! # Rational enclosures at two fixed cap heights

Divide the reciprocal eigenvalue interval into eight cells. Propagate the
tail interval backwards, checking the sign before every multiplication.
-/

namespace Max.Hypotheses.Electrostatics.SpherePolynomial.RepresentedKernel.Meridian.Tail

set_option autoImplicit false

private structure Box where
  lo : ℚ
  hi : ℚ
  valid : Bool

private def factor (m j i : ℕ) (c : ℚ) : ℚ :=
  c/2 * (1 - ((j:ℚ)+m)*((j:ℚ)+m+1)*(i/101248:ℚ)) / (((j:ℚ)+1)*((j:ℚ)+m+1))

private def box (m i : ℕ) (c : ℚ) : ℕ → Box
  | 0 => ⟨0, 1, true⟩
  | k+1 =>
    let b := box m i c k
    ⟨1 - factor m (12-k) i c * b.hi, 1 - factor m (12-k) (i+1) c * b.lo,
      b.valid && decide (0 ≤ b.lo)⟩

private theorem cast_factor (m j i : ℕ) (c : ℚ) :
    (factor m j i c : ℝ) = ratio m j (i/101248) c := by
  unfold factor ratio
  push_cast
  rfl

variable {r : ℝ} {i m : ℕ} {c : ℚ} {F : ℕ → ℝ}

private theorem enclose (hi : i < 8) (hr : r ∈ Set.Icc (i/101248:ℝ) ((i+1)/101248))
    (hm : m ≤ 4) (hc : 0 ≤ c) (s : Series m r c F) (k : ℕ) (hk : k ≤ 13)
    (valid : (box m i c k).valid) :
    F (13-k) ∈ Set.Icc ((box m i c k).lo : ℝ) (box m i c k).hi := by
  induction k with
  | zero => simpa [box] using s.tail
  | succ k ih =>
    simp only [box, Bool.and_eq_true, decide_eq_true_eq] at valid
    obtain ⟨lo, up⟩ := ih (by omega) valid.1
    have low : 0 ≤ ((box m i c k).lo : ℝ) := by exact_mod_cast valid.2
    let j := 12-k
    have hc' : 0 ≤ (c : ℝ) := by exact_mod_cast hc
    have mono : Antitone (fun x => ratio m j x c) := by
      intro x y h
      unfold ratio
      exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left
        (sub_le_sub_left (mul_le_mul_of_nonneg_left h (by positivity)) _)
        (by positivity)) (by positivity)
    have nonneg : 0 ≤ ratio m j (((i:ℝ)+1)/101248) c := by
      have a : (j:ℝ) + m ≤ 16 := by exact_mod_cast (show j+m ≤ 16 by unfold j; omega)
      have b : (i:ℝ) + 1 ≤ 8 := by exact_mod_cast (show i+1 ≤ 8 by omega)
      have h : ((j:ℝ)+m)*(j+m+1)*(((i:ℝ)+1)/101248) ≤ 1 := by
        apply le_trans _ (show (16:ℝ)*(16+1)*(8/101248) ≤ 1 by norm_num)
        gcongr
      unfold ratio
      exact div_nonneg (mul_nonneg (by positivity) (sub_nonneg.mpr h)) (by positivity)
    rw [show 13-(k+1) = j by unfold j; omega, s.step j (by unfold j; omega),
      show j+1 = 13-k by unfold j; omega]
    simp only [Set.mem_Icc, box, Rat.cast_sub, Rat.cast_one, Rat.cast_mul, cast_factor,
      Nat.cast_add, Nat.cast_one]
    exact ⟨sub_le_sub_left (mul_le_mul (mono hr.1) up (low.trans lo)
      (nonneg.trans (mono (hr.1.trans hr.2)))) _,
      sub_le_sub_left (mul_le_mul (mono hr.2) lo low (nonneg.trans (mono hr.2))) _⟩

private def check (i : ℕ) (c a b d : ℚ) : Bool :=
  let p := box 0 i c 13
  let q := box 4 i c 13
  p.valid && q.valid && decide (a < p.lo) && decide (p.hi < b) && decide (d < q.lo)

private theorem plus_cells : (List.range 8).all (fun i => check i 10 (-33/100) (-32/100) (32/100)) :=
  by decide +kernel

private theorem minus_cells :
    (List.range 8).all (fun i => check i (85/4) (13/50) (267/1000) (57/1000)) :=
  by decide +kernel

private theorem bounds {a b d : ℚ} {G : ℕ → ℝ}
    (hr : r ∈ Set.Icc (0:ℝ) (1/12656)) (hc : 0 ≤ c)
    (p : Series 0 r c F) (q : Series 4 r c G)
    (cells : (List.range 8).all (fun i => check i c a b d)) :
    a < F 0 ∧ F 0 < b ∧ d < G 0 := by
  let i := min 7 ⌊101248*r⌋₊
  have hi : i < 8 := by unfold i; omega
  have cell : r ∈ Set.Icc (i/101248:ℝ) ((i+1)/101248) := by
    have lo := Nat.floor_le (show 0 ≤ 101248*r by linarith [hr.1])
    have up := Nat.lt_floor_add_one (101248*r)
    unfold i
    rw [Nat.cast_min]
    norm_num
    rcases le_total (7:ℝ) ⌊101248*r⌋₊ with h | h
    · rw [min_eq_left h]
      constructor <;> linarith [hr.2]
    · rw [min_eq_right h]
      constructor <;> linarith
  have ok := List.all_eq_true.mp cells i (List.mem_range.mpr hi)
  simp only [check, Bool.and_eq_true, decide_eq_true_eq] at ok
  obtain ⟨⟨⟨⟨vp,vq⟩,l⟩,u⟩,v⟩ := ok
  obtain ⟨pl,pu⟩ := enclose hi cell (by decide) hc p 13 le_rfl vp
  have ql := (enclose hi cell (by decide) hc q 13 le_rfl vq).1
  exact ⟨lt_of_lt_of_le (by exact_mod_cast l) pl, lt_of_le_of_lt pu (by exact_mod_cast u),
    lt_of_lt_of_le (by exact_mod_cast v) ql⟩

private theorem prefactor {c x d : ℝ} (hr : r ∈ Set.Icc (0:ℝ) (1/12656))
    (hc : c ∈ Set.Icc (0:ℝ) (43/2)) (hd : 0 ≤ d) (h : d ≤ x) :
    c^2/96 * (1-c*(1/12656)/2)^2 * (1-2*(1/12656)) * (1-12*(1/12656)) * d ≤
    c^2/96 * (1-c*r/2)^2 * (1-2*r) * (1-12*r) * x := by
  obtain ⟨lo,hi⟩ := hr
  obtain ⟨cl,ch⟩ := hc
  have hx := hd.trans h
  have h₁ : 0 ≤ 1-c*(1/12656)/2 := by linarith
  have h₂ : 0 ≤ 1-2*r := by linarith
  have h₃ : 0 ≤ 1-12*r := by linarith
  gcongr

variable {G : ℕ → ℝ}

theorem plus_bounds (hr : r ∈ Set.Icc (0:ℝ) (1/12656))
    (p : Series 0 r 10 F) (q : Series 4 r 10 G) :
    13/50 < -F 0 ∧ -F 0 ≤ 10^2/96 * (1-10*r/2)^2 * (1-2*r) * (1-12*r) * G 0 := by
  obtain ⟨l,u,v⟩ := bounds hr (by norm_num) (by simpa using p) (by simpa using q) plus_cells
  norm_num at l u v
  have h := prefactor hr (show (10:ℝ) ∈ Set.Icc 0 (43/2) by norm_num)
    (by norm_num : (0:ℝ) ≤ 32/100) (by linarith : 32/100 ≤ G 0)
  constructor <;> linarith only [h,l,u]

theorem minus_bounds (hr : r ∈ Set.Icc (0:ℝ) (1/12656))
    (p : Series 0 r (85/4) F) (q : Series 4 r (85/4) G) :
    13/50 < F 0 ∧ F 0 ≤ (85/4)^2/96 * (1-(85/4)*r/2)^2 * (1-2*r) * (1-12*r) * G 0 := by
  obtain ⟨l,u,v⟩ := bounds hr (by norm_num) (by simpa using p) (by simpa using q) minus_cells
  norm_num at l u v
  have h := prefactor hr (show (85/4:ℝ) ∈ Set.Icc 0 (43/2) by norm_num)
    (by norm_num : (0:ℝ) ≤ 57/1000) (by linarith : 57/1000 ≤ G 0)
  constructor <;> linarith only [h,l,u]

end Max.Hypotheses.Electrostatics.SpherePolynomial.RepresentedKernel.Meridian.Tail

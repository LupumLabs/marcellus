import Mhd.Kyp.Hall.Locality.MagneticTransfer

/-!
# Two separated pulses on a parity cycle

Use boxes of length L starting at parity coordinates 0 and n. Their
difference has a trapezoidal primitive. The sum loses energy when the
mean is removed, but has identical magnetic transfer under locality.
-/

namespace Mhd.Kyp.Hall.Model.Cycle.RadiusBound
noncomputable section

open Mhd.HallCycle Matrix Finset

variable {m n L R : ℕ} {B : Storage m}

def lane (p : ℕ) (w : ℕ → ℝ) : Field m :=
  fun i => if i.val%2 = p then w (i.val/2) else 0

theorem lane_sum (p : ℕ) (hp : p ≤ 1) (w : ℕ → ℝ) :
    ∑ i, lane (m := m) p w i = ∑ j ∈ range m, w j := by
  unfold lane
  rw [sum_fin_eq_sum_range (c := fun i => if i%2 = p then w (i/2) else 0)]
  refine Eq.trans (b := ∑ j ∈ range (2*m), if j%2 = p then w (j/2) else 0) ?_ ?_
  · apply sum_congr rfl
    intro i hi
    exact dif_pos (mem_range.mp hi)
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Nat.mul_succ,sum_range_succ,sum_range_succ,ih,sum_range_succ]
    have h : (2*m+1)/2 = m := by omega
    have h' : (2*m+1)%2 = 1 := by omega
    rcases (show p = 0 ∨ p = 1 by omega) with rfl|rfl <;> simp [h,h']

private theorem lane_norm (p : ℕ) (hp : p ≤ 1) (w : ℕ → ℝ) :
    lane (m := m) p w ⬝ᵥ lane p w = ∑ j ∈ range m, (w j)^2 := by
  rw [← lane_sum p hp (fun j => (w j)^2)]
  apply sum_congr rfl
  intro i _
  unfold lane
  split <;> simp [sq]

private theorem lane_balanced (p : ℕ) (hp : p ≤ 1) {w : ℕ → ℝ}
    (h : ∑ j ∈ range m, w j = 0) : Balanced (lane (m := m) p w) := by
  intro k
  by_cases hk : p = k
  · subst k
    refine Eq.trans ?_ ((lane_sum p hp w (m := m)).trans h)
    apply sum_congr rfl
    intro i _
    unfold lane
    split <;> rfl
  apply sum_eq_zero
  intro i _
  unfold lane
  split_ifs <;> first | rfl | omega

private def mean (m : ℕ) (w : ℕ → ℝ) : ℝ := (∑ j ∈ range m, w j)/m

def centered (p : ℕ) (w : ℕ → ℝ) : Field m :=
  lane p (fun j => w j - mean m w)

theorem centered_balanced (hm : 0 < m) (p : ℕ) (hp : p ≤ 1) (w : ℕ → ℝ) :
    Balanced (centered (m := m) p w) := by
  apply lane_balanced _ hp
  simp only [sum_sub_distrib,sum_const,card_range,nsmul_eq_mul,mean]
  field_simp
  ring

def pulse (a L j : ℕ) : ℝ := if a ≤ j ∧ j < a+L then 1 else 0

private theorem pulse_sum {a : ℕ} (ha : a+L ≤ m) :
    ∑ j ∈ range m, pulse a L j = L := by
  have split : m = a + L + (m - (a + L)) := by omega
  conv_lhs => rw [split,sum_range_add,sum_range_add]
  have l : ∑ j ∈ range a, pulse a L j = 0 := sum_eq_zero fun j hj =>
    if_neg (by have := mem_range.mp hj; omega)
  have r : ∑ j ∈ range (m-(a+L)), pulse a L (a+L+j) = 0 :=
    sum_eq_zero fun j _ => if_neg (by omega)
  have c : ∑ j ∈ range L, pulse a L (a+j) = ∑ _j ∈ range L, (1:ℝ) := by
    refine sum_congr rfl fun j hj => if_pos ?_
    have := mem_range.mp hj
    omega
  simp [l,r,c]

def diff (n L j : ℕ) := pulse 0 L j - pulse n L j
def both (n L j : ℕ) := pulse 0 L j + pulse n L j

theorem diff_norm (hn : 2*n ≤ m) (hl : L ≤ n) :
    lane (m := m) 1 (diff n L) ⬝ᵥ lane 1 (diff n L) = 2*L := by
  have aux (j : ℕ) : diff n L j ^ 2 = pulse 0 L j + pulse n L j := by
    unfold diff pulse
    split_ifs <;> first | norm_num1; done | omega
  rw [lane_norm 1 le_rfl]
  simp only [aux,sum_add_distrib,pulse_sum (a := 0) (L := L) (m := m) (by omega),
    pulse_sum (a := n) (L := L) (m := m) (by omega)]
  ring

theorem both_norm (hm : 0 < m) (hn : 2*n ≤ m) (hl : L ≤ n) :
    centered (m := m) 1 (both n L) ⬝ᵥ centered 1 (both n L) =
      2*L - 4*(L:ℝ)^2/m := by
  have h : ∑ j ∈ range m, both n L j = 2*L := by
    unfold both
    rw [sum_add_distrib,pulse_sum (by omega),pulse_sum (by omega)]
    ring
  have aux (j : ℕ) (c : ℝ) : (both n L j - c)^2 = (1-2*c)*both n L j + c^2 := by
    unfold both pulse
    split_ifs <;> first | omega | ring
  unfold centered
  rw [lane_norm 1 le_rfl]
  simp only [aux,sum_add_distrib,← mul_sum,sum_const,card_range,nsmul_eq_mul,mean,h]
  field_simp
  ring

variable [NeZero (2*m)]

private theorem step (i : Fin (2*m)) :
    ((i+1).val = i.val + 1 ∨ ((i+1).val = 0 ∧ i.val + 1 = 2*m)) ∧
    ((i-1).val + 1 = i.val ∨ ((i-1).val + 1 = 2*m ∧ i.val = 0)) := by
  have h (j : Fin (2*m)) :
      (j+1).val = j.val+1 ∨ ((j+1).val = 0 ∧ j.val+1 = 2*m) := by
    by_cases hj : j.val+1 < 2*m
    · exact .inl (Fin.val_add_one_of_lt' hj)
    right
    rw [Fin.val_add,show (1:Fin (2*m)).val = 1 from Nat.mod_eq_of_lt (show 1 < 2*m by omega),
      show j.val + 1 = 2*m by omega,Nat.mod_self]
    omega
  refine ⟨h i,?_⟩
  have g := h (i-1)
  rw [sub_add_cancel] at g
  omega

private theorem support {a : ℕ} (ha : a + L < m)
    (i : Fin (2*m)) (hi : C (lane 1 (pulse a L)) i ≠ 0) :
    2*a ≤ i.val ∧ i.val ≤ 2*(a+L) := by
  obtain ⟨u,v⟩ := step i
  by_contra h
  apply hi
  unfold C lane pulse
  split_ifs <;> first | omega | norm_num

private theorem centered_C (p : ℕ) (w : ℕ → ℝ) :
    C (centered (m := m) p w) = C (lane p w) := by
  funext i
  obtain ⟨u,v⟩ := step i
  have h : (i+1).val%2 = (i-1).val%2 := by omega
  simp only [C,centered,lane,h]
  split <;> ring

private theorem primitive_C (w : ℕ → ℝ) (h : w m = w 0) :
    C (lane (m := m) 0 w) = lane 1 (fun j => (w (j+1) - w j)/2) := by
  funext i
  obtain ⟨u,v⟩ := step i
  by_cases hi : i.val%2 = 1
  · simp only [C,lane,hi,if_true,if_pos (show (i+1).val%2 = 0 by omega),
      if_pos (show (i-1).val%2 = 0 by omega),show (i-1).val/2 = i.val/2 by omega]
    rcases u with u|u
    · rw [show (i+1).val/2 = i.val/2 + 1 by omega]
    rw [show i.val/2 + 1 = m by omega,h,u.1]
  simp [C,lane,hi,show (i+1).val%2 ≠ 0 by omega,show (i-1).val%2 ≠ 0 by omega]

private def rise (a L j : ℕ) : ℝ := (min (j-a) L : ℕ)

def trap (n L j : ℕ) : ℝ := 2*(rise 0 L j - rise n L j)

omit [NeZero (2*m)] in
private theorem rise_step (a L j : ℕ) : rise a L (j+1) - rise a L j = pulse a L j := by
  unfold rise pulse
  split
  · rw [show min (j+1-a) L = min (j-a) L + 1 by omega]
    push_cast
    ring
  rw [show min (j+1-a) L = min (j-a) L by omega,sub_self]

theorem trap_C (hn : 2*n ≤ m) (hl : L ≤ n) :
    C (centered (m := m) 0 (trap n L)) = lane 1 (diff n L) := by
  have h : trap n L m = trap n L 0 := by
    simp [trap,rise,show L ≤ m by omega,show L ≤ m-n by omega]
  rw [centered_C,primitive_C _ h]
  congr 1
  funext j
  unfold trap diff
  rw [← rise_step,← rise_step]
  ring

private theorem boxes_apart (hn : 2*n ≤ m) (hr : R + 2*L < 2*n) :
    Apart (m := m) R (lane 1 (pulse 0 L)) (lane 1 (pulse n L)) := by
  intro i j hi hj
  have u := support (by omega : 0+L < m) i hi
  have v := support (by omega : n+L < m) j hj
  simp only [distance,lt_min_iff]
  omega

theorem boxes_equal (hn : 2*n ≤ m) (hr : R + 2*L < 2*n) (hb : Radius R B) :
    transfer B (lane 1 (diff n L)) = transfer B (centered 1 (both n L)) := by
  apply equal_transfer hb (boxes_apart hn hr)
  · funext i
    simp only [C,lane,diff,Pi.sub_apply]
    split_ifs <;> ring
  rw [centered_C]
  funext i
  simp only [C,lane,both,Pi.add_apply]
  split_ifs <;> ring

omit [NeZero (2*m)] in
private theorem ramp_sum (hl : L ≤ n) :
    (∑ j ∈ range n, 2*(2*((min j L : ℕ) : ℝ) - L)^2) =
      2*(n:ℝ)*L^2 - 4/3*(L:ℝ)^3 + 4/3*L := by
  have ramp (k : ℕ) : (∑ j ∈ range k, 2*(2*(j:ℝ)-L)^2) =
      4/3*(k:ℝ)*(k-1)*(2*k-1) - 4*L*k*(k-1) + 2*L^2*k := by
    induction k with
    | zero => simp
    | succ k ih => rw [sum_range_succ,ih]; push_cast; ring
  conv_lhs => rw [← Nat.add_sub_of_le hl,sum_range_add]
  have a : (∑ j ∈ range L, 2*(2*((min j L : ℕ) : ℝ) - L)^2) =
      ∑ j ∈ range L, 2*(2*(j:ℝ)-L)^2 := by
    apply sum_congr rfl
    intro j hj
    rw [min_eq_left (mem_range.mp hj).le]
  have b : (∑ j ∈ range (n-L), 2*(2*((min (L+j) L : ℕ) : ℝ) - L)^2) =
      ∑ _j ∈ range (n-L), 2*(L:ℝ)^2 := by
    apply sum_congr rfl
    intro j _
    rw [min_eq_right (by omega)]
    ring
  rw [a,b,ramp,sum_const,card_range,nsmul_eq_mul,Nat.cast_sub hl]
  ring

omit [NeZero (2*m)] in
private theorem trap_norm (hn : 2*n ≤ m) (hl : L ≤ n) :
    2*(n:ℝ)*L^2 - 4/3*(L:ℝ)^3 + 4/3*L ≤
      centered (m := m) 0 (trap n L) ⬝ᵥ centered 0 (trap n L) := by
  unfold centered
  rw [lane_norm 0 (by decide),← ramp_sum hl]
  refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg (range_mono hn) (fun i _ _ => sq_nonneg _))
  rw [two_mul,sum_range_add,← sum_add_distrib]
  apply sum_le_sum
  intro j hj
  have hjn := mem_range.mp hj
  have a : trap n L j = 2*((min j L : ℕ) : ℝ) := by
    simp [trap,rise,Nat.sub_eq_zero_of_le hjn.le]
  have b : trap n L (n+j) = 2*(L - ((min j L : ℕ) : ℝ)) := by
    simp [trap,rise,show L ≤ n+j by omega]
  rw [a,b]
  linarith only [sq_nonneg ((L:ℝ) - mean m (trap n L))]

/-- Two separated boxes give an affine exclusion without a rate limit.
Here n can be chosen as floor(m/2). -/
theorem box_affine (hs : LiveSymm B) (ha : Affine 0 B) (hb : Radius R B)
    (hn : 2*n ≤ m) (hl : 0 < L) (hr : R + 2*L < 2*n) : 7*L ≤ m := by
  have hm : 0 < m := by omega
  have hf : Balanced (lane (m := m) 1 (diff n L)) := by
    rw [← trap_C hn (by omega : L ≤ n)]
    exact balanced_centered_difference _
  have a := (affine_transfer hs ha hf).1
  have b := (affine_transfer hs ha (centered_balanced hm 1 le_rfl (both n L))).2
  rw [boxes_equal hn hr hb,diff_norm hn (by omega)] at a
  rw [both_norm hm hn (by omega)] at b
  field_simp at b
  have h : 7*(L:ℝ) ≤ m := by
    apply le_of_mul_le_mul_left _ (show 0 < (L:ℝ) by positivity)
    linarith only [a,b]
  exact_mod_cast h

/-- Polynomial locality and rate obstruction for an arbitrary weak,
live-symmetric physical storage. There is no storage window hypothesis.
Use n = floor(m/2) and the largest L with R + 2L < 2n. -/
theorem box_rate {l : ℝ} (hs : LiveSymm B) (hw : Weak 0 l B) (hb : Radius R B)
    (hn : 2*n ≤ m) (hl : 0 < L) (hr : R + 2*L < 2*n) :
    25*(m:ℝ)*(3*n*L - 2*(L:ℝ)^2 + 2)^2 ≤ 192*l^2*(m - 7*(L:ℝ)) := by
  have hm : 0 < m := by omega
  have hln : L ≤ n := by omega
  have hf : Balanced (lane (m := m) 1 (diff n L)) := by
    rw [← trap_C hn hln]
    exact balanced_centered_difference _
  have a := transfer_rate hs hw hf (centered_balanced hm 0 (by decide) (trap n L))
    (centered_balanced hm 1 le_rfl (both n L)) (trap_C hn hln) (boxes_equal hn hr hb)
    (by rw [diff_norm hn hln]; positivity)
  rw [both_norm hm hn hln,diff_norm hn hln] at a
  have hp : 0 < 3*(n:ℝ)*L - 2*(L:ℝ)^2 + 2 := by
    nlinarith only [mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hln)
      (Nat.cast_nonneg L : 0 ≤ (L:ℝ)),sq_nonneg (L:ℝ)]
  have lo : 2/3*(L:ℝ)*(3*n*L - 2*(L:ℝ)^2 + 2) ≤
      centered (m := m) 0 (trap n L) ⬝ᵥ centered 0 (trap n L) := by
    linarith only [trap_norm hn hln]
  have ha := le_trans (mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (by positivity) lo 2) (by norm_num : (0:ℝ) ≤ 15)) a
  field_simp at ha
  linarith only [ha]

/-- The endpoint 7L = m also fails with the finite penalty. -/
theorem box_strict {l : ℝ} (hs : LiveSymm B) (hw : Weak 0 l B) (hb : Radius R B)
    (hn : 2*n ≤ m) (hl : 0 < L) (hr : R + 2*L < 2*n) : 7*L < m := by
  have h := box_rate hs hw hb hn hl hr
  have hm : 0 < m := by omega
  have hp : 0 < 3*(n:ℝ)*L - 2*(L:ℝ)^2 + 2 := by
    nlinarith only [mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (show L ≤ n by omega))
      (Nat.cast_nonneg L : 0 ≤ (L:ℝ)),sq_nonneg (L:ℝ)]
  have h' : 0 < (m:ℝ) - 7*L :=
    pos_of_mul_pos_right (lt_of_lt_of_le (by positivity) h) (by positivity)
  exact_mod_cast sub_pos.mp h'

/-- Uniform affine radius bound in original site coordinates. -/
theorem affine_radius (hs : LiveSymm B) (ha : Affine 0 B) (hb : Radius R B) :
    2*(m/2) ≤ R + 2*(m/7+1) := by
  by_contra h
  have := box_affine hs ha hb (by omega : 2*(m/2) ≤ m)
    (by omega : 0 < m/7+1) (by omega)
  omega

/-- A weak finite rate excludes radius fractions below 5/7 up to rounding. -/
theorem weak_radius {l : ℝ} (hs : LiveSymm B) (hw : Weak 0 l B) (hb : Radius R B) :
    2*(m/2) ≤ R + 2*((m+6)/7) := by
  by_contra h
  have := box_strict hs hw hb (by omega : 2*(m/2) ≤ m)
    (by omega : 0 < (m+6)/7) (by omega)
  omega

/-- At rates within 2/9 per squared half-length, the limiting radius fraction
is at least 11/15. This includes every sequence tending to the dense optimum. -/
theorem low_rate_radius {l : ℝ} (hs : LiveSymm B) (hw : Weak 0 l B) (hb : Radius R B)
    (hl : |l| ≤ 2/9*(m:ℝ)^2) : 2*(m/2) ≤ R + 2*((2*m+14)/15) := by
  let L := (2*m+14)/15
  let n := m/2
  by_contra h
  have hm : 0 < m := by omega
  have hr : R + 2*L < 2*n := by omega
  have ha := box_rate hs hw hb (by omega : 2*n ≤ m) (by omega : 0 < L) hr
  have hm' : (0:ℝ) < m := by positivity
  have hj : 2*(m:ℝ) ≤ 15*L := by exact_mod_cast (show 2*m ≤ 15*L by omega)
  have hn : (m:ℝ) ≤ 2*n+1 := by exact_mod_cast (show m ≤ 2*n+1 by omega)
  have hln : (L:ℝ)+1 ≤ n := by exact_mod_cast (show L+1 ≤ n by omega)
  have hl' : 7*(L:ℝ) < m := by
    exact_mod_cast box_strict hs hw hb (by omega : 2*n ≤ m) (by omega : 0 < L) hr
  have b : 287/1800*(m:ℝ)^2 ≤ 3*(n:ℝ)*L - 2*(L:ℝ)^2 + 2 := by
    have hc : 0 ≤ 3*(n:ℝ) - 2*L - 4/15*m := by linarith only [hn,hln,hl']
    linarith only [mul_nonneg (sub_nonneg.mpr hj) hc,
      mul_le_mul_of_nonneg_left hn hm'.le,sq_nonneg ((m:ℝ)-20)]
  have c : l^2 ≤ (2/9*(m:ℝ)^2)^2 := by
    simpa using pow_le_pow_left₀ (abs_nonneg _) hl 2
  have hd : 192*l^2*((m:ℝ)-7*L) ≤ 192*(2/9*(m:ℝ)^2)^2*((m:ℝ)/15) := by
    have hd : 0 ≤ (m:ℝ)-7*L := by linarith only [hl']
    have hd' : (m:ℝ)-7*L ≤ (m:ℝ)/15 := by linarith only [hj]
    gcongr
  linarith only [ha,hd,mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) b 2)
    hm'.le,pow_pos hm' 5]

end
end Mhd.Kyp.Hall.Model.Cycle.RadiusBound

import Navier.CyclicTail.Edge

/-! Uniform signed edge estimates outside a cube. -/

namespace Navier.CyclicTail

def Small (k : Wave) : Prop := ∀ i, (k i).natAbs < 7

instance (k : Wave) : Decidable (Small k) := by unfold Small; infer_instance

private theorem large_weight {k : Wave} {i : Fin 3} {r : ℕ} (h : r ≤ (k i).natAbs) :
    (r : ℝ) ^ 2 ≤ (weight k : ℝ) := by
  have hr : (r : ℤ) ≤ (k i).natAbs := by omega
  have hs := pow_le_pow_left₀ (Int.natCast_nonneg _) hr 2
  rw [Int.natAbs_sq] at hs
  exact_mod_cast hs.trans (component_le_weight k i)

private theorem far_cap {a b A B d : ℝ} (hA : 0 < A) (hB : 0 < B)
    (ha : A ≤ a) (hb : B ≤ b)
    (fit : A * B + 1 + A ^ 2 + B ^ 2 ≤ (A * B / d) ^ 2) :
    a * b + 1 + a ^ 2 + b ^ 2 ≤ (a * b / d) ^ 2 := by
  have ha₀ := hA.trans_le ha
  have hb₀ := hB.trans_le hb
  have hab := mul_le_mul ha hb hB.le ha₀.le
  apply le_of_mul_le_mul_right _ (sq_pos_of_pos (mul_pos hA hB))
  calc
    _ ≤ (A * B + 1 + A ^ 2 + B ^ 2) * (a * b) ^ 2 := by
      linear_combination a * b * (A * B) * hab + pow_le_pow_left₀ (by positivity) hab 2 +
        (A * a) ^ 2 * pow_le_pow_left₀ hB.le hb 2 + (B * b) ^ 2 * pow_le_pow_left₀ hA.le ha 2
    _ ≤ (A * B / d) ^ 2 * (a * b) ^ 2 := mul_le_mul_of_nonneg_right fit (sq_nonneg _)
    _ = _ := by ring

private theorem far_trace {a b x X y z d : ℝ} (ha₀ : 0 < a) (hb₀ : 0 < b)
    (cap : a * b + 1 + a ^ 2 + b ^ 2 ≤ (a * b / d) ^ 2)
    (ha' : a = x ^ 2 + (y ^ 2 + z ^ 2)) (hb' : b = X ^ 2 + (y ^ 2 + z ^ 2)) :
    (a * b + 1) * ((x + X) * y) ^ 2 + (a ^ 3 + b ^ 3) * z ^ 2 ≤
      a * b * (a * b / d) ^ 2 := by
  have hr : ((x + X) * y) ^ 2 ≤ a * b := by
    calc
      _ ≤ (x ^ 2 + y ^ 2) * (X ^ 2 + y ^ 2) := by linear_combination sq_nonneg (x * X - y ^ 2)
      _ ≤ a * b := mul_le_mul (by linarith only [ha', sq_nonneg z])
        (by linarith only [hb', sq_nonneg z]) (by positivity) ha₀.le
  have hza : z ^ 2 ≤ a := by linarith only [ha', sq_nonneg x, sq_nonneg y]
  have hzb : z ^ 2 ≤ b := by linarith only [hb', sq_nonneg X, sq_nonneg y]
  linear_combination (a * b + 1) * hr + a ^ 3 * hzb + b ^ 3 * hza + a * b * cap

/-- A shift from outside cube `r` retains squared lengths at least `(r+1)²`
and `r²` at its two ends. Test the trace cap at these lower bounds. -/
theorem far_edge_at (k : Wave) (j : Fin 3) (s : Bool) (u v : Vec)
    (hu : transverse k u) (hv : transverse (neighbor k j s) v)
    {r : ℕ} (hr : 3 ≤ r) (hk : ∃ i, r < (k i).natAbs) {d : ℝ} (hd : 0 < d)
    (fit : let A := ((r : ℝ) + 1) ^ 2
           let B := (r : ℝ) ^ 2
           A * B + 1 + A ^ 2 + B ^ 2 ≤ (A * B / d) ^ 2) :
    |(edge k j s u v + edge (neighbor k j s) j (!s) v u) / 2| ≤ 3 / (2 * d) * ‖u‖ * ‖v‖ := by
  obtain ⟨i, hi⟩ := hk
  let l := neighbor k j s
  have hi' : r ≤ (l i).natAbs := by
    unfold l neighbor sign
    split_ifs <;> omega
  let a := (weight k : ℝ)
  let b := (weight l : ℝ)
  let c := a * b / d
  have ha : ((r : ℝ) + 1) ^ 2 ≤ a := by
    simpa only [Nat.cast_add, Nat.cast_one] using large_weight (k := k) (i := i)
      (show r + 1 ≤ (k i).natAbs from hi)
  have hb : (r : ℝ) ^ 2 ≤ b := large_weight hi'
  have hr₀ : 0 < r := by omega
  have ha₀ : 0 < a := lt_of_lt_of_le (by positivity) ha
  have hb₀ : 0 < b := lt_of_lt_of_le (by positivity) hb
  have h₁ : l (j + 1) = k (j + 1) :=
    if_neg (show j + 1 ≠ j from (by decide : ∀ i : Fin 3, i + 1 ≠ i) j)
  have h₂ : l (j + 2) = k (j + 2) :=
    if_neg (show j + 2 ≠ j from (by decide : ∀ i : Fin 3, i + 2 ≠ i) j)
  have hb' := weight_cyclic l j
  rw [h₁, h₂] at hb'
  have cap := far_cap (by positivity) (by positivity) ha hb fit
  have htr := far_trace ha₀ hb₀ cap (weight_cyclic k j) hb'
  have hk' : tail k := ⟨i, by omega⟩
  have hl : tail l := ⟨i, by omega⟩
  refine (signed_edge k j s u v hu hv hk' hl c (by unfold c; positivity) ?_ ?_).trans_eq ?_
  · dsimp only
    push_cast
    apply htr.trans
    change a * b * c ^ 2 ≤ 2 * a * b * c ^ 2
    linarith only [show 0 ≤ a * b * c ^ 2 by positivity]
  · dsimp only
    push_cast
    apply (mul_le_mul_of_nonneg_right htr (sq_nonneg c)).trans
    apply le_add_of_le_of_nonneg _ (sq_nonneg _)
    change a * b * c ^ 2 * c ^ 2 ≤ a * b * c ^ 4
    exact le_of_eq (by ring)
  · change 3 * c / (2 * a * b) * ‖u‖ * ‖v‖ = _
    unfold c
    field_simp

/-- An omitted coordinate has size at least seven, hence at least six after any shift. -/
theorem far_edge (k : Wave) (j : Fin 3) (s : Bool) (u v : Vec)
    (hu : transverse k u) (hv : transverse (neighbor k j s) v) (hk : ¬Small k) :
    |(edge k j s u v + edge (neighbor k j s) j (!s) v u) / 2| ≤ 1 / 12 * ‖u‖ * ‖v‖ := by
  obtain ⟨i, hi⟩ := not_forall.mp hk
  rw [show (1 / 12 : ℝ) = 3 / (2 * 18) by norm_num]
  exact far_edge_at k j s u v hu hv (r := 6) (by decide) ⟨i, by omega⟩ (by norm_num) (by norm_num)

end Navier.CyclicTail

/-- info: 'Navier.CyclicTail.far_edge_at' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.CyclicTail.far_edge_at

/-- info: 'Navier.CyclicTail.far_edge' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.CyclicTail.far_edge

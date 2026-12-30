import Max.Hypotheses.PolyMax.Scratch.Diagonal.RayShiftSeparate

/-! # A common shift for all physical and anchor pairs

For every valid cone, one quartic grid choice separates all pairs
proportionally to their own relative distance. The denominator of
this bound includes n and one interpolation price. Repeated sites
give the trivial lower bound zero.
-/

namespace Max.Hypotheses.PolyMax.Scratch.Diagonal.RayShiftChoice

open RayRationalFrame RayShiftFrame RayShiftNodes RayShiftMetric RaySeriesFilter
set_option autoImplicit false
noncomputable section

variable {n : ℕ} {p : Fin n → Space} {f : Chart n} {x : Space} {β : ℝ}

def apart (p : Fin n → Space) (x : Space) (i j : Fin n) :=
  dist (p i) (p j) / (4096 * n * RayShiftGrid.price n * large p x i j)

def Chosen (p : Fin n → Space) (f : Chart n) (x : Space) (β : ℝ) :=
  Small β ∧ ∀ l m : Token n,
    apart p x l.1 m.1 ≤ |part (node p f β l x) (node p f β m x)|

theorem paid (n : ℕ) : 0 < RayShiftGrid.price n := by
  have hi := zero_lt_one.trans_le (RayShiftGrid.large n)
  unfold RayShiftGrid.price
  positivity

theorem nonneg (p : Fin n → Space) (x : Space) (i j : Fin n) : 0 ≤ apart p x i j := by
  have rp : 0 ≤ large p x i j := dist_nonneg.trans (le_max_left ..)
  have := paid n
  unfold apart
  positivity

variable [NeZero n]

theorem live (h : Fits p f x) (i j : Fin n) (ne : p i ≠ p j) : 0 < apart p x i j := by
  have rp := RayShiftMetric.positive h i j
  have pp := paid n
  have hn : 0 < (n:ℝ) := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne n)
  exact div_pos (dist_pos.mpr ne) (by positivity)

theorem part_le (h : Fits p f x) (sm : Small β) (l m : Token n) :
    |node p f β l x - node p f β m x| ≤ 2 * |part (node p f β l x) (node p f β m x)| := by
  obtain ⟨lo,hi⟩ := interval h sm m
  rw [part,abs_div,abs_of_pos (by positivity : 0 < 1 + |node p f β m x|),
    ← mul_div_assoc,le_div_iff₀ (by positivity),abs_of_pos
      (by linarith only [lo] : 0 < node p f β m x)]
  rw [mul_comm (2:ℝ)]
  exact mul_le_mul_of_nonneg_left (by linarith only [hi]) (abs_nonneg _)

theorem separate (h : Fits p f x) {j : Fin (RayShiftGrid.width n)} {l m : Token n}
    (good : RayShiftGrid.Good j (RayShiftSeparate.poly p f x l m)) :
    apart p x l.1 m.1 ≤
      |part (node p f (RayShiftGrid.point j) l x) (node p f (RayShiftGrid.point j) m x)| := by
  obtain ⟨k,hk⟩ := RayShiftMetric.recover h l.1 m.1
  obtain ⟨hz,ha⟩ := RayShiftSeparate.recover h good
  have hp := RayShiftMetric.positive h l.1 m.1
  have pp := paid n
  have hn : (1:ℝ) ≤ n := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr (NeZero.ne n)
  have factor := part_le h (RayShiftGrid.small j) l m
  rw [apart,div_le_iff₀ (by positivity)]
  let R := large p x l.1 m.1
  let B := 50 * RayShiftGrid.price n *
    |node p f (RayShiftGrid.point j) l x - node p f (RayShiftGrid.point j) m x|
  have bp : 0 ≤ B := by unfold B; positivity
  have rp : 0 < R := hp
  calc
    _ ≤ 9 * R * B + 24 * R * n * B :=
      hk.trans (add_le_add (mul_le_mul_of_nonneg_left (ha k) (by positivity))
        (mul_le_mul_of_nonneg_left hz (by positivity)))
    _ ≤ 33 * R * n * B := by
      linarith only [mul_le_mul_of_nonneg_left hn (mul_nonneg rp.le bp)]
    _ ≤ 33 * R * n * (50 * RayShiftGrid.price n *
        (2 * |part (node p f (RayShiftGrid.point j) l x)
          (node p f (RayShiftGrid.point j) m x)|)) := by
      unfold B
      gcongr
    _ = |part (node p f (RayShiftGrid.point j) l x)
          (node p f (RayShiftGrid.point j) m x)| * (3300 * n * RayShiftGrid.price n * R) := by
      ring
    _ ≤ _ := by
      change _ ≤ _ * (4096 * n * RayShiftGrid.price n * R)
      gcongr
      norm_num

theorem common (h : Fits p f x) :
    ∃ j : Fin (RayShiftGrid.width n), Chosen p f x (RayShiftGrid.point j) := by
  let P (a : Token n × Token n) := RayShiftSeparate.poly p f x a.1 a.2
  have budget : Fintype.card (Token n × Token n) ≤ 4*n^2 := by
    simp only [Token,Fintype.card_prod,Fintype.card_bool,Fintype.card_fin]
    exact le_of_eq (by ring)
  obtain ⟨j,all⟩ := RayShiftGrid.simultaneous budget P (by intro; rfl)
  exact ⟨j,RayShiftGrid.small j,fun l m => separate h (all (l,m))⟩

end
end Max.Hypotheses.PolyMax.Scratch.Diagonal.RayShiftChoice

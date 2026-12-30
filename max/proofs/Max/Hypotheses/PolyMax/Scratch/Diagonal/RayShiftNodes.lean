import Max.Hypotheses.PolyMax.Scratch.Diagonal.RayShiftMetric

/-! # Physical and anchor nodes for the same signed atom

The two nodes individually stay inside a compact interval for
inverse-cube series. Their difference recovers the factor of
nearest distance that is small at remote sources.
-/

namespace Max.Hypotheses.PolyMax.Scratch.Diagonal.RayShiftNodes

open RayRationalFrame RayShiftFrame
set_option autoImplicit false
noncomputable section

abbrev Token (n : ℕ) := Fin n × Bool

variable {n : ℕ} {p : Fin n → Space} {f : Chart n} {x : Space} {β : ℝ}

def rate (p : Fin n → Space) (f : Chart n) (l : Token n) (x : Space) :=
  if l.2 then dist x (p l.1) / H p f l.1 x else 1

def span (p : Fin n → Space) (f : Chart n) (β : ℝ) (i : Fin n) (x : Space) :=
  factor p f β i x * H p f i x

def node (p : Fin n → Space) (f : Chart n) (β : ℝ) (l : Token n) (x : Space) :=
  1 - (rate p f l x / factor p f β l.1 x)^2

theorem rpos (h : Fits p f x) (i : Fin n) : 0 < dist x (p i) :=
  h.pos.trans_le (h.lower.trans (h.near i))

theorem rate_le (h : Fits p f x) (l : Token n) :
    2/9 ≤ rate p f l x ∧ rate p f l x ≤ 1 := by
  rw [rate]
  split
  · rw [le_div_iff₀ (positive h.pos _),div_le_iff₀ (positive h.pos _)]
    constructor <;> linarith only [(bounds h l.1).1,(bounds h l.1).2]
  norm_num

variable [NeZero n]

theorem margin (pos : 0 < height p f x) (sm : Small β) (i : Fin n) :
    65/64 ≤ factor p f β i x := by
  have hi := shrink sm (radial_le pos i) (shrink sm (axis_le pos i 0)
    (shrink sm (axis_le pos i 1) ((axis_le pos i 2).trans (by norm_num))))
  have b := mul_le_mul ((abs_of_nonneg sm.1).trans_le sm.2) hi (abs_nonneg _) (by norm_num)
  rw [← abs_mul] at b
  rw [factor]
  linarith only [(abs_le.mp b).1]

theorem fpos (pos : 0 < height p f x) (sm : Small β) (i : Fin n) :
    0 < factor p f β i x := zero_lt_one.trans (factor_le pos sm i).1

theorem spos (pos : 0 < height p f x) (sm : Small β) (i : Fin n) :
    0 < span p f β i x := mul_pos (fpos pos sm i) (positive pos i)

theorem span_le (h : Fits p f x) (sm : Small β) (i : Fin n) :
    span p f β i x ≤ 5 * dist x (p i) := by
  rw [span]
  exact (mul_le_mul (factor_le h.pos sm i).2 (bounds h i).2
    (positive h.pos i).le (by norm_num)).trans_eq (by ring)

theorem fraction (h : Fits p f x) (sm : Small β) (l : Token n) :
    1/5 ≤ rate p f l x / factor p f β l.1 x ∧
      rate p f l x / factor p f β l.1 x ≤ 64/65 := by
  rw [le_div_iff₀ (fpos h.pos sm _),div_le_iff₀ (fpos h.pos sm _)]
  constructor
  · linarith only [(rate_le h l).1,(factor_le h.pos sm l.1).2]
  linarith only [(rate_le h l).2,margin h.pos sm l.1]

theorem interval (h : Fits p f x) (sm : Small β) (l : Token n) :
    1/64 ≤ node p f β l x ∧ node p f β l x ≤ 24/25 := by
  obtain ⟨lo,hi⟩ := fraction h sm l
  rw [node]
  constructor
  · linarith only [pow_le_pow_left₀ (by linarith only [lo]) hi 2]
  linarith only [pow_le_pow_left₀ (by norm_num) lo 2]

def diff (p : Fin n → Space) (f : Chart n) (β : ℝ) (i : Fin n) (x : Space) :=
  node p f β (i,true) x - node p f β (i,false) x

theorem exact (pos : 0 < height p f x) (sm : Small β) (i : Fin n) :
    span p f β i x * diff p f β i x =
      (H p f i x - dist x (p i)) * (1 + dist x (p i) / H p f i x) /
        factor p f β i x := by
  simp only [diff,node,rate,span,if_true,Bool.false_eq_true,if_false]
  have u := positive pos i
  have v := fpos pos sm i
  field_simp
  ring

theorem offset (h : Fits p f x) (sm : Small β) (i : Fin n) :
    dist x (p f.1) ≤ 8 * span p f β i x * diff p f β i x ∧
      span p f β i x * diff p f β i x ≤ 9 * dist x (p f.1) := by
  have l := lengths h i
  have m := factor_le h.pos sm i
  have hp := h.pos
  have rp := rpos h i
  have sp := positive h.pos i
  have u : 0 ≤ H p f i x - dist x (p i) := (bounds h i).1.le |> sub_nonneg.mpr
  rw [mul_assoc,exact h.pos sm i]
  constructor
  · rw [← mul_div_assoc,le_div_iff₀ (fpos h.pos sm i)]
    have a := mul_le_mul_of_nonneg_left m.2 (dist_nonneg (x := x) (y := p f.1))
    have b := mul_le_mul_of_nonneg_left
      (le_add_of_nonneg_right (div_nonneg rp.le sp.le) : (1 : ℝ) ≤ _) u
    linarith only [a,b,h.upper,l.1,hp]
  rw [div_le_iff₀ (fpos h.pos sm i)]
  have a := le_mul_of_one_le_right (by positivity : 0 ≤ 9 * dist x (p f.1)) m.1.le
  have b := mul_le_mul_of_nonneg_left
    (add_le_add_right (div_le_one sp |>.mpr (bounds h i).1.le) 1) u
  linarith only [a,b,h.lower,l.2]

end
end Max.Hypotheses.PolyMax.Scratch.Diagonal.RayShiftNodes

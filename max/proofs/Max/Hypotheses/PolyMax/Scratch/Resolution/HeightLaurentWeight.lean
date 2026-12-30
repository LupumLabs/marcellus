import Max.Hypotheses.PolyMax.Scratch.Resolution.HeightLaurentMatrix

/-! # The cost of a separated family of sources

Use the exterior slope at the centre as a reference. The interior
sources are charged at their worst permitted scale U. When this sum
does not exceed the reference, the secant entries cost at most 2^16
times the actual unsigned slope at the anchor.
-/

namespace Max.Hypotheses.PolyMax.Scratch.Resolution.HeightLaurentWeight

open HeightLaurentCost HeightLaurentPoint HeightLaurentChord HeightLaurentMatrix
open Electrostatics Conditioned Finset

set_option autoImplicit false
noncomputable section

variable {ι : Type} [Fintype ι] {v : ι → Space} {z : ι → ℝ} {U T : ℝ} {c a : Space}
  {n : ℕ} {p : Fin n → Space} {q : Fin n → ℝ}

def innerWeight (c a : Space) (U b : ℝ) :=
  if dist c a ≤ U/1024 then |b| / U^3 else 0

def outerWeight (c a : Space) (U b : ℝ) :=
  if dist c a ≤ U/1024 then 0 else |b| / dist c a^3

def interior (p : Fin n → Space) (q : Fin n → ℝ) (c : Space) (U : ℝ) :=
  ∑ l, innerWeight c (p l) U (q l)

def exterior (p : Fin n → Space) (q : Fin n → ℝ) (c : Space) (U : ℝ) :=
  ∑ l, outerWeight c (p l) U (q l)

def Clear (p : Fin n → Space) (c : Space) (U T : ℝ) :=
  ∀ l, ¬ dist c (p l) ≤ U/1024 → 128*T ≤ dist c (p l)

theorem range (h : Cone v z U T) (c : Space) (i : ι) : dist (point c T v i) c ≤ 2*T := by
  rw [outside,dist_eq_norm,add_sub_cancel_left,norm_smul,Real.norm_eq_abs,abs_of_pos h.upper]
  exact (mul_le_mul_of_nonneg_left (norm_box (outer_box h) i) h.upper.le).trans_eq (mul_comm ..)

theorem far (h : Cone v z U T) (high : 128*T ≤ dist c a) (b : ι) :
    64*T ≤ dist (point c T v b) a ∧ dist (point c T v b) a ≤ 2*dist c a := by
  have d := range h c b
  constructor
  · linarith [dist_triangle_left c a (point c T v b),h.upper]
  linarith [dist_triangle (point c T v b) c a,h.upper]

theorem compare (h : Cone v z U T) (split : Clear p c U T) (q : Fin n → ℝ) (b : ι) :
    exterior p q c U ≤ 8 * slope p q (point c T v b) := by
  rw [exterior,Conditioned.slope,mul_sum]
  apply sum_le_sum
  intro l _
  rw [outerWeight]
  split
  · positivity
  rename_i out
  obtain ⟨lo,hi⟩ := far h (split l out) b
  have d := h.upper
  have pos : 0 < dist (point c T v b) (p l) := by linarith
  have cmp := div_le_div_of_nonneg_left (abs_nonneg (q l))
    (by positivity) (pow_le_pow_left₀ dist_nonneg hi 3)
  rw [mul_pow,div_mul_eq_div_div] at cmp
  rw [← div_le_iff₀' (by norm_num : (0:ℝ) < 8)]
  exact (div_right_comm ..).le.trans (by norm_num at cmp; exact cmp)

theorem single (h : Cone v z U T) (sep : ¬ dist c a ≤ U/1024 → 128*T ≤ dist c a)
    (b : ι) (u : ℝ) (j k : Fin 3) :
    Multiplier v z (fun i => u * transfer c a U T v z b i j k)
      (4096*innerWeight c a U u + 56*(|u| / dist (point c T v b) a^3)) := by
  by_cases near : dist c a ≤ U/1024
  · simp only [transfer,if_pos near,Matrix.of_apply,innerWeight]
    refine ((HeightLaurentSource.inner_cost h near b j k).scale u).mono ?_
    rw [show |u| * (4096/U^3) = 4096*(|u| / U^3) by ring]
    exact le_add_of_nonneg_right (by positivity)
  simp only [transfer,if_neg near,innerWeight,mul_zero,zero_add]
  have lo := (far h (sep near) b).1
  rw [dist_eq_norm] at lo ⊢
  refine ((HeightLaurentSecant.bounded (outer_box h) (outer_cost v z) b h.upper lo j k).scale
    u).mono (le_of_eq (by ring))

theorem entries (h : Cone v z U T) (split : Clear p c U T)
    (weak : interior p q c U ≤ exterior p q c U) (b : ι) (j k : Fin 3) :
    Multiplier v z (fun i => mat p q c U T v z b i j k)
      (2^16 * slope p q (point c T v b)) := by
  have all := collect fun l => single h (split l) b (q l) j k
  rw [sum_add_distrib,← mul_sum,← mul_sum] at all
  refine all.mono ?_
  have nonnegative : 0 ≤ slope p q (point c T v b) := by unfold Conditioned.slope; positivity
  change 4096*interior p q c U + 56*slope p q (point c T v b) ≤ _
  linarith only [weak,compare h split q b,nonnegative]

end
end Max.Hypotheses.PolyMax.Scratch.Resolution.HeightLaurentWeight

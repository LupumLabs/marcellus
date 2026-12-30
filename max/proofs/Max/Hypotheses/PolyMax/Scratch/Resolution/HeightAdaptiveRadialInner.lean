import Max.Hypotheses.PolyMax.Scratch.Resolution.HeightAdaptiveRadial

/-! # Joint bounds for the interior family

Use an explicit support condition, so labels switched off at coincident
sites do not acquire artificial geometric conditions. The multiplier
is charged only against the absolute mass of the whole family.
-/

namespace Max.Hypotheses.PolyMax.Scratch.Resolution.HeightAdaptiveRadialInner

open Electrostatics Conditioned HeightLaurentCost HeightLaurentPoint HeightLaurentMatrix
open HeightLaurentChord HeightAdaptiveRadial Finset

set_option autoImplicit false
noncomputable section

variable {ι : Type} {v : ι → Space} {z : ι → ℝ} {U T : ℝ} {c : Space}
  {n : ℕ} {p : Fin n → Space} {q : Fin n → ℝ}

def Near (p : Fin n → Space) (q : Fin n → ℝ) (c : Space) (U : ℝ) :=
  ∀ l, q l ≠ 0 → dist c (p l) ≤ U/1024

def Far (p : Fin n → Space) (q : Fin n → ℝ) (c : Space) (T : ℝ) :=
  ∀ l, q l ≠ 0 → 128*T ≤ dist c (p l)

def mass (q : Fin n → ℝ) := ∑ l, |q l|

def adjusted (p : Fin n → Space) (q : Fin n → ℝ) (c : Space)
    (U T : ℝ) (v : ι → Space) (z : ι → ℝ) (b i : ι) (j k : Fin 3) :=
  time T v i ^ 3 * mat p q c U T v z b i j k +
    factor (time T v i) (time T v b) k * field p q (point c T v b) j

theorem nonnegative (q : Fin n → ℝ) : 0 ≤ mass q := sum_nonneg fun _ _ => abs_nonneg _

theorem fields (p : Fin n → Space) (q : Fin n → ℝ) (x : Space) (j : Fin 3) :
    field p q x j = ∑ l, q l * HeightLaurentSecant.field (x-p l) j := by
  simp only [field,weight,WithLp.ofLp_sum,Finset.sum_apply,PiLp.smul_apply,
    smul_eq_mul,dist_eq_norm,HeightLaurentSecant.field]
  exact sum_congr rfl fun _ _ => by ring

theorem add (p : Fin n → Space) (q r : Fin n → ℝ) (x : Space) :
    field p (q+r) x = field p q x + field p r x := by
  ext j
  simp only [PiLp.add_apply,fields,Pi.add_apply,add_mul,sum_add_distrib]

theorem join (p : Fin n → Space) (q r : Fin n → ℝ) (c : Space)
    (U T : ℝ) (v : ι → Space) (z : ι → ℝ) (b i : ι) (j k : Fin 3) :
    adjusted p (q+r) c U T v z b i j k =
      adjusted p q c U T v z b i j k + adjusted p r c U T v z b i j k := by
  simp only [adjusted,mat,Matrix.of_apply,Pi.add_apply,add_mul,sum_add_distrib,add,
    PiLp.add_apply]
  ring

variable [Fintype ι]

theorem force (h : Cone v z U T) (near : Near p q c U) (b : ι) (j : Fin 3) :
    time T v b ^ 2 * |field p q (point c T v b) j| ≤ 16 * mass q := by
  rw [fields,mass,mul_sum]
  apply (mul_le_mul_of_nonneg_left (abs_sum_le_sum_abs ..) (sq_nonneg _)).trans
  rw [mul_sum]
  apply sum_le_sum
  intro l _
  by_cases nz : q l = 0
  · simp [nz]
  obtain ⟨lo,hi⟩ := inner_norm h (near l nz) b
  rw [abs_mul,mul_left_comm,← abs_of_nonneg (sq_nonneg (time T v b)),← abs_mul,inside h,
    HeightLaurentSecant.rescale (h.at_time b),
    mul_inv_cancel_left₀ (pow_ne_zero _ (h.at_time b).ne'),
    mul_comm]
  exact mul_le_mul_of_nonneg_right (HeightLaurentSource.norm_field lo hi j) (abs_nonneg _)

theorem compare (h : Cone v z U T) (near : Near p q c U) (b : ι) :
    mass q ≤ 8 * time T v b ^ 3 * slope p q (point c T v b) := by
  rw [mass,Conditioned.slope,mul_sum]
  apply sum_le_sum
  intro l _
  by_cases nz : q l = 0
  · simp [nz]
  obtain ⟨lo,hi⟩ := inner_norm h (near l nz) b
  have sp := h.at_time b
  have pos : 0 < ‖inner c (p l) U v z b‖ := by linarith
  rw [dist_eq_norm,inside h,norm_smul,Real.norm_eq_abs,abs_of_pos sp,← mul_div_assoc,
    le_div_iff₀ (by positivity),mul_pow]
  have high := pow_le_pow_left₀ (norm_nonneg _) hi 3
  linarith only [mul_le_mul_of_nonneg_left high
    (by positivity : 0 ≤ |q l| * time T v b ^ 3)]


theorem entries (h : Cone v z U T) (near : Near p q c U) (b : ι) (j k : Fin 3) :
    Multiplier v z (fun i => adjusted p q c U T v z b i j k) (4096*mass q) := by
  have each (l : Fin n) : Multiplier v z (fun i => q l *
      (time T v i ^ 3 * transfer c (p l) U T v z b i j k +
      factor (time T v i) (time T v b) k * HeightLaurentSecant.field (point c T v b - p l) j))
      (4096*|q l|) := by
    by_cases nz : q l = 0
    · simpa [nz] using literal v z 0
    rw [mul_comm]
    exact (interior_cost h (near l nz) b j k).scale _
  rw [mass,mul_sum]
  refine (collect each).congr fun i => ?_
  simp only [adjusted,mat,Matrix.of_apply,fields,mul_sum,← sum_add_distrib]
  exact sum_congr rfl fun _ _ => by ring

end
end Max.Hypotheses.PolyMax.Scratch.Resolution.HeightAdaptiveRadialInner

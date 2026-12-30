import Max.Hypotheses.PolyMax.Scratch.Resolution.HeightLaurentRank
import Max.Hypotheses.PolyMax.Scratch.Resolution.HeightMomentFrame

/-! # Coordinates for one narrow cone

The three independent parameters are t/T and 1024 times the two
transverse slopes. The extra generator is U/t. The outer normalized
displacement from the centre is bounded in the moment norm. For
a site within U/1024 of the centre, the displacement divided by t
instead lies in a small box about the first unit vector.
-/

namespace Max.Hypotheses.PolyMax.Scratch.Resolution.HeightLaurentPoint

open BranchFlatMoment HeightLaurentCost Finset

set_option autoImplicit false
noncomputable section

variable {ι : Type} {v : ι → Space} {z : ι → ℝ} {U T : ℝ} {c a : Space}

structure Cone (v : ι → Space) (z : ι → ℝ) (U T : ℝ) : Prop where
  lower : 0 < U
  upper : 0 < T
  pos : ∀ i, 0 < v i 0
  box : UnitBox v
  small : ∀ i, |z i| ≤ 1
  link : ∀ i, z i * v i 0 = U / T

def dir (w : Space) : Space :=
  WithLp.toLp 2 fun j => if j = 0 then 1 else (1024:ℝ)⁻¹ * w j

def time (T : ℝ) (v : ι → Space) (i : ι) := T * v i 0

def point (c : Space) (T : ℝ) (v : ι → Space) (i : ι) :=
  c + time T v i • dir (v i)

def outer (v : ι → Space) (i : ι) := v i 0 • dir (v i)

def inner (c a : Space) (U : ℝ) (v : ι → Space) (z : ι → ℝ) (i : ι) :=
  dir (v i) + (z i / U) • (c-a)

def narrow (c a : Space) (U : ℝ) (v : ι → Space) (z : ι → ℝ) (i : ι) :=
  (256:ℝ) • (inner c a U v z i - HeightMomentFrame.axis)

theorem Cone.at_time (h : Cone v z U T) (i : ι) : 0 < time T v i := mul_pos h.upper (h.pos i)

theorem Cone.ratio (h : Cone v z U T) (i : ι) : z i * time T v i = U := by
  rw [time,mul_left_comm,h.link,mul_div_cancel₀ _ h.upper.ne']

theorem axial (c : Space) (T : ℝ) (v : ι → Space) (i : ι) :
    point c T v i 0 = c 0 + time T v i := by
  simp [point,dir]

theorem outside (c : Space) (T : ℝ) (v : ι → Space) (i : ι) :
    point c T v i = c + T • outer v i := by rw [point,time,outer,smul_smul]

theorem inside (h : Cone v z U T) (c a : Space) (i : ι) :
    point c T v i - a = time T v i • inner c a U v z i := by
  have t : time T v i * (z i / U) = 1 := by
    rw [← mul_div_assoc,mul_comm,h.ratio,div_self h.lower.ne']
  rw [point,inner,smul_add,smul_smul,t,one_smul]
  abel

theorem chart (c a : Space) (U : ℝ) (v : ι → Space) (z : ι → ℝ) (i : ι) :
    inner c a U v z i = HeightMomentFrame.axis + (1/256:ℝ) • narrow c a U v z i := by
  rw [narrow,smul_smul,show (1/256:ℝ)*256 = 1 by norm_num,one_smul,add_sub_cancel]

theorem norm_box {w : ι → Space} (box : UnitBox w) (i : ι) : ‖w i‖ ≤ 2 := by
  have bd := sum_le_sum (s := univ) fun k _ => pow_le_pow_left₀ (abs_nonneg _) (box i k) 2
  simp only [sq_abs,← EuclideanSpace.real_norm_sq_eq,one_pow,sum_const,card_univ,
    Fintype.card_fin,nsmul_eq_mul,Nat.cast_ofNat,mul_one] at bd
  nlinarith

variable [Fintype ι]

theorem value {A : ℝ} {f : ι → ℝ} (h : Cone v z U T) (bound : Multiplier v z f A)
    (i : ι) : |f i| ≤ A := by
  classical
  let b (j : ι) : ℝ := if i = j then 1 else 0
  have test : Test v z b 1 := by
    simpa [b,apply_ite abs] using HeightLaurentCost.bounded h.box h.small b
  simpa [moment,b,mon_zero] using (bound.control zero_le_one test).base 0

theorem dir_cost (v : ι → Space) (z : ι → ℝ) (j : Fin 3) :
    Multiplier v z (fun i => dir (v i) j) 1 := by
  by_cases e : j = 0
  · simpa [dir,e] using literal v z 1
  simpa [dir,e] using ((HeightLaurentCost.axis v z j).scale (1024:ℝ)⁻¹).mono
    (show |(1024:ℝ)⁻¹| * 1 ≤ 1 by norm_num)

theorem outer_cost (v : ι → Space) (z : ι → ℝ) (j : Fin 3) :
    Multiplier v z (fun i => outer v i j) 1 := by
  simpa only [one_mul,outer,PiLp.smul_apply,smul_eq_mul] using
    (HeightLaurentCost.axis v z 0).mul (dir_cost v z j)

theorem outer_box (h : Cone v z U T) : UnitBox (outer v) :=
  fun i j => value h (outer_cost v z j) i

theorem narrow_cost (h : Cone v z U T) (near : dist c a ≤ U/1024) (j : Fin 3) :
    Multiplier v z (fun i => narrow c a U v z i j) 1 := by
  have up := h.lower
  have high : |(c-a) j/U| ≤ 1/1024 := by
    rw [abs_div,abs_of_pos up,div_le_iff₀ up,← Real.norm_eq_abs]
    exact (PiLp.norm_apply_le _ _).trans (by rw [← dist_eq_norm]; linarith)
  have low : Multiplier v z (fun i => dir (v i) j - HeightMomentFrame.axis j) (1/1024) := by
    by_cases e : j = 0
    · simpa [dir,e,HeightMomentFrame.axis] using (literal v z 0).mono
        (show |(0:ℝ)| ≤ 1/1024 by norm_num)
    simpa [dir,e,HeightMomentFrame.axis] using (HeightLaurentCost.axis v z j).scale (1024:ℝ)⁻¹
  refine (((low.add ((extra v z).scale ((c-a) j/U))).scale 256).mono ?_).congr ?_
  · rw [abs_of_pos (by norm_num : (0:ℝ) < 256)]
    linarith
  intro i
  simp only [narrow,inner,PiLp.smul_apply,smul_eq_mul,PiLp.sub_apply,PiLp.add_apply]
  ring

theorem narrow_box (h : Cone v z U T) (near : dist c a ≤ U/1024) :
    UnitBox (narrow c a U v z) := fun i j => value h (narrow_cost h near j) i

theorem inner_norm (h : Cone v z U T) (near : dist c a ≤ U/1024) (i : ι) :
    1/2 ≤ ‖inner c a U v z i‖ ∧ ‖inner c a U v z i‖ ≤ 2 := by
  have close : ‖inner c a U v z i - HeightMomentFrame.axis‖ ≤ 1/2 := by
    have b := norm_box (narrow_box h near) i
    rw [narrow,norm_smul,Real.norm_eq_abs,abs_of_pos (by norm_num : (0:ℝ) < 256)] at b
    linarith
  have e := abs_le.mp ((abs_norm_sub_norm_le _ _).trans close)
  simp [HeightMomentFrame.axis] at e
  constructor <;> linarith

end
end Max.Hypotheses.PolyMax.Scratch.Resolution.HeightLaurentPoint

import Max.Hypotheses.PolyMax.Scratch.Diagonal.RayCompass
import Max.Hypotheses.PolyMax.Resolution.SplitScale

/-! # Normalizing every Coulomb term in one nearest-site cone

The signed largest coordinate t is between half the nearest distance
and that distance. Adding 3t to each intersite distance gives a separate
affine denominator h. Every actual observation distance then lies
between h/5 and h, strictly below h. The same formulas work throughout
arbitrarily long cones and with coincident source labels.
-/

namespace Max.Hypotheses.PolyMax.Scratch.Diagonal.RayRationalFrame

open Resolution.SplitScale RayCoordinate Finset
set_option autoImplicit false
noncomputable section

abbrev Chart (n : ℕ) := Fin n × Fin 3 × Bool

variable {n : ℕ} {p : Fin n → Space} {x : Space} {f : Chart n}

def height (p : Fin n → Space) (f : Chart n) (x : Space) :=
  RayDial.sign f.2.2 * (x-p f.1) f.2.1

def lengthAt (p : Fin n → Space) (f : Chart n) (j : Fin n) (x : Space) :=
  dist (p f.1) (p j) + 3 * height p f x

def scale (p : Fin n → Space) (f : Chart n) (j : Fin n) (x : Space) :=
  height p f x / lengthAt p f j x

def angle (p : Fin n → Space) (f : Chart n) (k : Fin 3) (x : Space) :=
  (x-p f.1) k / height p f x

def defect (p : Fin n → Space) (f : Chart n) (j : Fin n) (x : Space) :=
  1 - dist x (p j)^2 / lengthAt p f j x ^ 2

structure Fits (p : Fin n → Space) (f : Chart n) (x : Space) : Prop where
  pos : 0 < height p f x
  near : ∀ j, dist x (p f.1) ≤ dist x (p j)
  lower : height p f x ≤ dist x (p f.1)
  upper : dist x (p f.1) ≤ 2 * height p f x
  accept : ∀ k, |(x-p f.1) k| ≤ height p f x

theorem select [NeZero n] (off : ∀ i, x ≠ p i) : ∃ f, Fits p f x := by
  obtain ⟨i,_,hi⟩ := exists_mem_eq_inf' univ_nonempty fun i => dist x (p i)
  obtain ⟨C⟩ := exists_frame off (fun _ => 1) i
  let f : Chart n := (i,C.k i,RayDial.slot (coord p x C.k i))
  have eq : height p f x = |coord p x C.k i| := RayDial.signed _
  have g : gap p x = dist x (p i) := hi
  refine ⟨f,eq.symm ▸ abs_pos.mpr (C.nz i),?_,eq.trans_le (RayCoordinate.upper C i),?_,?_⟩
  · intro j
    exact g.symm.trans_le (nearest p x j)
  · rw [eq]
    apply le_of_sq_le_sq _ (by positivity)
    rw [mul_pow,sq_abs]
    exact (RayCoordinate.lower C i).trans (mul_le_mul_of_nonneg_right
      (by norm_num : (3:ℝ) ≤ 2^2) (sq_nonneg _))
  intro k
  exact (C.big i k).trans_eq eq.symm

theorem length_pos (pos : 0 < height p f x) (j : Fin n) : 0 < lengthAt p f j x := by
  unfold lengthAt
  positivity

theorem bound (h : Fits p f x) (j : Fin n) :
    dist x (p j) < lengthAt p f j x ∧ lengthAt p f j x ≤ 5 * dist x (p j) := by
  rw [lengthAt]
  constructor
  · linarith only [dist_triangle x (p f.1) (p j),h.pos,h.upper]
  linarith only [dist_triangle_left (p f.1) (p j) x,h.lower,h.near j]

theorem inside (h : Fits p f x) (j : Fin n) :
    0 < defect p f j x ∧ defect p f j x ≤ 24/25 := by
  have a := bound h j
  have hp := length_pos h.pos j
  have dp : 0 ≤ dist x (p j) := dist_nonneg
  rw [defect]
  constructor
  · rw [sub_pos,div_lt_one (by positivity)]
    exact pow_lt_pow_left₀ a.1 dp (by decide)
  have lo : 1/25 ≤ dist x (p j)^2 / lengthAt p f j x^2 := by
    rw [le_div_iff₀ (by positivity)]
    linarith only [pow_le_pow_left₀ hp.le a.2 2]
  linarith only [lo]

theorem angle_le (h : Fits p f x) (k : Fin 3) : |angle p f k x| ≤ 1 := by
  rw [angle,abs_div,abs_of_pos h.pos]
  exact (div_le_one h.pos).mpr (h.accept k)

theorem scale_le (h : Fits p f x) (j : Fin n) : |scale p f j x| ≤ 1 := by
  have hp := length_pos h.pos j
  rw [scale,abs_div,abs_of_pos h.pos,abs_of_pos hp]
  exact (div_le_one hp).mpr (h.lower.trans ((h.near j).trans (bound h j).1.le))

end
end Max.Hypotheses.PolyMax.Scratch.Diagonal.RayRationalFrame

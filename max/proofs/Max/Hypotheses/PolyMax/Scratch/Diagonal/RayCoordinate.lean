import Max.Hypotheses.PolyMax.Scratch.Diagonal.RayWedge

/-! # A bounded affine ratio frame for Coulomb fields

Choose one largest displacement coordinate for each site, and a reference
maximizing the corresponding inverse-square amplitude. Relative weights
are then squares of bounded affine ratios. All choices are pointwise.
Only the polynomial-size list of possible scalar readings is fixed.
-/

namespace Max.Hypotheses.PolyMax.Scratch.Diagonal.RayCoordinate

open RaySurface RayRatio Finset
set_option autoImplicit false
noncomputable section

variable {n : ℕ} {p : Fin n → Space} {q : Fin n → ℝ} {x : Space}

abbrev Slot (n : ℕ) := Fin n × Fin 3
abbrev Index (n : ℕ) := Slot n × Slot n

def scale (q : Fin n → ℝ) (i j : Fin n) := Real.sqrt (|q j| / |q i|)

def table (p : Fin n → Space) (q : Fin n → ℝ) (u : Index n) : Frac :=
  ⟨scale q u.1.1 u.2.1 • EuclideanSpace.proj u.1.2,EuclideanSpace.proj u.2.2,
    p u.1.1,p u.2.1⟩

def coord (p : Fin n → Space) (x : Space) (k : Fin n → Fin 3) (i : Fin n) :=
  (x-p i) (k i)

def amp (p : Fin n → Space) (q : Fin n → ℝ) (x : Space) (i : Fin n) :=
  |q i| / dist x (p i)^2

def size (p : Fin n → Space) (q : Fin n → ℝ) (x : Space) (k : Fin n → Fin 3) (i : Fin n) :=
  |q i| / coord p x k i ^ 2

structure Frame (p : Fin n → Space) (q : Fin n → ℝ) (x : Space) where
  k : Fin n → Fin 3
  a : Fin n
  nz : ∀ i, coord p x k i ≠ 0
  big : ∀ i j, |(x-p i) j| ≤ |coord p x k i|
  largest : ∀ i, size p q x k i ≤ size p q x k a

theorem exists_frame (off : ∀ i, x ≠ p i) (q : Fin n → ℝ) (i : Fin n) :
    Nonempty (Frame p q x) := by
  have pick (i : Fin n) := exists_max_image univ (fun j => |(x-p i) j|) univ_nonempty
  choose k _ hi using pick
  have big (i j) : |(x-p i) j| ≤ |coord p x k i| := hi i j (mem_univ _)
  have nz (i) : coord p x k i ≠ 0 := by
    intro h
    apply sub_ne_zero.mpr (off i)
    ext j
    exact abs_nonpos_iff.mp ((big i j).trans_eq (by rw [h,abs_zero]))
  obtain ⟨a,_,ha⟩ := exists_max_image univ (size p q x k) ⟨i,mem_univ _⟩
  exact ⟨k,a,nz,big,fun j => ha j (mem_univ _)⟩

def side (C : Frame p q x) (i : Fin n) (h : Fin 3) : Index n := ((i,h),(i,C.k i))
def link (C : Frame p q x) (i : Fin n) : Index n := ((C.a,C.k C.a),(i,C.k i))

def ratio (C : Frame p q x) (i : Fin n) := read (table p q (link C i)) x

variable (C : Frame p q x) (i : Fin n)

theorem upper : |coord p x C.k i| ≤ dist x (p i) := by
  rw [dist_eq_norm,← Real.norm_eq_abs]
  exact PiLp.norm_apply_le _ _

theorem lower : dist x (p i)^2 ≤ 3 * coord p x C.k i ^ 2 := by
  have h (j) := sq_le_sq.mpr (C.big i j)
  rw [dist_eq_norm,EuclideanSpace.norm_sq_eq,Fin.sum_univ_three]
  simp only [Real.norm_eq_abs,sq_abs]
  linarith only [h 0,h 1,h 2]

theorem compare (off : ∀ i, x ≠ p i) :
    amp p q x i ≤ size p q x C.k i ∧ size p q x C.k i ≤ 3 * amp p q x i := by
  have nz := sq_pos_of_ne_zero (C.nz i)
  have d := dist_pos.mpr (off i)
  unfold amp size
  constructor
  · exact div_le_div_of_nonneg_left (abs_nonneg _) nz
      ((sq_abs _).symm.trans_le (pow_le_pow_left₀ (abs_nonneg _) (upper C i) 2))
  rw [← mul_div_assoc,div_le_div_iff₀ nz (pow_pos d _)]
  linarith only [mul_le_mul_of_nonneg_left (lower C i) (abs_nonneg (q i))]

theorem self_scale (live : q i ≠ 0) : scale q i i = 1 := by
  rw [scale,div_self (abs_ne_zero.mpr live),Real.sqrt_one]

theorem side_eq (live : q i ≠ 0) (h : Fin 3) :
    read (table p q (side C i h)) x = (x-p i) h / coord p x C.k i := by
  change scale q i i * (x-p i) h / coord p x C.k i = _
  rw [self_scale i live,one_mul]

theorem side_ok (live : q i ≠ 0) (h : Fin 3) : Valid (table p q (side C i h)) x := by
  refine ⟨C.nz i,?_⟩
  rw [side_eq C i live,abs_div]
  exact (div_le_one (abs_pos.mpr (C.nz i))).mpr (C.big i h)

theorem square (live : ∀ i, q i ≠ 0) :
    ratio C i ^ 2 * size p q x C.k C.a = size p q x C.k i := by
  have hi := C.nz i
  have ha := C.nz C.a
  have pos := abs_pos.mpr (live C.a)
  change (scale q C.a i * coord p x C.k C.a / coord p x C.k i)^2 * _ = _
  rw [div_pow,mul_pow,scale,Real.sq_sqrt (by positivity),size,size]
  field_simp

theorem ratio_ne (live : ∀ i, q i ≠ 0) : ratio C i ≠ 0 := by
  have nz : size p q x C.k i ≠ 0 :=
    div_ne_zero (abs_ne_zero.mpr (live i)) (pow_ne_zero _ (C.nz i))
  exact fun h => nz (by rw [← square C i live,h,zero_pow (by decide),zero_mul])

theorem ratio_le (live : ∀ i, q i ≠ 0) : |ratio C i| ≤ 1 := by
  have pos : 0 < size p q x C.k C.a :=
    div_pos (abs_pos.mpr (live _)) (sq_pos_of_ne_zero (C.nz _))
  have le : ratio C i ^ 2 ≤ 1 :=
    le_of_mul_le_mul_right (by rw [square C i live,one_mul]; exact C.largest i) pos
  exact le_of_sq_le_sq (by rw [sq_abs,one_pow]; exact le) zero_le_one

theorem link_ok (live : ∀ i, q i ≠ 0) : Valid (table p q (link C i)) x :=
  ⟨C.nz i,ratio_le C i live⟩

end
end Max.Hypotheses.PolyMax.Scratch.Diagonal.RayCoordinate

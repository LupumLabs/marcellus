import Max.Hypotheses.PolyMax.Scratch.Diagonal.RayRationalJet

/-! # Error for one spatial coordinate of one source

The source factorization uses three angular readings and one radial
reading for this particular label. The accuracy is uniform over all
relative distances, including labels arbitrarily far outside the
nearest-site scale.
-/

namespace Max.Hypotheses.PolyMax.Scratch.Diagonal.RayRationalShape

open RayRationalFrame RayRationalFactor RayRationalJet RayRationalOrder Filter Topology
set_option autoImplicit false
noncomputable section

variable {n : ℕ} {p : Fin n → Space} {x v : Space} {f : Chart n} {R : ℝ} {j : Fin n}

structure Input (p : Fin n → Space) (f : Chart n) (x v : Space) (R : ℝ) (j : Fin n) : Prop where
  fits : Fits p f x
  budget : 0 ≤ R
  angular : ∀ k, Bound x v R (angle p f k) 1
  radial : Bound x v R (RayRationalFrame.scale p f j) 1

theorem delta_estimate (h : Input p f x v R j) (k : Fin 3) :
    Bound x v R (delta p f j k) 4 := by
  have a : |3*unit (p f.1) (p j) k| ≤ 3 := by
    rw [abs_mul,abs_of_pos (by norm_num : (0:ℝ) < 3)]
    exact mul_le_of_le_one_right (by norm_num) (unit_le ..)
  simpa only [delta,show (1:ℝ)+3=4 by norm_num] using! (h.angular k).sub (fixed h.budget a)

theorem coord_estimate (h : Input p f x v R j) (k : Fin 3) :
    Bound x v R (coord p f j k) 9 := by
  have a := fixed (x := x) (v := v) h.budget (unit_le (p f.1) (p j) k)
  simpa only [coord,show (1:ℝ)+2*1*4=9 by norm_num] using!
    a.add (h.radial.mul (delta_estimate h k))

theorem factor_estimate (h : Input p f x v R j) :
    Bound x v R (factor p f j) 240 := by
  have a (k) := fixed (x := x) (v := v) h.budget (unit_le (p f.1) (p j) k)
  have part (k) := (delta_estimate h k).mul ((a k).add (coord_estimate h k))
  simpa only [factor,show 3*(2*4*(1+9):ℝ)=240 by norm_num] using! (three part).neg

theorem defect_estimate (h : Input p f x v R j) :
    Bound x v R (defect p f j) 487 := by
  have one := fixed (x := x) (v := v) h.budget (show |(1:ℝ)| ≤ 1 by norm_num)
  have a (k) := coord_estimate h k
  have b := one.sub (three fun k => (a k).mul (a k))
  rw [show 487 = (1:ℝ)+3*(2*9*9) by norm_num]
  apply b.congr
  have c : Continuous (height p f) := by unfold height; fun_prop
  filter_upwards [c.continuousAt.eventually (lt_mem_nhds h.fits.pos)] with y hy
  simpa only [sq] using! defect_eq hy j

theorem rem_estimate (h : Input p f x v R j) (d : ℕ) :
    Bound x v R (rem d ∘ defect p f j) (tiny d * 487) := by
  have a := defect_estimate h
  obtain ⟨size,rate,diff⟩ := accuracy d (inside h.fits j).1 (inside h.fits j).2
  refine ⟨diff.comp x a.diff,size.trans (le_mul_of_one_le_right (pos d).le (by norm_num)),?_⟩
  rw [(diff.hasDerivAt.comp_hasFDerivAt x a.diff.hasFDerivAt).fderiv,_root_.smul_apply,
    smul_eq_mul,abs_mul,mul_assoc]
  exact mul_le_mul rate a.rate (abs_nonneg _) (pos d).le

def shape (p : Fin n → Space) (f : Chart n) (j : Fin n) (k : Fin 3) (d : ℕ) (x : Space) :=
  coord p f j k x * factor p f j x * rem d (defect p f j x)

theorem shape_estimate (h : Input p f x v R j) (k : Fin 3) (d : ℕ) :
    Bound x v R (shape p f j k d) (2^23 * tiny d) := by
  have b := ((coord_estimate h k).mul (factor_estimate h)).mul (rem_estimate h d)
  have le : 2*(2*9*240)*(tiny d*487) ≤ 2^23*tiny d := by linarith only [pos d]
  exact ⟨b.diff,b.size.trans le,b.rate.trans (mul_le_mul_of_nonneg_right le h.budget)⟩

end
end Max.Hypotheses.PolyMax.Scratch.Diagonal.RayRationalShape

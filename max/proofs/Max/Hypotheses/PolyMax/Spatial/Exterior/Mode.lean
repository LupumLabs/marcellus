import Max.Hypotheses.PolyMax.Spatial.Exterior.Layer

/-! # Separation of azimuthal frequencies

The infinitesimal rotation about the pole preserves each spherical
harmonic layer and vanishes at the pole. A rule on this axis therefore
annihilates every nonzero Fourier mode through its degree.
-/

namespace Max.Hypotheses.PolyMax.Spatial.Exterior

open Electrostatics SpherePolynomial RepresentedKernel Finset Polynomial
open scoped RealInnerProductSpace ComplexConjugate

set_option autoImplicit false
noncomputable section

private abbrev e := Rotation.basis dimension
private abbrev rot := Rotation.X dimension 0

def pole : Space := e 2
theorem unit_pole : ‖pole‖ = 1 := e.orthonormal.1 _

def transverse (x : Space) : ℂ := ⟨⟪e 0,x⟫, ⟪e 1,x⟫⟩
def latitude (x : Space) := ⟪pole,x⟫

theorem transverse_sq (x : Space) (hx : ‖x‖ = 1) :
    transverse x * conj (transverse x) = ((1 - latitude x ^ 2 : ℝ) : ℂ) := by
  have h := e.sum_sq_inner_right x
  rw [Fin.sum_univ_three, hx, one_pow] at h
  apply Complex.ext <;> simp [transverse, latitude, pole, sq]
  · linear_combination h
  · ring

variable {ι : Type*} [Fintype ι] {p : ι → Space} {w : ι → ℝ} {r : ℝ}
  {d n l : ℕ}

private theorem rot_layer (unit : ∀ i, ‖p i‖ = 1) (h : Rule p w (r • pole) d)
    {f : Space → ℝ} (hf : HarmonicLayer n f) (le : n ≤ d) :
    ∑ i, w i * rot f (p i) = 0 := by
  cases n with
  | zero =>
    change f ∈ space Space 0 at hf
    rw [space, pow_zero] at hf
    obtain ⟨a, rfl⟩ := Submodule.mem_one.mp hf
    change ∑ i, w i * rot (fun _ => a) (p i) = 0
    simp [rot, Rotation.constant]
  | succ n =>
    have hl : Band.Layer n (rot f) := Rotation.layer dimension 0 hf
    have vel : Rotation.velocity dimension 0 pole = 0 := by
      norm_num [Rotation.velocity_apply, pole, e, (Rotation.basis dimension).inner_eq_ite, Fin.ext_iff]
    rw [layer unit unit_pole h le hl, Rotation.apply dimension 0 hf.mem, vel, map_zero, mul_zero]

private theorem rot_zero (unit : ∀ i, ‖p i‖ = 1) (h : Rule p w (r • pole) d)
    {f : Space → ℝ} (hf : f ∈ space Space d) :
    ∑ i, w i * rot f (p i) = 0 := by
  obtain ⟨g, hg, rfl⟩ := decompose dimension hf
  simp only [map_sum, Finset.sum_apply, mul_sum]
  rw [sum_comm]
  exact sum_eq_zero (fun j _ => rot_layer unit h (hg j) (by omega))

structure Mode (n : ℕ) (m : ℝ) (f : Space → ℂ) : Prop where
  re : (fun x => (f x).re) ∈ space Space n
  im : (fun x => (f x).im) ∈ space Space n
  first : ∀ x, rot (fun y => (f y).re) x = -m * (f x).im
  second : ∀ x, rot (fun y => (f y).im) x = m * (f x).re

variable {f g : Space → ℂ} {m b : ℝ}

theorem Mode.zero (unit : ∀ i, ‖p i‖ = 1) (h : Rule p w (r • pole) d)
    (hf : Mode n m f) (le : n ≤ d) (ne : m ≠ 0) :
    ∑ i, (w i : ℂ) * f (p i) = 0 := by
  have a := rot_zero unit h (mono le hf.re)
  have c := rot_zero unit h (mono le hf.im)
  simp only [hf.first, hf.second, mul_left_comm (w _) m, mul_left_comm (w _) (-m),
    ← mul_sum] at a c
  apply Complex.ext
  · simpa [Complex.re_sum] using (mul_eq_zero.mp c).resolve_left ne
  · simpa [Complex.im_sum] using (mul_eq_zero.mp a).resolve_left (neg_ne_zero.mpr ne)

theorem Mode.mul (hf : Mode n m f) (hg : Mode l b g) :
    Mode (n+l) (m+b) (fun x => f x * g x) := by
  refine ⟨(space _ _).sub_mem (mul_mem hf.re hg.re) (mul_mem hf.im hg.im),
    (space _ _).add_mem (mul_mem hf.re hg.im) (mul_mem hf.im hg.re), fun x => ?_, fun x => ?_⟩
  · change rot ((fun y => (f y).re) * (fun y => (g y).re) -
      (fun y => (f y).im) * (fun y => (g y).im)) x = _
    rw [map_sub, Rotation.mul dimension 0 hf.re hg.re, Rotation.mul dimension 0 hf.im hg.im]
    simp only [Pi.sub_apply, Pi.add_apply, Pi.mul_apply, hf.first, hf.second, hg.first,
      hg.second, Complex.mul_im]
    ring
  · change rot ((fun y => (f y).re) * (fun y => (g y).im) +
      (fun y => (f y).im) * (fun y => (g y).re)) x = _
    rw [map_add, Rotation.mul dimension 0 hf.re hg.im, Rotation.mul dimension 0 hf.im hg.re]
    simp only [Pi.add_apply, Pi.mul_apply, hf.first, hf.second, hg.first, hg.second, Complex.mul_re]
    ring

theorem Mode.bar (hf : Mode n m f) : Mode n (-m) (fun x => conj (f x)) := by
  refine ⟨hf.re, (space _ _).neg_mem hf.im, fun x => ?_, fun x => ?_⟩
  · simp [hf.first]
  · change rot (-(fun y => (f y).im)) x = _
    rw [map_neg, Pi.neg_apply, hf.second]
    simp

theorem Mode.const (c : ℂ) : Mode n 0 (fun _ => c) :=
  ⟨const_mem _, const_mem _, fun _ => by simp [rot, Rotation.constant],
    fun _ => by simp [rot, Rotation.constant]⟩

theorem Mode.pow (hf : Mode 1 m f) (k : ℕ) : Mode k (k*m) (fun x => f x ^ k) := by
  induction k with
  | zero => simpa using (Mode.const (n := 0) 1)
  | succ k ih => simpa [add_mul, pow_succ] using ih.mul hf

private theorem linear_mem (i : Fin 3) : (fun x => ⟪e i,x⟫) ∈ space Space 1 := by
  rw [space_one]
  exact ⟨0, innerₗ Space (e i), by simp⟩

private theorem linear_rot (i : Fin 3) (x : Space) :
    rot (fun y => ⟪e i,y⟫) x = ⟪e i,Rotation.velocity dimension 0 x⟫ := by
  simpa using congrFun (Rotation.affine_apply dimension 0 0 (innerₗ Space (e i))) x

theorem transverse_mode : Mode 1 1 transverse := by
  refine ⟨linear_mem 0, linear_mem 1, fun x => ?_, fun x => ?_⟩ <;>
    norm_num [transverse, linear_rot, Rotation.velocity_apply, inner_sub_right,
      real_inner_smul_right, e, (Rotation.basis dimension).inner_eq_ite, Fin.ext_iff]

theorem latitude_mode : Mode 1 0 (fun x => (latitude x : ℂ)) := by
  refine ⟨linear_mem 2, const_mem 0, fun x => ?_, fun x => ?_⟩
  · norm_num [latitude, pole, linear_rot, Rotation.velocity_apply, inner_sub_right,
      real_inner_smul_right, e, (Rotation.basis dimension).inner_eq_ite, Fin.ext_iff]
  · simp [rot, Rotation.constant]

theorem Mode.mono (hf : Mode n m f) (h : n ≤ d) : Mode d m f :=
  ⟨SpherePolynomial.mono h hf.re, SpherePolynomial.mono h hf.im, hf.first, hf.second⟩

theorem Mode.sum {α : Type*} {s : Finset α} {F : α → Space → ℂ}
    (h : ∀ i ∈ s, Mode d m (F i)) :
    Mode d m (fun x => ∑ i ∈ s, F i x) := by
  have re : (fun x => (∑ i ∈ s, F i x).re) = ∑ i ∈ s, fun x => (F i x).re := by
    ext; simp [Complex.re_sum]
  have im : (fun x => (∑ i ∈ s, F i x).im) = ∑ i ∈ s, fun x => (F i x).im := by
    ext; simp [Complex.im_sum]
  constructor
  · rw [re]
    exact Submodule.sum_mem _ fun i hi => (h i hi).re
  · rw [im]
    exact Submodule.sum_mem _ fun i hi => (h i hi).im
  · intro x
    rw [re, map_sum, Finset.sum_apply, Complex.im_sum, mul_sum]
    exact sum_congr rfl fun i hi => (h i hi).first x
  · intro x
    rw [im, map_sum, Finset.sum_apply, Complex.re_sum, mul_sum]
    exact sum_congr rfl fun i hi => (h i hi).second x

theorem latitude_power (k : ℕ) (c : ℂ) :
    Mode k 0 (fun x => c * (latitude x : ℂ) ^ k) := by
  simpa using (Mode.const (n := 0) c).mul (latitude_mode.pow k)

theorem latitude_polynomial (P : ℝ[X]) (hp : P.natDegree ≤ d) :
    Mode d 0 (fun x => ((P.eval (latitude x) : ℝ) : ℂ)) := by
  simp only [eval_eq_sum_range, Complex.ofReal_sum, Complex.ofReal_mul, Complex.ofReal_pow]
  exact Mode.sum fun i hi => (latitude_power i _).mono (by
    have := mem_range.mp hi
    omega)

end
end Max.Hypotheses.PolyMax.Spatial.Exterior

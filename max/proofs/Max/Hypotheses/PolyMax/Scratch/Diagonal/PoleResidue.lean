import Max.Hypotheses.PolyMax.Scratch.Diagonal.PoleUpdate

/-! # Clearing one radius sum

In the row anchored at x, retain all summands except the outer product
at j in the base matrix. The determinant lemma clears the single
factor ‖x−pⱼ‖+sⱼ, where sⱼ is the signed column radius. On the opposite
sheet at the same location the mean at j also vanishes. The surviving
term is the quadratic determinant coefficient of the other charges.
-/

namespace Max.Hypotheses.PolyMax.Scratch.Diagonal.PoleResidue

open Finset Coordinates Signs PoleUpdate
set_option autoImplicit false
noncomputable section

variable {I : Type*} [DecidableEq I]

def disp (p : I → Space) (i : I) (x : Space) (y : Point I) :=
  (x-p i)+(y.site-p i)

def divisor (p : I → Space) (j : I) (x : Space) (y : Point I) :=
  ‖x-p j‖ + radius p j y

def scalar (q r s : ℝ) := -q * ((r^2+r*s+s^2)/(2*r^3*s^3))

def part (p : I → Space) (j i : I) (x : Space) (y : Point I) (k l : Index) :=
  (if k = l then 1 else 0) * Secant.mean ‖x-p i‖ (radius p i y) -
    if i = j then 0 else Secant.slope ‖x-p i‖ (radius p i y) *
      (disp p i x y k * disp p i x y l)

def atom (a : Space) : Mat := Matrix.of fun i j =>
  (if i = j then 1 else 0) * (1/‖a‖^3) - 3/‖a‖^5 * (a i * a j)

variable [Fintype I] {p : I → Space} {q : I → ℝ}

def base (p : I → Space) (q : I → ℝ) (j : I) (x : Space) (y : Point I) : Mat :=
  Matrix.of fun k l => ∑ i, q i * part p j i x y k l

def numerator (p : I → Space) (q : I → ℝ) (j : I) (x : Space) (y : Point I) :=
  divisor p j x y * (base p q j x y).det +
    scalar (q j) ‖x-p j‖ (radius p j y) * gain (base p q j x y) (disp p j x y)

def background (p : I → Space) (q : I → ℝ) (j : I) (x : Space) : Mat :=
  ∑ i ∈ univ.erase j, q i • atom (x-p i)

def residue (p : I → Space) (q : I → ℝ) (j : I) (x : Space) :=
  q j / (2 * ‖x-p j‖^4) * gain (background p q j x) ((2:ℝ) • (x-p j))

omit [Fintype I] in
theorem sum_pos (j : I) (x y : Roots.Domain p) : 0 < divisor p j x.val (physical y) := by
  have a := norm_pos_iff.mpr (sub_ne_zero.mpr (x.property j))
  have b := norm_pos_iff.mpr (sub_ne_zero.mpr (y.property j))
  simpa [divisor,physical,radius,sign] using add_pos a b

theorem physical_matrix (q : I → ℝ) (j : I) (x y : Roots.Domain p) :
    base p q j x.val (physical y) +
      (scalar (q j) ‖x.val-p j‖ (radius p j (physical y)) / divisor p j x.val (physical y)) •
        outer (disp p j x.val (physical y)) =
      assemble p q (fun _ => Secant.slope) x.val y.val := by
  ext k l
  rw [Matrix.add_apply,base,Matrix.of_apply,assemble,Matrix.of_apply,
    ← add_sum_erase _ _ (mem_univ j),← add_sum_erase _ (fun i => q i *
      entry Secant.slope (x.val-p i) (y.val-p i) k l) (mem_univ j),add_right_comm]
  congr 1
  · simp only [part,if_true,sub_zero,Matrix.smul_apply,outer,Matrix.of_apply,
      smul_eq_mul,disp,divisor,scalar,entry,physical,radius,sign,notMem_empty,if_false,
      one_mul,Secant.slope,div_eq_mul_inv,mul_inv_rev]
    ring
  refine Finset.sum_congr rfl fun i hi => ?_
  simp [part,(mem_erase.mp hi).1,entry,radius,sign,physical,disp]

theorem clear (q : I → ℝ) (j : I) (x y : Roots.Domain p) :
    numerator p q j x.val (physical y) =
      divisor p j x.val (physical y) * Roots.kernel p q x y := by
  have nz := (sum_pos j x y).ne'
  rw [numerator,Roots.kernel,← true_det,← physical_matrix q j x y,PoleUpdate.update]
  field_simp

omit [Fintype I] in
theorem atom_diag {a : Space} (ha : a ≠ 0) (k l : Index) :
    entry Secant.slope a a k l = atom a k l := by
  have h := norm_pos_iff.mpr ha
  simp only [entry,Secant.slope,Secant.mean,atom,Matrix.of_apply,PiLp.add_apply]
  field_simp
  ring

theorem flipped_base (q : I → ℝ) (j : I) {x : Space} (off : ∀ i, x ≠ p i) :
    base p q j x (PoleMotion.flip j x) = background p q j x := by
  ext k l
  rw [base,Matrix.of_apply,← add_sum_erase _ _ (mem_univ j),background,Matrix.sum_apply]
  have z : part p j j x (PoleMotion.flip j x) k l = 0 := by
    simp [part,PoleMotion.flip,radius,sign,Secant.mean,
      show (-‖x-p j‖)^3 = -(‖x-p j‖^3) by ring]
  rw [z,mul_zero,zero_add]
  refine Finset.sum_congr rfl fun i hi => ?_
  rw [Matrix.smul_apply,smul_eq_mul,← atom_diag (sub_ne_zero.mpr (off i))]
  simp [entry,part,disp,radius,PoleMotion.flip,sign,(mem_erase.mp hi).1]

theorem at_flip (q : I → ℝ) (j : I) {x : Space} (off : ∀ i, x ≠ p i) :
    numerator p q j x (PoleMotion.flip j x) = residue p q j x := by
  have h := norm_pos_iff.mpr (sub_ne_zero.mpr (off j))
  rw [numerator,flipped_base q j off,residue]
  have eq : radius p j (PoleMotion.flip j x) = -‖x-p j‖ := by
    simp [radius,sign,PoleMotion.flip]
  have d : disp p j x (PoleMotion.flip j x) = (2:ℝ) • (x-p j) := (two_smul ℝ _).symm
  rw [divisor,eq,add_neg_cancel,zero_mul,zero_add,d]
  congr 1
  unfold scalar
  field_simp
  ring

end
end Max.Hypotheses.PolyMax.Scratch.Diagonal.PoleResidue

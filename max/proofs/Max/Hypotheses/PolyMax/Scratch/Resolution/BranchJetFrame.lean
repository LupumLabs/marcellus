import Max.Hypotheses.PolyMax.Scratch.Resolution.BranchJetShared

/-! # A real shear with a separately adjustable axial width

The transverse columns are (1,a₀,a₁) and (0,b₀,b₁). Their first
minor has absolute value at least one half. Axial width η can be
chosen after the two columns, without changing either one. Dividing
all three coordinates by three puts the substitution inside the
operator norm required by the physical determinant estimate.
-/

namespace Max.Hypotheses.PolyMax.Scratch.Resolution.BranchJetFrame

open BranchFormShear BranchFormGradient BranchFlatCost BranchJetShared

set_option autoImplicit false
noncomputable section

structure Frame where
  a : Two
  b : Two
  small : ∀ j, |a j| ≤ 1
  short : ∀ j, |b j| ≤ 1
  clear : 1/2 ≤ |b 0|

variable {ι : Type} [Fintype ι] {η : ℝ}

def plane (F : Frame) (w : Space) : Three := place F.a F.b (w 1) (w 2)

def tilt (F : Frame) (η : ℝ) (w : Space) : Three :=
  fun j => plane F w j + if j = 2 then η * w 0 else 0

def sample (F : Frame) (η : ℝ) (w : Space) : Space :=
  WithLp.toLp 2 fun j => tilt F η w j / 3

theorem left_le (F : Frame) (j : Fin 3) : |left F.a j| ≤ 1 := by
  refine Fin.cases ?_ (fun i => ?_) j
  · simp [left]
  simpa [left] using F.small i

theorem right_le (F : Frame) (j : Fin 3) : |right F.b j| ≤ 1 := by
  refine Fin.cases ?_ (fun i => ?_) j
  · simp [right]
  simpa [right] using F.short i

theorem planar (F : Frame) (w : ι → Space) (j : Fin 3) :
    Cost w (fun i => plane F (w i) j) 2 := by
  have h := ((coord w 1).scale (left F.a j)).add ((coord w 2).scale (right F.b j))
  refine (h.mono ?_).congr fun i => ?_
  · linarith only [left_le F j,right_le F j]
  simp only [plane,place,Pi.add_apply,Pi.smul_apply,smul_eq_mul]
  ring

theorem error (F : Frame) (lo : 0 ≤ η) (w : ι → Space) (j : Fin 3) :
    Cost w (fun i => tilt F η (w i) j - plane F (w i) j) η := by
  by_cases h : j = 2
  · simpa only [tilt,h,if_true,add_sub_cancel_left,mul_one,abs_of_nonneg lo] using
      (coord w 0).scale η
  simpa only [tilt,h,if_false,add_zero,sub_self] using
    (constant 0 w).mono (show |(0:ℝ)| ≤ η by rwa [abs_zero])

theorem movement (F : Frame) (lo : 0 ≤ η) (hi : η ≤ 1) (w : ι → Space) (j : Fin 3) :
    Cost w (fun i => tilt F η (w i) j) 3 := by
  have h := (error F lo w j).add (planar F w j)
  exact (h.mono (by linarith only [hi])).congr fun i => sub_add_cancel ..

theorem maps (F : Frame) (lo : 0 ≤ η) (hi : η ≤ 1) (w : ι → Space) :
    Maps (fun i => sample F η (w i)) w := by
  intro j
  refine (((movement F lo hi w j).scale (1/3)).mono (by norm_num)).congr fun i => ?_
  change _ = tilt F η (w i) j / 3
  ring

end
end Max.Hypotheses.PolyMax.Scratch.Resolution.BranchJetFrame

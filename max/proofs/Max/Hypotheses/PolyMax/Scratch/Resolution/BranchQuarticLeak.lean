import Max.Hypotheses.PolyMax.Scratch.Resolution.BranchQuarticPolar
import Max.Hypotheses.PolyMax.Scratch.Resolution.BranchQuarticRank

/-! # Contracting the unused axis

The 19 ordered terms containing the axial variable each cost at most
12 times its relative width. Compression by 2⁻²² leaves half the error
budget for the physical residual, at every amplitude of the quartic.
-/

namespace Max.Hypotheses.PolyMax.Scratch.Resolution.BranchQuarticLeak

open BranchQuarticTensor BranchQuarticLine BranchQuarticPeak BranchQuarticNodal
open BranchQuarticPlane BranchQuarticEliminate BranchBinarySlice
open BranchFlatCost BranchHarmonicScale
open BranchHarmonicCubic (unit)

set_option autoImplicit false
noncomputable section

variable {n : ℕ} {u : Fin n → Space} {b : Fin n → ℝ}
variable {ι : Type} [Fintype ι] {v w : ι → Space}

def width : ℝ := 1/4194304

def Linked (v w : ι → Space) : Prop :=
  ∀ i k, v i k = (if k = 0 then width else 1) * w i k

omit [Fintype ι] in
theorem Linked.compression (link : Linked v w) : Compression v w := by
  refine ⟨_,?_,link⟩
  intro k
  split <;> norm_num [width]

def restrict (z : Space) := sectionVec (z 1) (z 2)

def gapTerm (u : Fin n → Space) (b : Fin n → ℝ) (a : Fin 3) (z : Space) :=
  form u b (basis a) z z z - form u b (basis a) (restrict z) (restrict z) (restrict z)

private def component (u : Fin n → Space) (b : Fin n → ℝ) (a j k : Fin 3) (z : Space) :=
  form u b (basis a) (basis 0) (basis j) (basis k) * (z 0 * z j * z k)

private theorem expand (u : Fin n → Space) (b : Fin n → ℝ) (a : Fin 3) (z : Space) :
    gapTerm u b a z = component u b a 0 0 z +
      3 * component u b a 0 1 z + 3 * component u b a 0 2 z +
      3 * component u b a 1 1 z + 6 * component u b a 1 2 z + 3 * component u b a 2 2 z := by
  have decomp : z 0 • basis 0 + (1:ℝ) • restrict z = z := by
    ext j
    fin_cases j <;> simp [restrict,sectionVec,basis]
  have eq := triple u b (basis a) (basis 0) (restrict z) (z 0) 1
  rw [decomp] at eq
  unfold gapTerm
  rw [eq]
  simp only [restrict,sectionVec,component,pair]
  simp only [mix₄]
  ring

private theorem term (h : Peak u b) (link : Linked v w) (a j k : Fin 3) :
    Cost w (fun i => component u b a j k (v i)) (12*width) := by
  have axial : Cost w (fun i => v i 0) width := by
    refine (((coord w 0).scale width).mono (by norm_num [width])).congr fun i => ?_
    rw [link,if_pos rfl]
  have side (l) := link.compression.cost (coord v l)
  apply ((((axial.mul (side j)).mul (side k))).scale _).mono
  rw [mul_one,mul_one]
  exact mul_le_mul_of_nonneg_right
    (BranchQuarticPolar.bound h (unit a).le (unit 0).le (unit j).le (unit k).le)
    (by unfold width; positivity)

theorem cost (h : Peak u b) (link : Linked v w) (a : Fin 3) :
    Cost w (fun i => gapTerm u b a (v i)) (1/16384) := by
  have c := term h link a
  have x := ((c 0 0).add ((c 0 1).scale 3)).add ((c 0 2).scale 3)
  have y := ((x.add ((c 1 1).scale 3)).add ((c 1 2).scale 6)).add ((c 2 2).scale 3)
  exact (y.mono (by norm_num [width])).congr fun i => (expand _ _ _ _).symm

theorem fit (h : Aligned u b) (link : Linked v w)
    (small : ∀ a, Cost v (fun i => form u b (basis a) (v i) (v i) (v i)) (1/16384)) :
    Fit w (middle u b (basis 2)) (quart u b (basis 2)) := by
  have bound (a : Fin 3) : Cost w
      (fun i => form u b (basis a) (restrict (v i)) (restrict (v i)) (restrict (v i)))
      (1/8192) := by
    have c := (link.compression.cost (small a)).sub (cost h.toPeak link a)
    exact (c.mono (by norm_num)).congr fun i => by rw [gapTerm,sub_sub_cancel]
  have eq (i) : restrict (v i) = sectionVec (w i 1) (w i 2) := by
    rw [restrict,link,link]
    simp
  refine ⟨h.good,(bound 1).congr fun i => ?_,(bound 2).congr fun i => ?_⟩
  · rw [eq,upper h]
  rw [eq,lower h]

end
end Max.Hypotheses.PolyMax.Scratch.Resolution.BranchQuarticLeak

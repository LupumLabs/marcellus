import Max.Hypotheses.PolyMax.Scratch.Diagonal.RayRows

/-! # Fixed affine scalar rows can reconstruct each first jet separately

At the current point the coefficients must match both the field and
its derivative. Their variation between points is unrestricted. Dividing
by the largest row removes one common multiple of the field and allows
the use of the line test. The denominator is shared by both readings.
-/

namespace Max.Hypotheses.PolyMax.Scratch.Diagonal.RayJet

open Electrostatics RaySurface RayAtlas RayIntegral RayRatio RayBudget RayRows
open Finset
set_option autoImplicit false
noncomputable section

structure Scalar where
  L : Space →L[ℝ] ℝ
  c : Space

def eval (r : Scalar) (x : Space) := r.L (x-r.c)

def ratio (r s : Scalar) : Frac := ⟨r.L,s.L,r.c,s.c⟩

variable {ι : Type} [Fintype ι] {n : ℕ} {p : Fin n → Space} {q : Fin n → ℝ}
  {x : Space} {T : ι → Scalar} {V : ι → Space} {s : ι}
  {f : Plane → Space} {y : Plane} {B : ℝ}

/-- A pointwise representation of the full first jet by fixed affine rows. -/
def Fits (T : ι → Scalar) (V : ι → Space) (p : Fin n → Space) (q : Fin n → ℝ)
    (x : Space) :=
  ∀ z, field p q x + fderiv ℝ (field p q) x (z-x) = ∑ i, eval (T i) z • V i

theorem value (h : Fits T V p q x) : field p q x = ∑ i, eval (T i) x • V i := by
  simpa only [sub_self,map_zero,add_zero] using h x

theorem linear (h : Fits T V p q x) (v : Space) :
    fderiv ℝ (field p q) x v = ∑ i, (T i).L v • V i := by
  have add (i : ι) : eval (T i) (v+x) = (T i).L v + eval (T i) x := by
    rw [eval,eval,add_sub_assoc,map_add]
  have eq := h (v+x)
  simp only [add_sub_cancel_right,add,add_smul,sum_add_distrib] at eq
  rw [← value h,add_comm] at eq
  exact add_right_cancel eq

def readAt (T : ι → Scalar) (s i : ι) := ratio (T i) (T s)

theorem pick [Nonempty ι] (h : Fits T V p q x) (d : x ∈ Domain p q) :
    ∃ s, ∀ i, Valid (readAt T s i) x := by
  obtain ⟨s,_,high⟩ := exists_max_image univ (fun i => |eval (T i) x|) univ_nonempty
  have live : eval (T s) x ≠ 0 := by
    intro hz
    have zero (i) := abs_nonpos_iff.mp ((high i (mem_univ _)).trans_eq (by rw [hz,abs_zero]))
    have bad := value h
    simp only [zero,zero_smul,sum_const_zero] at bad
    exact d.2.ne' (by rw [bad]; rfl)
  refine ⟨s,fun i => ⟨live,?_⟩⟩
  change |eval (T i) x / eval (T s) x| ≤ 1
  rw [abs_div]
  exact (div_le_one (abs_pos.mpr live)).mpr (high i (mem_univ _))

theorem expand (h : Fits T V p q x) (nz : eval (T s) x ≠ 0) (v : Space) :
    fderiv ℝ (field p q) x v - ((T s).L v / eval (T s) x) • field p q x =
      ∑ i, fderiv ℝ (read (readAt T s i)) x v • (eval (T s) x • V i) := by
  rw [linear h,value h,smul_sum,← sum_sub_distrib]
  apply sum_congr rfl
  intro i _
  have e := differential (r := readAt T s i) (x := x) nz v
  change eval (T s) x * _ = (T i).L v - eval (T i) x / eval (T s) x * (T s).L v at e
  rw [smul_smul,smul_smul,← sub_smul,mul_comm _ (eval (T s) x),e]
  congr 1
  ring

theorem angular (d : f y ∈ Domain p q) (hf : ContDiffAt ℝ 1 f y)
    (h : Fits T V p q (f y)) (nz : eval (T s) (f y) ≠ 0) (v : Plane) :
    fderiv ℝ (bearing p q ∘ f) y v =
      ∑ i, RayWedge.row (readAt T s i) f y v •
        output p q (f y) (eval (T s) (f y) • V i) := by
  have e := congrArg (output p q (f y)) (expand h nz (fderiv ℝ f y v))
  rw [map_sub,map_smul,radial d,smul_zero,sub_zero,derivative d hf,map_sum] at e
  simp only [map_smul] at e ⊢
  exact e

end
end Max.Hypotheses.PolyMax.Scratch.Diagonal.RayJet

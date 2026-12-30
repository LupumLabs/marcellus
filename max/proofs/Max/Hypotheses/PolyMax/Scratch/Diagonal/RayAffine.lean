import Max.Hypotheses.PolyMax.Scratch.Diagonal.RayShear
import Max.Hypotheses.PolyMax.Scratch.Diagonal.RaySelect

/-! # Three bounded projections for an affine field

One fixed shear and three choices of denominator suffice. Each
projection uses ordinary affine ratios, so the same line-count bound
applies regardless of the field offset or the scale of the derivative.
-/

namespace Max.Hypotheses.PolyMax.Scratch.Diagonal.RayAffine

open RayShear RaySurface RayVolume RayRatio Finset
set_option autoImplicit false
noncomputable section

structure Model where
  c : Space
  b : Space
  J : RayShear.Map
  live : J ≠ 0

def value (M : Model) (x : Space) := M.b + M.J (x-M.c)

structure Chart (M : Model) where
  U : RayShear.Map
  ok : Adapted M.J U
  origin : Fin 3 → Space
  on : ∀ i x, U (M.J (x-origin i)) i = U (value M x) i

theorem exists_chart (M : Model) : Nonempty (Chart M) := by
  obtain ⟨U,h⟩ := exists_adapted M.live
  choose v hv using h.live
  let origin (i : Fin 3) := M.c - (U M.b i / U (M.J (v i)) i) • v i
  refine ⟨U,h,origin,?_⟩
  intro i x
  rw [show x-origin i = x-M.c + (U M.b i / U (M.J (v i)) i) • v i by
    unfold origin; abel]
  simp only [value,map_add,map_smul,PiLp.add_apply,PiLp.smul_apply,smul_eq_mul,
    div_mul_cancel₀ _ (hv i),add_comm]

variable {M : Model} (C : Chart M) {x : Space} {k h : Fin 3}

def row (h : Fin 3) : Space →L[ℝ] ℝ :=
  (EuclideanSpace.proj h).comp (C.U.comp M.J)

def entry (k h : Fin 3) : Frac := ⟨row C h,row C k,C.origin h,C.origin k⟩

def test (k : Fin 3) : Test := (entry C k (k+1),entry C k (k+2))

theorem den_eq (k h : Fin 3) (x : Space) :
    den (entry C k h) x = C.U (value M x) k := C.on k x

theorem read_eq (k h : Fin 3) (x : Space) :
    read (entry C k h) x = C.U (value M x) h / C.U (value M x) k := by
  rw [RayRatio.read,den_eq,show num (entry C k h) x = _ from C.on h x]

theorem pick (nz : value M x ≠ 0) : ∃ k, Legal (test C k) x := by
  obtain ⟨k,_,high⟩ := exists_max_image univ (fun i => |C.U (value M x) i|) univ_nonempty
  have live : C.U (value M x) k ≠ 0 := by
    intro dead
    apply nz
    apply C.ok.injective
    ext i
    exact abs_nonpos_iff.mp ((high i (mem_univ _)).trans_eq (by rw [dead,abs_zero]))
  have valid (h) : Valid (entry C k h) x := by
    rw [Valid,den_eq,read_eq,abs_div]
    exact ⟨live,(div_le_one (abs_pos.mpr live)).mpr (high h (mem_univ _))⟩
  exact ⟨k,valid _,valid _⟩

theorem differential (d : C.U (value M x) k ≠ 0) (h : Fin 3) (v : Space) :
    fderiv ℝ (read (entry C k h)) x v =
      (C.U (M.J v) h * C.U (value M x) k - C.U (value M x) h * C.U (M.J v) k) /
        (C.U (value M x) k)^2 := by
  have nz : den (entry C k h) x ≠ 0 := by rwa [den_eq]
  have e := RayRatio.differential nz v
  rw [den_eq,read_eq] at e
  apply mul_left_cancel₀ d
  rw [e]
  change C.U (M.J v) h - _ * C.U (M.J v) k = _
  field_simp

end
end Max.Hypotheses.PolyMax.Scratch.Diagonal.RayAffine

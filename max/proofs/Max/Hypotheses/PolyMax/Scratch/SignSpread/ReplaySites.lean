import Max.Hypotheses.PolyMax.Scratch.SignSpread.EndMap

/-! # Four rational sites for a two-start test

Use the x-axis and two transverse sources at unit distance. Only
the charge at (+1,0,0) varies. The symmetric array is a local test,
with no general-position or simultaneous-genericity hypothesis.
-/
namespace Max.Hypotheses.PolyMax.Scratch.SignSpread.ReplaySites

open Electrostatics Filter Topology

set_option autoImplicit false
noncomputable section

attribute [local simp] Matrix.cons_val_two Matrix.cons_val_three

def point (s : ℝ) : Space := !₂[s,0,0]
def axis := point 1
def p : Fin 4 → Space := ![point 1,point (-1/2),!₂[0,1,0],!₂[0,-1,0]]
def q (u : ℝ) : Fin 4 → ℝ := ![u,1/4,3,3]

def radius (s : ℝ) := Real.sqrt (1+s^2)
def gaps (s : ℝ) : Fin 4 → ℝ := ![1-s,s+1/2,radius s,radius s]

theorem zero : point 0 = 0 := by
  ext i
  fin_cases i <;> norm_num [point]

theorem vector (s : ℝ) : point s = s • axis := by
  ext i
  fin_cases i <;> simp [axis,point]

theorem first (s : ℝ) : point s 0 = s := rfl

theorem distinct : Function.Injective p := by
  intro i j h
  have h₀ := congrArg (fun z : Space => z 0) h
  have h₁ := congrArg (fun z : Space => z 1) h
  fin_cases i <;> fin_cases j <;> norm_num [p,point] at h₀ <;>
    norm_num [p,point] at h₁ <;> rfl

theorem active {u : ℝ} (pos : 0 < u) (i : Fin 4) : q u i ≠ 0 := by
  fin_cases i <;> norm_num [q]
  exact pos.ne'

theorem move (u : ℝ) (t : unitInterval) :
    Transport.move (q u) 0 t = q ((1-2*(t:ℝ))*u) := by
  funext i
  fin_cases i <;> norm_num [Transport.move,q,Function.update_apply]

theorem line (u t : ℝ) :
    Prepared.line p (q u) 0 t = (p,q (u+t)) := by
  refine Prod.ext (Generic.sites _ _ _) ?_
  funext j
  change q u j + (Pi.single 0 t : Fin 4 → ℝ) j = q (u+t) j
  rw [Pi.single_apply]
  fin_cases j <;> norm_num [q]

theorem radius_pos (s : ℝ) : 0 < radius s := by unfold radius; positivity

theorem radius_sq (s : ℝ) : radius s ^ 2 = 1+s^2 := Real.sq_sqrt (by positivity)

def Inside (s : ℝ) := -1/2 < s ∧ s < 1

theorem near : ∀ᶠ s in 𝓝 (0:ℝ), Inside s :=
  Ioo_mem_nhds (by norm_num : (-1:ℝ)/2 < 0) (by norm_num : (0:ℝ) < 1)

theorem pos {s : ℝ} (h : Inside s) (i : Fin 4) : 0 < gaps s i := by
  fin_cases i <;> norm_num [gaps] <;> first | exact radius_pos s | linarith [h.1,h.2]

theorem distance {s : ℝ} (h : Inside s) (i : Fin 4) :
    dist (point s) (p i) = gaps s i := by
  apply (sq_eq_sq₀ dist_nonneg (pos h i).le).mp
  rw [EuclideanSpace.dist_sq_eq,Fin.sum_univ_three]
  fin_cases i <;> norm_num [point,p,gaps,Real.dist_eq,sq_abs,radius_sq] <;> ring

theorem off {s : ℝ} (h : Inside s) (i : Fin 4) : point s ≠ p i :=
  dist_pos.mp ((pos h i).trans_eq (distance h i).symm)

end
end Max.Hypotheses.PolyMax.Scratch.SignSpread.ReplaySites

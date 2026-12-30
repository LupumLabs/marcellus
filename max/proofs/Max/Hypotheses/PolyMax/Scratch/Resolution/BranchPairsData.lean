import Max.Hypotheses.PolyMax.Scratch.Resolution.BranchPairsDirections

/-! # Physical data realizing the signed packets

There are exactly 2(m+1) physical labels. Each opposite pair has
the same strength, adjusted by its radius cubed. The circle at
zero parameters has distinct sites and no inactive label.
-/

namespace Max.Hypotheses.PolyMax.Scratch.Resolution.BranchPairsData

open BranchPairsMoments BranchPairsSource BranchPairsDirections BranchCircleInverse
open BranchArcSystem Filter Topology
open scoped RealInnerProductSpace

set_option autoImplicit false
noncomputable section

abbrev N (m : ℕ) := (m+1)*2

variable {m : ℕ} {u : Idx m → Space}

def label (i : Idx m) (j : Fin 2) : Fin (N m) := finProdFinEquiv (i,j)

def radius (t : ℝ) (i : Idx m) := (Real.sqrt (1+node i*t))⁻¹

def p (u : Idx m → Space) (t : ℝ) (k : Fin (N m)) : Space :=
  let a : Idx m × Fin 2 := finProdFinEquiv.symm k
  if a.2 = 0 then radius t a.1 • u a.1 else -(radius t a.1 • u a.1)

def q (t h : ℝ) (k : Fin (N m)) : ℝ :=
  let a : Idx m × Fin 2 := finProdFinEquiv.symm k
  radius t a.1 ^ 3 * source (t*h^2) a.1

def data (u : Idx m → Space) (w : ℝ × ℝ) : Data (N m) :=
  (p u w.1, q w.1 w.2)

abbrev base (u : Idx m → Space) := data u 0

theorem sum {A : Type} [AddCommMonoid A] (f : Fin (N m) → A) :
    ∑ k, f k = ∑ i : Idx m, (f (label i 0) + f (label i 1)) := by
  rw [← (finProdFinEquiv (m := m+1) (n := 2)).sum_comp f,Fintype.sum_prod_type]
  simp only [Fin.sum_univ_two,label]

theorem labels (k : Fin (N m)) : ∃ i : Idx m, ∃ j, label i j = k := by
  obtain ⟨⟨i,j⟩,h⟩ := (finProdFinEquiv (m := m+1) (n := 2)).surjective k
  exact ⟨i,j,h⟩

theorem fst (u : Idx m → Space) (t : ℝ) (i : Idx m) :
    p u t (label i 0) = radius t i • u i := by simp [p,label]

theorem snd (u : Idx m → Space) (t : ℝ) (i : Idx m) :
    p u t (label i 1) = -(radius t i • u i) := by simp [p,label]

theorem charge (t h : ℝ) (i : Idx m) (j : Fin 2) :
    q t h (label i j) = radius t i ^ 3 * source (t*h^2) i := by simp [q,label]

theorem initial (i : Idx m) : radius 0 i = 1 := by simp [radius]

theorem positive {t : ℝ} (tp : 0 ≤ t) (i : Idx m) : 0 < radius t i := by
  unfold radius node
  positivity

theorem close (u : Idx m → Space) : ContinuousAt (data u) 0 := by
  have c (i : Idx m) : ContinuousAt (fun w : ℝ × ℝ => radius w.1 i) 0 := by
    unfold radius
    fun_prop (disch := simp)
  have d (i : Idx m) : ContinuousAt (fun w : ℝ × ℝ => source (w.1*w.2^2) i) 0 := by
    unfold source
    fun_prop
  refine ContinuousAt.prodMk (continuousAt_pi.mpr fun k => ?_) (continuousAt_pi.mpr fun k => ?_)
  · obtain ⟨i,j,rfl⟩ := labels k
    fin_cases j <;> simp [fst,snd] <;> fun_prop
  obtain ⟨i,j,rfl⟩ := labels k
  simp only [charge]
  exact ((c i).pow 3).mul (d i)

theorem live (k : Fin (N m)) : q 0 0 k ≠ 0 := by
  obtain ⟨i,j,rfl⟩ := labels k
  simpa [charge,initial] using active i

theorem distinct (h : Good u) : Function.Injective (p u 0) := by
  intro k l eq
  obtain ⟨i,a,rfl⟩ := labels k
  obtain ⟨j,b,rfl⟩ := labels l
  have dis (i j) : u i ≠ -u j := by
    intro e
    have bad := congrArg (fun x : Space => x 0) e
    change u i 0 = -u j 0 at bad
    linarith only [bad,h.left i,h.left j]
  fin_cases a <;> fin_cases b <;> simp [fst,snd,initial] at eq
  · rw [h.inj eq]
  · exact (dis _ _ eq).elim
  · exact (dis _ _ eq.symm).elim
  rw [h.inj eq]

theorem circle (h : Good u) : BranchCircleSites.Ring (p u 0) 0 Z 1 := by
  refine ⟨BranchSixData.norm_Z,?_,?_⟩
  · intro k
    obtain ⟨i,j,rfl⟩ := labels k
    fin_cases j <;> simp [fst,snd,initial,h.plane]
  intro k
  obtain ⟨i,j,rfl⟩ := labels k
  fin_cases j <;> simp [fst,snd,initial,h.unit]

end
end Max.Hypotheses.PolyMax.Scratch.Resolution.BranchPairsData

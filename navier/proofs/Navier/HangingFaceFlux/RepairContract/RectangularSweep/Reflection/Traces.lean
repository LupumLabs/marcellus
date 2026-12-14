import Navier.HangingFaceFlux.RepairContract.RectangularSweep.Reflection.Streams

/-! Full edge trace identities for the four scalar stream reflections. -/

open Set
namespace Navier.HangingFaceFlux.RepairContract.RectangularSweep.Reflection
noncomputable section

private def ev (c : Cell) (x y : ℝ) : State →ₗ[ℝ] ℝ where
  toFun u := (u c).val ⟨x,y⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- Nine exterior segments and six internal segments. The first two internal segments
restrict the very same coarse trace to the lower and upper halves. -/
def edges (t : ℝ) : Fin 15 → State →ₗ[ℝ] ℝ :=
  ![ev 0 0 t, ev 0 t 0, ev 0 t 1, ev 1 (1+t/2) 0, ev 2 (3/2+t/2) 0,
    ev 2 2 (t/2), ev 3 2 (1/2+t/2), ev 3 (3/2+t/2) 1, ev 4 (1+t/2) 1,
    ev 0 1 (t/2)-ev 1 1 (t/2), ev 0 1 (1/2+t/2)-ev 4 1 (1/2+t/2),
    ev 1 (3/2) (t/2)-ev 2 (3/2) (t/2), ev 2 (3/2+t/2) (1/2)-ev 3 (3/2+t/2) (1/2),
    ev 3 (3/2) (1/2+t/2)-ev 4 (3/2) (1/2+t/2), ev 1 (1+t/2) (1/2)-ev 4 (1+t/2) (1/2)]

def Glued : Submodule ℝ State where
  carrier := {u | ∀ t ∈ Icc (0:ℝ) 1, ∀ j, edges t j u = 0}
  zero_mem' := fun _ _ _ => map_zero _
  add_mem' {u v} hu hv t ht j := by rw [map_add,hu t ht j,hv t ht j,add_zero]
  smul_mem' a u hu t ht j := by rw [map_smul,hu t ht j,smul_zero]

/-- Exactly the stage's two or three prescribed edges, parameterized on [0,1]. -/
def Prescribed (i : Fin 4) (u : Stream) : Prop := ∀ t ∈ Icc (0:ℝ) 1,
  (![u.val ⟨0,t⟩ = 0 ∧ u.val ⟨t,0⟩ = 0 ∧ u.val ⟨t,1⟩ = 0,
    u.val ⟨1,t/2⟩ = 0 ∧ u.val ⟨1+t/2,0⟩ = 0,
    u.val ⟨3/2,t/2⟩ = 0 ∧ u.val ⟨3/2+t/2,0⟩ = 0 ∧ u.val ⟨2,t/2⟩ = 0,
    u.val ⟨3/2+t/2,1/2⟩ = 0 ∧ u.val ⟨3/2+t/2,1⟩ = 0 ∧ u.val ⟨2,1/2+t/2⟩ = 0] : Fin 4 → Prop) i

set_option maxHeartbeats 1600000 in
theorem extend_mem {i : Fin 4} {u : Stream} (h : Prescribed i u) : extend i u ∈ Glued := by
  intro t ht j
  have h0 := h t ht
  have h1 := h (1-t) ⟨by linarith [ht.2],by linarith [ht.1]⟩
  have h2 := h (t/2) ⟨by linarith [ht.1],by linarith [ht.2]⟩
  have h3 := h (1-t/2) ⟨by linarith [ht.2],by linarith [ht.1]⟩
  have h4 := h ((1-t)/2) ⟨by linarith [ht.2],by linarith [ht.1]⟩
  have h5 := h ((1+t)/2) ⟨by linarith [ht.1],by linarith [ht.2]⟩
  fin_cases i <;> dsimp at h0 h1 h2 h3 h4 h5
  all_goals
    ring_nf at h0 h1 h2 h3 h4 h5
    fin_cases j <;> dsimp [edges,ev,extend,reflect,chart,axis] <;> ring_nf <;> simp_all

private theorem current_prescribed (i : Fin 4) {v : State} (h : v ∈ Glued)
    (earlier : ∀ c < i.castSucc, v c = 0) : Prescribed i (v i.castSucc) := by
  intro t ht
  have eqn (j : Fin 15) := h t ht j
  fin_cases i
  · exact ⟨eqn 0,eqn 1,eqn 2⟩
  · have h9 := eqn 9
    have z0 := earlier 0 (by decide)
    dsimp [edges,ev] at h9
    rw [z0] at h9
    exact ⟨by simpa using h9,eqn 3⟩
  · have h11 := eqn 11
    have z1 := earlier 1 (by decide)
    dsimp [edges,ev] at h11
    rw [z1] at h11
    exact ⟨by simpa using h11,eqn 4,eqn 5⟩
  · have h12 := eqn 12
    have z2 := earlier 2 (by decide)
    dsimp [edges,ev] at h12
    rw [z2] at h12
    exact ⟨by simpa using h12,eqn 7,eqn 6⟩

theorem prescribed_of_glued {i : Fin 4} {repair comparison : State} (hr : repair ∈ Glued)
    (hc : comparison ∈ Glued) (ha : ∀ c < i.castSucc, comparison c = repair c) :
    Prescribed i (repair i.castSucc - comparison i.castSucc) :=
  current_prescribed i (Glued.sub_mem hr hc) (fun c h => sub_eq_zero.mpr (ha c h).symm)

end
end Navier.HangingFaceFlux.RepairContract.RectangularSweep.Reflection

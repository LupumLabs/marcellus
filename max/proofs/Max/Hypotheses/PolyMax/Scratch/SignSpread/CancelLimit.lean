import Max.Hypotheses.PolyMax.Scratch.SignSpread.CancelScore
import Max.Hypotheses.PolyMax.Scratch.SignSpread.CancelSplit

/-! # One large opposite pair makes every event test small

Normalize all charges by the size of the pair. At the limiting array
the signed field is identically zero while the unsigned mass has a
positive term, even for a tested source with strength zero. Thus all
labels pass the strict test on every compact set disjoint from the
sites for sufficiently large finite splitting strengths.
-/
namespace Max.Hypotheses.PolyMax.Scratch.SignSpread.CancelLimit

open Electrostatics Challenge Record Set Filter Topology CancelScore CancelSplit EventModel

set_option autoImplicit false
noncomputable section

open Challenge.Path (P)
open EventBarrier

variable {n B : ℕ} {A : P n} {j : Fin n} {p : Fin n → Space} {x : Space}

theorem zero (p : Fin n → Space) (j : Fin n) :
    field (duplicate p j) (balanced j) = fun _ => 0 := by
  have e : split (fun _ => 0) j 1 = balanced j := by
    have f : (Fin.cons 0 (fun _ : Fin n => (0:ℝ)) : Fin (n+1) → ℝ) = 0 := by
      funext k
      refine Fin.cases rfl (fun k => ?_) k
      simp
    rw [split,f,zero_add,one_smul]
  rw [← e,same]
  funext y
  simp [field,Electrostatics.weight]

theorem positive (off : ∀ k, x ≠ p k) (j : Fin n) (i : Fin (n+1)) :
    0 < mass (duplicate p j) (balanced j) i x (exactInput (duplicate p j) x) := by
  apply Finset.sum_pos'
  · intro k _
    unfold massTerm r2 exactInput
    positivity
  refine ⟨0,Finset.mem_univ _,?_⟩
  have h : balanced j 0 = 1 := by simp [balanced,Ne.symm j.succ_ne_zero]
  rw [h]
  have d := dist_pos.mpr (duplicate_off off j 0)
  have d' := dist_pos.mpr (duplicate_off off j i)
  unfold massTerm r2 exactInput
  positivity

theorem pass (off : ∀ k, x ≠ p k) (j : Fin n) (B : ℕ) :
    accepts B (duplicate p j,balanced j) x := by
  refine ⟨duplicate_off off j,fun i => ?_⟩
  have ev : FoldWindow.Event (duplicate p j) (balanced j) i 0 x := by
    rw [FoldWindow.Event,Transport.start]
    refine ⟨⟨duplicate_off off j,by rw [zero]⟩,fun reg => ?_⟩
    have h := reg.2.1
    rw [zero,fderiv_const_apply] at h
    obtain ⟨v,hv⟩ := exists_ne (0:Space)
    exact hv (h (by simp))
  obtain ⟨_,r,k⟩ := (EventZeros.event.mp ev).1
  have m := positive off j i
  have d := dist_pos.mpr (duplicate_off off j i)
  simp only [score,defect,r,k,zero_pow (by decide : (2:ℕ) ≠ 0),
    Finset.sum_const_zero,mul_zero,add_zero,sub_zero]
  unfold r2 tol
  positivity

theorem normalized (A : P n) (j : Fin n) :
    Tendsto (fun s : ℝ => ((add A j s).1,s⁻¹ • (add A j s).2)) atTop
      (𝓝 (duplicate A.1 j,balanced j)) := by
  let r : Fin (n+1) → ℝ := Fin.cons 0 A.2
  have c : Tendsto (fun t : ℝ => t⁻¹ • r + balanced j) atTop
      (𝓝 ((0:ℝ) • r + balanced j)) :=
    (tendsto_inv_atTop_zero.smul tendsto_const_nhds).add tendsto_const_nhds
  rw [zero_smul,zero_add] at c
  apply tendsto_const_nhds.prodMk_nhds
  apply c.congr'
  filter_upwards [eventually_gt_atTop (0:ℝ)] with s pos
  simp only [add,split,smul_add,inv_smul_smul₀ pos.ne',r]

theorem uniform (A : P n) (j : Fin n) (B : ℕ) {K : Set Space}
    (compact : IsCompact K) (off : ∀ y ∈ K, ∀ k, y ≠ A.1 k) :
    ∀ᶠ s : ℝ in atTop, ∀ y ∈ K, accepts B (add A j s) y := by
  have openSet := opened B (n+1)
  have near : ∀ᶠ a in 𝓝 (duplicate A.1 j,balanced j), ∀ y ∈ K, accepts B a y :=
    compact.eventually_forall_of_forall_eventually
      fun y hy => openSet.eventually_mem (pass (off y hy) j B)
  filter_upwards [(normalized A j).eventually near,eventually_gt_atTop (0:ℝ)] with s hs pos
  intro y hy
  refine ⟨(hs y hy).1,fun i => ?_⟩
  have ok := (hs y hy).2 i
  dsimp only at ok
  rw [CancelScore.scale _ _ _ _ _ (inv_pos.mpr pos)] at ok
  exact pos_of_mul_pos_right ok (by positivity)

end
end Max.Hypotheses.PolyMax.Scratch.SignSpread.CancelLimit

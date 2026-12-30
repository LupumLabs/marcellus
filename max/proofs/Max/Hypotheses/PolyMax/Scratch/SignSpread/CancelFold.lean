import Max.Hypotheses.PolyMax.Scratch.SignSpread.CancelSplit

/-! # Preserving the actual augmented derivative at a split site

The increment still goes entirely to the original moving label. On
every nearby offsite point both the force and its spatial derivative
are unchanged for every increment. This proves the full bordered
derivative identity without identifying kernels from weak directions.
-/
namespace Max.Hypotheses.PolyMax.Scratch.SignSpread.CancelFold

open Electrostatics Challenge Folds Record Set Filter Topology Prepared CancelSplit StableTip

set_option autoImplicit false
noncomputable section

open Challenge.Path (P)

variable {n : ℕ} {A : P n} {i j : Fin n} {s : ℝ} {x : Space} {y : Tip}

theorem line_eq (A : P n) (i j : Fin n) (s u : ℝ) :
    line (add A j s).1 (add A j s).2 i.succ u =
    (duplicate A.1 j,split (line A.1 A.2 i u).2 j s) := by
  refine Prod.ext (Generic.sites ..) ?_
  change (line _ _ _ _).2 = split (line A.1 A.2 i u).2 j s
  funext k
  refine Fin.cases ?_ (fun l => ?_) k
  · rw [line,Generic.charge _ _ _ _ (Ne.symm i.succ_ne_zero)]
    exact (split_zero ..).trans (split_zero ..).symm
  simp only [line,Generic.axis,add,Prod.snd_add,Pi.add_apply,split,Fin.cons_succ,
    Pi.single_apply,Fin.succ_inj]
  ring

theorem jac (off : ∀ k, x ≠ A.1 k) (j : Fin n) (s : ℝ) :
    jacobian (duplicate A.1 j) (split A.2 j s) x = jacobian A.1 A.2 x := by
  rw [← fderiv_field (duplicate_off off j),same,fderiv_field off]

theorem test_eq (off : ∀ k, x ≠ A.1 k) (i j : Fin n) (s u : ℝ) (v : Space) :
    system (line (add A j s).1 (add A j s).2 i.succ) (u,x,v) =
      system (line A.1 A.2 i) (u,x,v) := by
  simp only [system,Folds.test,line_eq,same]
  have eq := jac (A := (A.1,(line A.1 A.2 i u).2)) off j s
  simp only at eq
  rw [eq,line,Generic.sites]

theorem preserve (h : Allowed i j s) (good : StableTip.Good i A y) :
    StableTip.Good i.succ (add A j s) y := by
  obtain ⟨live,lt,crit,fold⟩ := good
  have a : (add A j s).2 i.succ = A.2 i := active h
  have b : time (add A j s).2 i.succ y.1 = time A.2 i y.1 := by rw [time,time,a]
  have off := crit.root.1
  rw [line,Generic.sites] at off
  refine ⟨a.trans_ne live,lt,?_,?_⟩
  · rw [b]
    apply critical_of_zero
    · rw [line,Generic.sites]
      exact duplicate_off off j
    exact (test_eq (A := A) off i j s _ _).trans crit.zero
  rw [b]
  let center : State := (time A.2 i y.1,y.2)
  have near : ∀ᶠ w : State in 𝓝 center, ∀ k, w.2.1 ≠ A.1 k :=
    eventually_all.mpr fun k => continuousAt_snd.fst.eventually_ne (off k)
  have eq : system (line (add A j s).1 (add A j s).2 i.succ) =ᶠ[𝓝 center]
      system (line A.1 A.2 i) :=
    near.mono fun w hw => test_eq (A := A) hw i j s w.1 w.2.2
  change Function.Bijective (fderiv ℝ _ center)
  rw [eq.fderiv_eq]
  exact fold

end
end Max.Hypotheses.PolyMax.Scratch.SignSpread.CancelFold

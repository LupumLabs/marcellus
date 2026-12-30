import Max.Hypotheses.PolyMax.Scratch.SignSpread.CancelTransfer

/-! # Whole spatial jets under a spectator split

All orders are those of the actual fixed-strength field at the
specified parameter. The natural scale of the k-th derivative of
a single source is absolute strength divided by distance to the
power k+2. One spectator suffices at every prescribed finite set
of orders, including orders greater than the number of sites.
-/
namespace Max.Hypotheses.PolyMax.Scratch.SignSpread.CancelOrders

open Electrostatics Challenge Filter Topology Record CancelSplit

set_option autoImplicit false
noncomputable section

open Challenge.Path (P)

variable {n : ℕ} {A : P n} {x : Space} {j : Fin n}

theorem varying {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {a : E} {f : E → Space → F}
    (smooth : ∀ k : ℕ, ContDiffAt ℝ k (Function.uncurry f) (a,x)) (k : ℕ) :
    ContinuousAt (fun b : E × Space => ‖iteratedFDeriv ℝ k (f b.1) b.2‖) (a,x) := by
  induction k generalizing F with
  | zero =>
    simp only [norm_iteratedFDeriv_zero]
    exact (smooth 0).continuousAt.norm
  | succ k ih =>
    simp_rw [← norm_iteratedFDeriv_fderiv]
    refine ih (f := fun c => fderiv ℝ (f c)) ?_
    intro m
    have s : ContDiffAt ℝ (m+1 : ℕ) (Function.uncurry (fun b : E × Space => f b.1))
        ((a,x),x) :=
      (smooth (m+1)).comp ((a,x),x) (contDiffAt_fst.fst.prodMk contDiffAt_snd)
    exact s.fderiv (g := Prod.snd) contDiffAt_snd (by simp)

def size (D k : ℕ) (j : Fin n) (A : P n) (x : Space) : ℝ :=
  2^D * ‖iteratedFDeriv ℝ k (field A.1 A.2) x‖ * dist x (A.1 j)^(k+2)

def Small (D : ℕ) (j : Fin n) (A : P n) (x : Space) : Prop :=
  ∀ k : Fin (D+1), size D k j A x < |A.2 j|

theorem cont (off : ∀ i, x ≠ A.1 i) (D k : ℕ) :
    ContinuousAt (Function.uncurry (size D k j)) (A,x) := by
  have f : ContinuousAt (fun b : P n × Space =>
      ‖iteratedFDeriv ℝ k (field b.1.1 b.1.2) b.2‖) (A,x) := by
    apply varying (f := fun C : P n => field C.1 C.2)
    intro m
    change ContDiffAt ℝ m (fun b : P n × Space => field b.1.1 b.1.2 b.2) (A,x)
    apply ContDiffAt.sum
    intro i _
    have p : ContDiffAt ℝ m (fun b : P n × Space => b.1.1 i) (A,x) :=
      (contDiff_apply ℝ Space i).contDiffAt.comp (A,x) contDiffAt_fst.fst
    have q : ContDiffAt ℝ m (fun b : P n × Space => b.1.2 i) (A,x) :=
      (contDiff_apply ℝ ℝ i).contDiffAt.comp (A,x) contDiffAt_fst.snd
    exact (q.div ((contDiffAt_snd.dist ℝ p (off i)).pow 3)
      (pow_ne_zero _ (dist_ne_zero.mpr (off i)))).smul (contDiffAt_snd.sub p)
  have d : Continuous (fun b : P n × Space => dist b.2 (b.1.1 j)) := by fun_prop
  exact (continuousAt_const.mul f).mul (d.continuousAt.pow _)

theorem stable {D : ℕ} (off : ∀ i, x ≠ A.1 i) (h : Small D j A x) :
    ∀ᶠ b : P n × Space in 𝓝 (A,x), Small D j b.1 b.2 := by
  have w : Continuous (fun b : P n × Space => |b.1.2 j|) := by fun_prop
  exact eventually_all.mpr fun k =>
    (cont (A := A) (j := j) off D k).eventually_lt w.continuousAt (h k)

theorem large (D : ℕ) (A : P n) (j : Fin n) (x : Space) :
    ∀ᶠ s in atTop, Small D 0 (add A j s) x := by
  apply eventually_all.mpr
  intro k
  filter_upwards [eventually_gt_atTop (size D k j A x)] with s hs
  simp only [size,add,split_zero,Record.same]
  simpa only [size,duplicate,Fin.cons_zero] using hs.trans_le (le_abs_self s)

end
end Max.Hypotheses.PolyMax.Scratch.SignSpread.CancelOrders

import Max.Hypotheses.PolyMax.Scratch.Diagonal.RaySeriesRecords

/-! # The signed mixture controls the actual normalized error

The common denominator is a moving signed pivot. Its derivative
is included in the contracted test rows before applying the recurrence.
The physical expansion holds locally at every selected position.
-/

namespace Max.Hypotheses.PolyMax.Scratch.Diagonal.RaySeriesVerify

open Electrostatics RayRationalFrame RaySeriesFrame RaySeriesModel RaySeriesCost
open RaySeriesRecords RaySeriesPower RayRationalJet JointProbe Filter Topology Finset
set_option autoImplicit false
noncomputable section

variable {n d : ℕ} {p : Fin n → Space} {q : Fin n → ℝ} {a : Key n}
  {x : Space} {A : JointApprox.Model (Slot n)}

def share (p : Fin n → Space) (q : Fin n → ℝ) (a : Key n) (i : Fin 3) (j : Fin n)
    (x : Space) := factor p q a.1 i j x / pivot p q a x

def error (p : Fin n → Space) (q : Fin n → ℝ) (a : Key n) (d : ℕ) (i : Fin 3) :=
  RaySeriesMixture.rest univ (defect p a.1) (share p q a i) (depth n d)

theorem normalized (i : Fin 3) (k : Fin n) :
    term univ (defect p a.1) (share p q a i) (k.val+1) =
      probe p q a (.inr (i,k)) := by
  funext y
  simp only [term,share,probe,moment,sum_div]
  exact sum_congr rfl fun j _ => by ring

theorem bound (h : Ready p q a x) (ok : Records p q a d A) (i : Fin 3) (v : Space) :
    Bound x v (bill A x v) (error p q a d i) (1/2^d) := by
  have card : (univ : Finset (Fin n)).card = n := by simp
  have nodes (j) (_ : j ∈ univ) : RaySeriesGrowth.Node x v (bill A x v) (defect p a.1 j) :=
    ⟨controls h ok v (.inl j),by
      rw [abs_of_pos (inside h.cone j).1]
      exact (inside h.cone j).2⟩
  have coeff (j) (_ : j ∈ univ) : DifferentiableAt ℝ (share p q a i j) x := by
    obtain ⟨B,_,source⟩ := cost (p := p) (q := q) (f := a.1) i j
    unfold share
    simp only [div_eq_mul_inv]
    exact (smooth (Q := B) source (half_open h)).mul
      ((smooth ok.scale (half_open h)).inv h.pos.ne')
  have start (k : ℕ) (lt : k < (univ : Finset (Fin n)).card) :
      Bound x v (bill A x v) (term univ (defect p a.1) (share p q a i) (k+1)) 1 := by
    let j : Fin n := ⟨k,lt.trans_eq card⟩
    rw [normalized (a := a) i j]
    exact controls h ok v (.inr (i,j))
  have res := RaySeriesEstimate.estimate (by unfold bill; positivity) nodes
    (fun j _ => (inside h.cone j).1.le) coeff start d
  rw [card] at res
  exact res

theorem identity (h : Ready p q a x) (ok : Records p q a d A) (i : Fin 3) :
    ∀ᶠ y in 𝓝 x, field p q y i = ratio (A.P i) y + ratio A.G y * error p q a d i y := by
  have off (j) : x ≠ p j :=
    dist_pos.mp (h.cone.pos.trans_le (h.cone.lower.trans (h.cone.near j)))
  filter_upwards [patch_open h ok,eventually_all.mpr fun j => continuousAt_id.eventually_ne
    (off j)] with y live away
  rw [expand q live.1 away,(ok.source i y live.1).2,(ok.scale y live.1).2,lead,error,
    RaySeriesMixture.rest,mul_sum,← sum_add_distrib]
  refine sum_congr rfl fun j _ => ?_
  rw [share,Function.comp_apply,RayRationalSeries.residual,← mul_assoc,
    mul_div_cancel₀ _ live.2.ne']
  ring

theorem fits (h : Ready p q a x) (ok : Records p q a d A) :
    JointApprox.Fits A (1/2^d) p q x (error p q a d) := by
  refine ⟨fun i => (ok.source i x h.cone.pos).1,(ok.scale x h.cone.pos).1,?_,
    h.pos.trans_eq (ok.scale x h.cone.pos).2.symm,identity h ok,
    fun i => (bound h ok i 0).diff,fun i => (bound h ok i 0).size,
    fun i v => (bound h ok i v).rate⟩
  exact fun j => (readings h ok j).imp_right fun le => le.trans (by norm_num)

end
end Max.Hypotheses.PolyMax.Scratch.Diagonal.RaySeriesVerify

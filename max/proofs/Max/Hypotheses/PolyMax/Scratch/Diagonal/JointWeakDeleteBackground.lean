import Max.Hypotheses.PolyMax.Scratch.Diagonal.JointWeakDeleteObstacle

/-! # Simultaneous nonzero terminal fields at all originally marked sites

The effect of a merge is a single replacement of the coefficient
multiplying the transported charge. For a test at any prescribed
site k, a third label avoids both k and the moving source i.
The new charges can be selected simultaneously in any open
neighborhood, and all these tests remain strict as the sites move.
-/
namespace Max.Hypotheses.PolyMax.Scratch.Diagonal.JointWeakDeleteBackground

open Electrostatics Challenge SignSpread Residual Set Filter Topology
open JointWeakDeleteMerge

set_option autoImplicit false
noncomputable section

variable {n : ℕ} {p : Fin n → Space} {q : Fin n → ℝ}

def Last (p : Fin n → Space) (q : Fin n → ℝ) :=
  ∀ i j k, field p (merge q i j) (p k) ≠ 0

theorem field_at (p : Fin n → Space) (q : Fin n → ℝ) (k : Fin n) :
    field p q (p k) = sumMap (force p k) q := by
  simp [field,weight,eval,force,smul_smul,div_eq_mul_inv]

theorem replace (q : Fin n → ℝ) (i j : Fin n) (w : Fin n → Space) :
    sumMap w (merge q i j) = sumMap (Function.update w i (w j)) q := by
  rw [eval,eval]
  have eq := RaySignedPlan.linear q (edge q i j) w
  rw [Fin.sum_univ_one,← Finset.add_sum_erase _ (Finset.mem_univ i)
    (f := fun k => q k • w k)] at eq
  rw [← Finset.add_sum_erase _ (Finset.mem_univ i)
    (f := fun k => q k • Function.update w i (w j) k)]
  have same : ∑ k ∈ Finset.univ.erase i, q k • Function.update w i (w j) k =
      ∑ k ∈ Finset.univ.erase i, q k • w k :=
    Finset.sum_congr rfl fun k h => by rw [Function.update_of_ne (Finset.mem_erase.mp h).1]
  rw [Function.update_self,same,merge,sub_eq_iff_eq_add.mp eq]
  simp only [edge,smul_sub]
  abel

theorem third (hn : 3 ≤ n) (i k : Fin n) : ∃ l, l ≠ i ∧ l ≠ k := by
  have h : ({i,k} : Finset (Fin n)).card < (Finset.univ : Finset (Fin n)).card := by
    have le := Finset.card_insert_le i ({k} : Finset (Fin n))
    rw [Finset.card_singleton] at le
    rw [Finset.card_univ,Fintype.card_fin]
    omega
  obtain ⟨l,_,miss⟩ := Finset.exists_mem_notMem_of_card_lt_card h
  exact ⟨l,by simpa only [Finset.mem_insert,Finset.mem_singleton,not_or] using miss⟩

theorem dense (hn : 3 ≤ n) (hp : Function.Injective p) : Dense {q | Last p q} := by
  let W (a : Fin n × Fin n × Fin n) :=
    Function.update (force p a.2.2) a.1 (force p a.2.2 a.2.1)
  let D (a : Fin n × Fin n × Fin n) := {q | sumMap (W a) q ≠ 0}
  have op (a) : IsOpen (D a) := isOpen_ne_fun (sumMap _).continuous continuous_const
  have full (a) : Dense (D a) := by
    obtain ⟨l,li,lk⟩ := third hn a.1 a.2.2
    apply general (j := l)
    unfold W
    rw [Function.update_of_ne li]
    have ne := hp.ne lk.symm
    exact smul_ne_zero (inv_ne_zero (pow_ne_zero _ (dist_ne_zero.mpr ne))) (sub_ne_zero.mpr ne)
  refine (dense_iInter_of_isOpen op full).mono ?_
  intro q h i j k
  rw [field_at,replace]
  exact mem_iInter.mp h (i,j,k)

theorem smooth (i j : Fin n) : ContDiff ℝ 1 (fun q => merge q i j) := by
  refine contDiff_pi.mpr fun k => ?_
  simp only [merge,RaySignedPlan.add,edge,Fin.sum_univ_one]
  split_ifs <;> fun_prop

theorem stable (hp : Function.Injective p) (ok : Last p q) :
    ∀ᶠ A : Path.P n in 𝓝 (p,q), Last A.1 A.2 := by
  refine eventually_all.mpr fun i => eventually_all.mpr fun j =>
    eventually_all.mpr fun k => ?_
  have ct : ContinuousAt (fun A : Path.P n => field A.1 (merge A.2 i j) (A.1 k)) (p,q) := by
    simp only [field_at,Residual.field_at,Pole.bg,add_zero]
    rw [ContinuousAt]
    refine tendsto_finsetSum _ fun l hl => ?_
    have ne := hp.ne (Finset.mem_erase.mp hl).1.symm
    have a : Continuous (fun A : Path.P n => A.1 k) := by fun_prop
    have b : Continuous (fun A : Path.P n => A.1 l) := by fun_prop
    have c : Continuous (fun A : Path.P n => merge A.2 i j l) :=
      (continuous_apply l).comp ((smooth i j).continuous.comp continuous_snd)
    exact (c.continuousAt.div ((a.dist b).pow 3).continuousAt
      (pow_ne_zero _ (dist_ne_zero.mpr ne))).smul (a.sub b).continuousAt
  exact ct.eventually_ne (ok i j k)

end
end Max.Hypotheses.PolyMax.Scratch.Diagonal.JointWeakDeleteBackground

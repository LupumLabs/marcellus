import Max.Hypotheses.PolyMax.Scratch.Diagonal.RayShiftTransport

/-! # A lower bound common to all signed clusters

Merge a chosen cluster at one representative without changing
the frame. The cluster's signed net weight is priced against its
separations from nonzero exterior sites only. Internal diameters
enter additively through a single weighted sum. The estimate can
be vacuous for a balanced cluster.
-/

namespace Max.Hypotheses.PolyMax.Scratch.Diagonal.RayShiftCluster

open RayRationalFrame RayShiftFrame RayShiftNodes RayShiftChoice RayShiftMoment
open RayShiftTransport RaySignedPair RayMomentField Resolution.SplitScale Finset
set_option autoImplicit false
noncomputable section

variable {n : ℕ} {p : Fin n → Space} {q : Fin n → ℝ} {f : Chart n} {x : Space}
  {β B : ℝ} {i : Fin n} {S O : Finset (Fin n)}

def merge (q : Fin n → ℝ) (i : Fin n) (S : Finset (Fin n)) : RaySignedPlan.Plan n n :=
  ⟨fun _ => i,id,fun j => if j ∈ S then q j else 0⟩

def toll (p : Fin n → Space) (q : Fin n → ℝ) (x : Space) (i : Fin n)
    (S : Finset (Fin n)) :=
  ∑ j ∈ S, |q j| * dist (p i) (p j) / min (dist x (p i)) (dist x (p j)) ^ 4

theorem sum (q : Fin n → ℝ) (hit : i ∈ S) :
    RaySignedPlan.add q (merge q i S) i = ∑ j ∈ S, q j := by
  simp only [RaySignedPlan.add,merge,id_eq,if_true,sum_sub_distrib]
  rw [sum_ite_eq,if_pos (mem_univ i),if_pos hit,← sum_filter,filter_mem_eq_inter,univ_inter]
  ring

theorem clear (q : Fin n → ℝ) (j : Fin n) (ne : j ≠ i) :
    RaySignedPlan.add q (merge q i S) j = if j ∈ S then 0 else q j := by
  simp only [RaySignedPlan.add,merge,id_eq,if_neg ne,sum_sub_distrib,sum_const_zero]
  rw [sum_ite_eq,if_pos (mem_univ j)]
  split <;> ring

theorem exact (p : Fin n → Space) (q : Fin n → ℝ) (x : Space) (i : Fin n)
    (S : Finset (Fin n)) : edges p (merge q i S) x 3 = toll p q x i S := by
  unfold edges toll
  rw [← univ_inter S,← filter_mem_eq_inter,Finset.sum_filter]
  refine sum_congr rfl fun j _ => ?_
  simp only [merge,id_eq,radius]
  by_cases hj : j ∈ S <;> simp [hj]

variable [NeZero n]

theorem block (h : Fits p f x) (choose : Chosen p f x β)
    (top : Ceiling p q f β x B) (hit : i ∈ S) (out : i ∉ O)
    (full : ∀ j ∉ S, q j ≠ 0 → j ∈ O) :
    gap p x * |∑ j ∈ S, q j| / (1280000 * dist x (p i)^3) *
      RayShiftMask.guard p x i O ≤ B + 907875 * gap p x * toll p q x i S := by
  let T := merge q i S
  have support (j) (ne : j ≠ i) (miss : j ∉ O) : RaySignedPlan.add q T j = 0 := by
    rw [clear q j ne]
    split
    · rfl
    next hj => exact by_contra (fun nz => miss (full j hj nz))
  rw [← sum q hit]
  apply amount h choose _ out support
  intro r
  have u := moved h choose.1 q T r
  have le := abs_sub_le (moment p (RaySignedPlan.add q T) f β r x)
    (moment p q f β r x) 0
  rw [sub_zero,sub_zero] at le
  rw [← exact p q x i S,add_comm]
  exact le.trans (add_le_add u (top r))

theorem cluster (h : Fits p f x) (choose : Chosen p f x β)
    (top : Ceiling p q f β x B) (hit : i ∈ S) :
    gap p x * |∑ j ∈ S, q j| / (1280000 * dist x (p i)^3) *
      RayShiftMask.guard p x i (univ \ S) ≤ B + 907875 * gap p x * toll p q x i S :=
  block h choose top hit (by simp [hit]) fun _ hj _ => mem_sdiff.mpr ⟨mem_univ _,hj⟩

end
end Max.Hypotheses.PolyMax.Scratch.Diagonal.RayShiftCluster

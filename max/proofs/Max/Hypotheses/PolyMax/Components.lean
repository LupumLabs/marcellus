import Max.Hypotheses.PolyMax.Peaks
import Mathlib.Algebra.MvPolynomial.CommRing
import Mathlib.Analysis.Normed.Module.Convex

/-! # Polynomial separators in bounded regions

A positive factor vanishing on the boundary localizes the peak bound.
For boxes the product of the endpoint factors suffices.
-/

namespace Max.Hypotheses.PolyMax

open MvPolynomial Set Topology

set_option autoImplicit false
noncomputable section

variable {σ ι : Type*} [Fintype σ] {a b x : σ → ℝ} {D : ℕ}

/-- Strict inequalities in every coordinate. -/
def Box (a b : σ → ℝ) : Set (σ → ℝ) := {x | ∀ i, x i ∈ Ioo (a i) (b i)}

private theorem box_open (a b : σ → ℝ) : IsOpen (Box a b) := by
  simpa [Set.pi, Box] using isOpen_set_pi (s := fun i => Ioo (a i) (b i))
    (finite_univ : (univ : Set σ).Finite) (fun _ _ => isOpen_Ioo)

private def barrier (a b : σ → ℝ) : MvPolynomial σ ℝ :=
  ∏ i, (X i - C (a i)) * (C (b i) - X i)

private theorem barrier_degree (a b : σ → ℝ) :
    (barrier a b).totalDegree ≤ 2 * Fintype.card σ := by
  refine (totalDegree_finsetProd ..).trans ?_
  have le (i : σ) : ((X i - C (a i)) * (C (b i) - X i)).totalDegree ≤ 2 := by
    refine (totalDegree_mul ..).trans ?_
    exact (Nat.add_le_add (totalDegree_sub ..) (totalDegree_sub ..)).trans (by simp)
  simpa [mul_comm] using Finset.sum_le_sum (s := Finset.univ) (fun i _ => le i)

private theorem barrier_pos (h : x ∈ Box a b) : 0 < eval x (barrier a b) := by
  rw [barrier, map_prod]
  refine Finset.prod_pos fun i _ => ?_
  simp only [map_mul, map_sub, eval_X, eval_C]
  exact mul_pos (sub_pos.mpr (h i).1) (sub_pos.mpr (h i).2)

private theorem box_of_ne (h : x ∈ Icc a b) (ne : eval x (barrier a b) ≠ 0) :
    x ∈ Box a b := by
  rw [barrier, map_prod] at ne
  intro i
  have hn := Finset.prod_ne_zero_iff.mp ne i (Finset.mem_univ _)
  simp only [map_mul, map_sub, eval_C, eval_X, mul_ne_zero_iff, sub_ne_zero] at hn
  exact ⟨(h.1 i).lt_of_ne hn.1.symm, (h.2 i).lt_of_ne hn.2.symm⟩

omit [Fintype σ] in
private theorem component_closed_within {U : Set (σ → ℝ)} (hx : x ∈ U)
    {z : σ → ℝ} (hz : z ∈ closure (connectedComponentIn U x)) (hu : z ∈ U) :
    z ∈ connectedComponentIn U x := by
  have h : IsPreconnected (insert z (connectedComponentIn U x)) :=
    isPreconnected_connectedComponentIn.subset_closure (subset_insert ..)
      (insert_subset hz subset_closure)
  exact h.subset_connectedComponentIn (mem_insert_of_mem _ (mem_connectedComponentIn hx))
    (insert_subset hu (connectedComponentIn_subset ..)) (mem_insert ..)

/-- Count the positive components inside V by a polynomial that vanishes
on its boundary. Only the values on the compact enclosure matter. -/
theorem bounded_component_bound [Fintype ι] {V W : Set (σ → ℝ)}
    {p w : MvPolynomial σ ℝ} {d : ℕ} (deg : p.totalDegree ≤ D) (dw : w.totalDegree ≤ d)
    (hd : 0 < D+d) (op : IsOpen V) (compact : IsCompact W) (sub : V ⊆ W)
    (wall : ∀ z ∈ W, eval z w ≠ 0 → z ∈ V) (positive : ∀ z ∈ V, 0 < eval z w)
    {y : ι → σ → ℝ} (mem : ∀ i, y i ∈ V) (pos : ∀ i, 0 < eval (y i) p)
    (sep : Function.Injective fun i => connectedComponentIn (V ∩ {z | 0 < eval z p}) (y i)) :
    Fintype.card ι ≤ (D + d) ^ Fintype.card σ := by
  let U := V ∩ {z | 0 < eval z p}
  let K (i : ι) := closure (connectedComponentIn U (y i))
  have ui (i : ι) : y i ∈ U := ⟨mem i, pos i⟩
  have openU : IsOpen U := op.inter (isOpen_lt continuous_const p.continuous_eval)
  have incl (i : ι) : K i ⊆ W :=
    closure_minimal ((connectedComponentIn_subset ..).trans
      (inter_subset_left.trans sub)) compact.isClosed
  have inside (i : ι) (z : σ → ℝ) (hz : z ∈ K i) (hp : 0 < eval z (p * w)) :
      z ∈ connectedComponentIn U (y i) := by
    rw [map_mul] at hp
    have hb := wall z (incl i hz) (right_ne_zero_of_mul hp.ne')
    exact component_closed_within (ui i) hz ⟨hb, pos_of_mul_pos_left hp (positive z hb).le⟩
  refine peak_bound (K := K) (p := p * w) hd
    ((totalDegree_mul ..).trans (Nat.add_le_add deg dw))
    (fun i => compact.of_isClosed_subset isClosed_closure (incl i)) ?_ ?_ ?_
  · exact fun i z hz hp => Filter.mem_of_superset
      (openU.connectedComponentIn.mem_nhds (inside i z hz hp)) subset_closure
  · exact fun i => ⟨y i, subset_closure (mem_connectedComponentIn (ui i)),
      by rw [map_mul]; exact mul_pos (pos i) (positive _ (mem i))⟩
  · exact fun i j z hi hj hp => sep ((connectedComponentIn_eq (inside i z hi hp)).trans
      (connectedComponentIn_eq (inside j z hj hp)).symm)

/-- Distinct components of the positive locus inside an open box. -/
theorem box_component_bound [Nonempty σ] [Fintype ι] {p : MvPolynomial σ ℝ}
    (deg : p.totalDegree ≤ D) {y : ι → σ → ℝ}
    (mem : ∀ i, y i ∈ Box a b) (pos : ∀ i, 0 < eval (y i) p)
    (sep : Function.Injective fun i =>
      connectedComponentIn (Box a b ∩ {z | 0 < eval z p}) (y i)) :
    Fintype.card ι ≤ (D + 2 * Fintype.card σ) ^ Fintype.card σ := by
  refine bounded_component_bound deg (barrier_degree a b) (by positivity)
    (box_open a b) isCompact_Icc ?_ (fun _ => box_of_ne) (fun _ => barrier_pos) mem pos sep
  exact fun _ hz => ⟨fun j => (hz j).1.le, fun j => (hz j).2.le⟩

end
end Max.Hypotheses.PolyMax

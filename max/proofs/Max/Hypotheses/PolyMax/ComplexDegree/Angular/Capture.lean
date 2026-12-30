import Max.Hypotheses.PolyMax.ComplexDegree.Angular.Bins
import Max.Hypotheses.PolyMax.ComplexDegree.Angular.Energy

/-! # Capturing a polynomial share of all positive lifts -/

namespace Max.Hypotheses.PolyMax.ComplexDegree.Angular

open Filter Topology
open Annulus ComplexRoots

set_option autoImplicit false
noncomputable section

open Finset Lift Moments.PathTest

variable {m n : ℕ} {p : Fin n → Space} {x : Fin m → Space}

/-- The collision bound needs only distinct endpoints on each edge.
Edges may repeat, share one endpoint or form disconnected graphs. -/
theorem capture_edges {a b : Fin n → Space} (distinct : ∀ i, a i ≠ b i)
    (left : ∀ j i, x j ≠ a i) (right : ∀ j i, x j ≠ b i) (s : Finset (Fin n)) :
    (m:ℝ)^2 ≤ regions n *
      ∑ j, ∑ k, ∏ i ∈ s, (1 + cosine (x k) (x j) (a i) (b i))/2 := by
  let F (i : Fin n) (u : Fin m × Fin m) := (1 + cosine (x u.2) (x u.1) (a i) (b i))/2
  let G (i : Fin n) (c : Choice) (u : Fin m × Fin m) : ℝ :=
    if bin c (direction (x u.2) (a i) (b i)) = bin c (direction (x u.1) (a i) (b i)) then 1 else 0
  have range (i u) : 0 ≤ F i u ∧ F i u ≤ 1 := by
    have h : |cosine (x u.2) (x u.1) (a i) (b i)| ≤ 1 := cosine_bounds ..
    obtain ⟨lo,hi⟩ := abs_le.mp h
    unfold F
    constructor <;> linarith
  have step (i) (w : Fin m × Fin m → ℝ) (hw : ∀ j, 0 ≤ w j) :
      ∃ b, -1 * (∑ j, w j * F i j) ≤ -1 * ∑ j, w j * G i b j := by
    obtain ⟨t,le⟩ := choose_bin (distinct i) (fun u => x u.2) (fun u => x u.1)
      (fun u => left u.2 _) (fun u => right u.2 _) (fun u => left u.1 _) (fun u => right u.1 _) w hw
    refine ⟨t,?_⟩
    rw [neg_one_mul,neg_one_mul,neg_le_neg_iff]
    exact le
  obtain ⟨t,le⟩ := select_product univ (-1) F G (fun i u => (range i u).1)
    (by intros; unfold G; split <;> norm_num) step
  rw [neg_one_mul,neg_one_mul,neg_le_neg_iff] at le
  let f := edgeLabel a b x t
  have lower : collisions f ≤ ∑ u, ∏ i, G i (t i) u := by
    refine sum_le_sum fun u _ => ?_
    split
    · rename_i h
      exact (prod_eq_one fun i _ => if_pos (congrFun h.symm i)).ge
    exact prod_nonneg fun i _ => by unfold G; split <;> norm_num
  refine (collision_bound f (edge_label_bound distinct left right t)).trans
    (mul_le_mul_of_nonneg_left (lower.trans (le.trans ?_)) (Nat.cast_nonneg _))
  rw [Fintype.sum_prod_type]
  refine sum_le_sum fun j _ => sum_le_sum fun k _ => ?_
  exact prod_le_prod_of_subset_of_le_one (subset_univ s)
    (fun i _ => (range i (j,k)).1) (fun i _ _ => (range i (j,k)).2)

/-- A weighted collision argument. The test order is arbitrary and the list
need not be injective or consist of roots. -/
theorem capture (hn : 2 ≤ n) (hp : Function.Injective p) (off : ∀ j i, x j ≠ p i)
    (e : Equiv.Perm (Fin n)) (s : Finset (Fin n)) :
    (m:ℝ)^2 ≤ regions n *
      ∑ j, ∑ k, (kernel p e s (x j) (physical p (x k))).re := by
  simp_rw [physical_value,Complex.ofReal_re]
  exact capture_edges (a := fun i => p (e i)) (b := fun i => p (e (finRotate n i)))
    (fun i => hp.ne (edge_ne hn e i)) (fun j _ => off j _) (fun j _ => off j _) s

theorem exists_center (hn : 2 ≤ n) (hp : Function.Injective p) (off : ∀ j i, x j ≠ p i)
    (e : Equiv.Perm (Fin n)) (s : Finset (Fin n)) (hm : 0 < m) :
    ∃ j, (m:ℝ) ≤ regions n * ∑ k, (kernel p e s (x j) (physical p (x k))).re := by
  by_contra! small
  haveI : Nonempty (Fin m) := ⟨⟨0,hm⟩⟩
  have le := capture hn hp off e s
  rw [mul_sum] at le
  have lt := sum_lt_sum_of_nonempty univ_nonempty fun j _ => small j
  rw [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,← sq] at lt
  exact lt.not_ge le

end
end Max.Hypotheses.PolyMax.ComplexDegree.Angular

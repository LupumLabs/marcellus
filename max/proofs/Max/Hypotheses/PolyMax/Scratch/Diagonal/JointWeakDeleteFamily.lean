import Max.Hypotheses.PolyMax.Scratch.Diagonal.JointWeakDeleteIndex
import Max.Hypotheses.PolyMax.Scratch.Diagonal.JointWeakDelete

/-! # Counting through a common merge without derivative estimates

All regions use one fixed deleted array. A single perturbation of
that shortened array simultaneously preserves each signed count.
Consequently the total old count costs at most the new maximum
plus twice the sum of the regional minority counts. On the old
side only qualitative regularity of the equilibria is required.
-/
namespace Max.Hypotheses.PolyMax.Scratch.Diagonal.JointWeakDeleteFamily

open Challenge Electrostatics JointWeakDeleteRegion JointWeakDeleteIndex
open JointWeakDeleteMerge JointWeakDeletePair JointWeakDeleteError
open Filter Topology Resolution.SplitScale Conditioned

set_option autoImplicit false
noncomputable section

variable {n m : ℕ} {p : Fin n → Space} {q Q : Fin n → ℝ}
  {U : Set Space} {ι : Type*} [Fintype ι] {V : ι → Set Space}

def drop (p : Fin (m+1) → Space) (Q : Fin (m+1) → ℝ) (i : Fin (m+1)) : Path.P m :=
  (p ∘ i.succAbove,Q ∘ i.succAbove)

theorem shrink {p : Fin (m+1) → Space} {q Q : Fin (m+1) → ℝ} {i : Fin (m+1)}
    (zero : Q i = 0) (h : Region p q p Q U) :
    Region p q (drop p Q i).1 (drop p Q i).2 U := by
  have e : field (drop p Q i).1 (drop p Q i).2 = field p Q := by
    funext y
    rw [field,field,Fin.sum_univ_succAbove (n := m) _ i]
    simp only [weight,zero,zero_div,zero_smul,zero_add,drop,Function.comp_apply]
  refine ⟨h.op,h.compact,h.before,fun _ hy _ => h.after _ hy _,?_⟩
  unfold Margin
  rw [e]
  exact h.edge

theorem simultaneous {p : Fin (m+1) → Space} {q Q : Fin (m+1) → ℝ} {i : Fin (m+1)}
    (hm : 0 < m) (zero : Q i = 0) (r : Regular p q)
    (regions : ∀ j, Region p q p Q (V j)) :
    ∃ᶠ B in 𝓝 (drop p Q i), Chamber.AllGood (Height.parameters B.1 B.2) ∧
      ∀ j, Region p q B.1 B.2 (V j) ∧
        signed p q (part p q (V j)) = signed B.1 B.2 (part B.1 B.2 (V j)) := by
  refine (JointWeakDeleteStable.joint (A := drop p Q i) hm
    (fun j => shrink zero (regions j))).mono ?_
  exact fun _ h => ⟨h.1,fun j => ⟨h.2 j,preserve r h.1.good.regular (h.2 j)⟩⟩

theorem count (hn : 2 ≤ n) (zero : ∃ i, Q i = 0) (r : Regular p q)
    (sep : Pairwise fun i j => Disjoint (V i) (V j))
    (regions : ∀ i, Region p q p Q (V i)) :
    ∑ i, (part p q (V i)).card ≤ maxCount (n-1) + 2 * ∑ i, minority p q (V i) := by
  cases n with
  | zero => omega
  | succ m =>
    obtain ⟨i,hi⟩ := zero
    obtain ⟨B,ok,keep⟩ := (simultaneous (by omega : 0 < m) hi r regions).exists
    have eq := total (fun j => (keep j).1) r ok.good.regular
    have le := price ok.good.injective ok.good.active sep
    change (∑ i, (part B.1 B.2 (V i)).card) ≤ maxCount m at le
    rw [Nat.succ_sub_one]
    omega

variable [NeZero n] {x : Space} {δ τ : ℝ} {d : ℕ} {i j : Fin n}

def Protected (p : Fin n → Space) (q : Fin n → ℝ) (δ : ℝ) (x : Space) (U : Set Space) :=
  IsOpen U ∧ (∀ y ∈ closure U, dist x y ≤ gap p x / 2) ∧
    ∀ y ∈ frontier U, 64 * δ * gap p x * slope p q x < ‖field p q y‖

theorem region (off : ∀ i, x ≠ p i) (err : Error p q Q x δ)
    (ok : Protected p q δ x U) : Region p q p Q U := by
  have a : Away p U := fun _ h => offsite off (ok.2.1 _ h)
  have c := (isCompact_closedBall x (gap p x / 2)).of_isClosed_subset isClosed_closure
    (show closure U ⊆ Metric.closedBall x (gap p x / 2) from fun y hy =>
      Metric.mem_closedBall.mpr ((dist_comm y x).trans_le (ok.2.1 y hy)))
  exact ⟨ok.1,c,a,a,fun y hy => (err y (ok.2.1 y (frontier_subset_closure hy))).1.trans_lt
    (ok.2.2 y hy)⟩

theorem weak (hn : 2 ≤ n) (hp : Function.Injective p) (active : ∃ i, q i ≠ 0)
    (r : Regular p q) (best : Best p q i j) (dp : 0 < δ) (one : δ ≤ 1)
    (tn : 0 ≤ τ) (tol : τ ≤ JointWeakDeleteGuard.cost n δ)
    (sep : Pairwise fun a b => Disjoint (V a) (V b))
    (anchors : ∀ a, ∃ x, Equilibrium p q x ∧ x ∈ JointWeak.weak p q τ d ∧
      Protected p q δ x (V a)) :
    ∑ a, (part p q (V a)).card ≤ maxCount (n-1) + 2 * ∑ a, minority p q (V a) := by
  apply count hn (Q := merge q i j) ⟨i,zero q best.ne⟩ r sep
  intro a
  obtain ⟨z,hz,dim,ok⟩ := anchors a
  exact region hz.1 (JointWeakDelete.compare best hp active dp one tn tol hz dim) ok

end
end Max.Hypotheses.PolyMax.Scratch.Diagonal.JointWeakDeleteFamily

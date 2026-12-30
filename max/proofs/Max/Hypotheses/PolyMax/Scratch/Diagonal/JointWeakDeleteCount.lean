import Max.Hypotheses.PolyMax.Scratch.Diagonal.JointWeakDeleteGain
import Max.Hypotheses.PolyMax.SignSpread.GenericDense

/-! # Distinct labels after a zero-strength deletion

The surviving point is labeled by its old reach ball. If two such
balls meet, the larger old ball excludes the other center unless
the starts agree. This works even with different gains and gaps.
The target label may have zero net charge. Perturb the resulting
array of n−1 labels only after the finite list of new regular roots
is fixed, and retain them all while making every charge active.
-/
namespace Max.Hypotheses.PolyMax.Scratch.Diagonal.JointWeakDeleteCount

open Electrostatics Conditioned Resolution.SplitScale JointWeakDeleteGain
open JointWeakDeleteError Challenge SignSpread Filter Topology Set

set_option autoImplicit false
noncomputable section

variable {n m : ℕ} {p : Fin n → Space} {q Q : Fin n → ℝ}
  {x y z : Space} {δ : ℝ} {L M : ℕ} {T : Finset Space}

theorem regular_bound {J : Type} [Fintype J] (hn : 0 < n) {y : J → Space}
    (inj : Function.Injective y) (reg : ∀ i, Nondegenerate p q (y i)) :
    Fintype.card J ≤ maxCount n := by
  choose f init cont stay using fun j => regular_branch (reg j)
  have distinct := eventually_injective_family cont (by simpa only [init] using inj)
  obtain ⟨A,good,apart,all⟩ :=
    ((GenericDense.fresh hn (p,q)).and_eventually (distinct.and (eventually_all.mpr stay))).exists
  have sub : range (fun j => f j A) ⊆ isolatedLocus A.1 A.2 :=
    le_isolated _ (range_subset_iff.mpr fun j => mem_nondegenerate_iff.mpr (all j))
  have h := (encard_mono sub).trans (isolated_le_maxCount good.good.injective good.good.active)
  simpa using apart.encard_range.trans h

theorem remove {p : Fin (m+1) → Space} {q : Fin (m+1) → ℝ} {i : Fin (m+1)}
    (zero : q i = 0) (reg : Nondegenerate p q x) :
    Nondegenerate (p ∘ i.succAbove) (q ∘ i.succAbove) x := by
  have e : field p q = field (p ∘ i.succAbove) (q ∘ i.succAbove) := by
    funext y
    rw [field,Fin.sum_univ_succAbove _ i,field]
    simp only [weight,zero,zero_div,zero_smul,zero_add,Function.comp_apply]
  refine ⟨⟨fun j => reg.1.1 _,?_⟩,?_⟩
  · rw [← e,reg.1.2]
  rw [← e]
  exact reg.2

theorem deleted {J : Type} [Fintype J] (hn : 2 ≤ n) (zero : ∃ i, Q i = 0)
    {y : J → Space} (inj : Function.Injective y) (reg : ∀ i, Nondegenerate p Q (y i)) :
    Fintype.card J ≤ maxCount (n-1) := by
  cases n with
  | zero => omega
  | succ m =>
    obtain ⟨i,e⟩ := zero
    exact regular_bound (n := m) (by omega) inj (fun j => remove e (reg j))

variable [NeZero n]

theorem distinct (active : ∃ i, q i ≠ 0) (rx : Equilibrium p q x) (ry : Equilibrium p q y)
    (gx : Gain p q x L) (gy : Gain p q y M)
    (hx : dist x z < reach p x L) (hy : dist y z < reach p y M) : x = y := by
  rcases le_total (reach p x L) (reach p y M) with h|h
  · apply (same active ry gy _ rx.2).symm
    linarith only [h,hx,hy,dist_triangle_right y x z]
  apply same active rx gx _ ry.2
  linarith only [h,hx,hy,dist_triangle_right x y z]

theorem retain (active : ∃ i, q i ≠ 0) (dp : 0 < δ)
    (ok : ∀ x ∈ T, Equilibrium p q x ∧ Error p q Q x δ ∧
      ∃ L, Gain p q x L ∧ Safe L δ) :
    ∃ y : T → Space, Function.Injective y ∧
      ∀ i, Nondegenerate p Q (y i) ∧
        ∃ L, Gain p q i.val L ∧ Safe L δ ∧ dist i.val (y i) < reach p i.val L := by
  choose k g cost using fun i : T => (ok i.val i.property).2.2
  have root (i : T) := (ok i.val i.property).1
  choose y inside reg using fun i : T =>
    persist active (root i) (g i) dp (cost i) (ok i.val i.property).2.1
  refine ⟨y,?_,fun i => ⟨reg i,k i,g i,cost i,inside i⟩⟩
  intro i j eq
  exact Subtype.ext (distinct active (root i) (root j) (g i) (g j)
    (inside i) (by rw [eq]; exact inside j))

theorem count (hn : 2 ≤ n) (active : ∃ i, q i ≠ 0) (dp : 0 < δ) (zero : ∃ i, Q i = 0)
    (ok : ∀ x ∈ T, Equilibrium p q x ∧ Error p q Q x δ ∧
      ∃ L, Gain p q x L ∧ Safe L δ) :
    T.card ≤ maxCount (n-1) := by
  obtain ⟨_,inj,reg⟩ := retain active dp ok
  simpa only [Fintype.card_coe] using deleted hn zero inj (fun i => (reg i).1)

end
end Max.Hypotheses.PolyMax.Scratch.Diagonal.JointWeakDeleteCount

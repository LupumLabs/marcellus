import Max.Hypotheses.PolyMax.Scratch.Diagonal.JointWeakDeleteRefine

/-! # A common perturbation after partial deposit

The adjustment tends to zero on the shortened input. The one-unit
orientation bound holds on a neighborhood before any component is
selected. For each sufficiently small positive adjustment choose a
single generic shortened field after taking the whole finite family.
-/
namespace Max.Hypotheses.PolyMax.Scratch.Diagonal.JointWeakDeleteLess

open Electrostatics Challenge Index Filter Topology
open JointWeakDeleteMerge JointWeakDeleteEnds JointWeakDeleteAdjust JointWeakDeleteTips
open JointWeakDeleteFit JointWeakDeleteRegion JointWeakDeleteFamily JointWeakDeleteRefine
open JointWeakDeleteIndex JointWeakDeletePartition JointWeakDeleteDebit

set_option autoImplicit false
noncomputable section

variable {m n : ℕ} {p : Fin (m+1) → Space} {q : Fin (m+1) → ℝ} {i j : Fin (m+1)}
  {t : ℝ}

theorem compatible (p : Fin (m+1) → Space) (active : ∀ k, q k ≠ 0)
    (mass : (∑ k, q k) ≠ 0) (ne : i ≠ j) :
    ∀ᶠ a in 𝓝[>] (0:ℝ), ∀ᶠ B in 𝓝 (drop p (adjust q i j a) i),
      orientation (∑ k, B.2 k) = orientation (∑ k, q k) ∧
      |(∑ k, orientation (q k)) - ∑ k, orientation (B.2 k)| ≤ 1 := by
  have ct : Continuous (fun a => drop p (adjust q i j a) i) :=
    continuous_const.prodMk (continuous_pi fun k =>
      (continuous_apply (i.succAbove k)).comp (JointWeakDeleteAdjust.continuous q i j))
  have lim := (ct.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Set.Ioi 0))
  rw [at_zero] at lim
  exact lim.eventually (JointWeakDeleteOrientation.balance p active ne mass).eventually_nhds

theorem assigned (hm : 0 < m) (hp : Function.Injective p) (active : ∀ k, q k ≠ 0)
    (mass : (∑ k, q k) ≠ 0) (r : Regular p q) (dir : Directed q i j) (big : 1 < t) :
    ∀ᶠ a in 𝓝[>] (0:ℝ), Fit p q i j t a ∧
      ∃ᶠ B in 𝓝 (drop p (adjust q i j a) i),
        Chamber.AllGood (Height.parameters B.1 B.2) ∧
        (∀ k, signed p q (part p q (family p q i j a k)) =
          signed B.1 B.2 (part B.1 B.2 (family p q i j a k))) ∧
        (JointWeakDeleteIndex.all p q).card + 2 * cost B.1 B.2 (family p q i j a) ≤
          (JointWeakDeleteIndex.all B.1 B.2).card + 2 * cost p q (family p q i j a) + 1 := by
  filter_upwards [compatible p active mass dir.ne,works hp active mass dir.ne big]
    with a near fit
  refine ⟨fit,((simultaneous hm (vanish q dir.ne a) r
    (eligible fit mass)).and_eventually near).mono ?_⟩
  rintro B ⟨⟨good,keep⟩,ori,delta⟩
  have same := fun k => (keep k).2
  refine ⟨good,same,transfer r good.good.regular (separate p q i j a) same ?_⟩
  have h := JointWeakDeletePartition.balance hp active r mass
  have k := JointWeakDeletePartition.balance (p := B.1) (q := B.2)
    good.good.injective good.good.active good.good.regular good.good.mass
  rw [ori] at k
  rw [eq_sub_of_add_eq h,eq_sub_of_add_eq k,sub_sub_sub_cancel_left,abs_sub_comm,Nat.cast_one]
  exact delta

theorem enough {p : Fin n → Space} {q : Fin n → ℝ} {i j : Fin n}
    (hn : 2 ≤ n) (hp : Function.Injective p) (active : ∀ k, q k ≠ 0)
    (mass : (∑ k, q k) ≠ 0) (r : Regular p q) (dir : Directed q i j) (big : 1 < t) :
    ∃ a, Fit p q i j t a ∧ (JointWeakDeleteIndex.all p q).card ≤
      maxCount (n-1) + 2 * cost p q (family p q i j a) + 1 := by
  cases n with
  | zero => omega
  | succ m =>
    obtain ⟨a,fit,spec⟩ := (assigned (by omega : 0 < m) hp active mass r dir big).exists
    obtain ⟨B,good,_,low⟩ := spec.exists
    have high := JointWeakDeleteDebit.limit (p := B.1) (q := B.2)
      good.good.injective good.good.active
    exact ⟨a,fit,by rw [Nat.succ_sub_one]; omega⟩

end
end Max.Hypotheses.PolyMax.Scratch.Diagonal.JointWeakDeleteLess

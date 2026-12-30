import Max.Hypotheses.PolyMax.Scratch.Diagonal.JointWeakDeleteTube

/-! # One simultaneous signed count through the moving tubes

For every tolerance the common shortened witness can be taken
arbitrarily close to full deposit. Endpoints assigned the same
cell, including in the complement, lie in a single component of
the same unadjusted test. The absolute sign loss is at most one.
-/
namespace Max.Hypotheses.PolyMax.Scratch.Diagonal.JointWeakDeleteQuota

open Electrostatics Finset Filter Topology Challenge Index
open JointWeakDeleteMerge JointWeakDeleteAdjust JointWeakDeleteTips
open JointWeakDeleteRegion JointWeakDeleteChord JointWeakDeleteNest JointWeakDeleteTube
open JointWeakDeleteIndex JointWeakDeletePartition JointWeakDeleteFamily JointWeakDeleteDebit
open JointWeakDeleteBarrier
open scoped Classical

set_option autoImplicit false
noncomputable section

variable {n m : ℕ} {p : Fin n → Space} {q : Fin n → ℝ} {i j : Fin n}
  {x y : Space} {a u : ℝ}

def cells (p : Fin n → Space) (q : Fin n → ℝ) (i j : Fin n) (a : ℝ) :=
  ((JointWeakDeleteIndex.all p q).image (tube p q i j a)).filter (Away p)

abbrev family (p : Fin n → Space) (q : Fin n → ℝ) (i j : Fin n) (a : ℝ) :
    cells p q i j a → Set Space := Subtype.val

theorem recover {U : cells p q i j a} (hx : x ∈ U.val) : tube p q i j a x = U.val := by
  obtain ⟨z,_,e⟩ := mem_image.mp (mem_filter.mp U.property).1
  rw [← e] at hx ⊢
  exact (connectedComponentIn_eq hx).symm

theorem separate (p : Fin n → Space) (q : Fin n → ℝ) (i j : Fin n) (a : ℝ) :
    Pairwise fun k l => Disjoint (family p q i j a k) (family p q i j a l) :=
  fun _ _ ne => Set.disjoint_left.mpr fun _ hu hv =>
    ne (Subtype.ext ((recover hu).symm.trans (recover hv)))

theorem eligible (fit : Fits p q i j u a) (nz : (∑ i, q i) ≠ 0) (U : cells p q i j a) :
    Barrier p q p (adjust q i j a) (family p q i j a U) := by
  obtain ⟨z,_,e⟩ := mem_image.mp (mem_filter.mp U.property).1
  have clear := (mem_filter.mp U.property).2
  rw [family,← e]
  exact valid fit nz (e.symm ▸ clear)

theorem outside (fit : Fits p q i j u a) (r : Regular p q)
    (hx : x ∈ part p q (complete (family p q i j a) none)) :
    ¬ Away p (tube p q i j a x) := by
  intro ok
  obtain ⟨all,out⟩ := mem_filter.mp hx
  let C : cells p q i j a := ⟨_,mem_filter.mpr ⟨mem_image_of_mem _ all,ok⟩⟩
  exact out (Set.mem_iUnion.mpr ⟨C,keeps fit ((member r).mp all)⟩)

theorem same_cell (hp : Function.Injective p) (active : ∀ k, q k ≠ 0) (dir : Directed q i j)
    (fit : Fits p q i j u a) (r : Regular p q) (k : Option (cells p q i j a))
    (hx : x ∈ part p q (complete (family p q i j a) k))
    (hy : y ∈ part p q (complete (family p q i j a) k)) :
    y ∈ connectedComponentIn (sweep p q (merge q i j) u) x := by
  apply sub fit
  cases k with
  | none =>
    rw [same hp active dir fit (outside fit r hx) (outside fit r hy)]
    exact keeps fit ((mem r).mp hy).2
  | some U =>
    have loc : x ∈ U.val := ((mem r).mp hx).1
    rw [recover loc]
    exact ((mem r).mp hy).1

section Shorten

variable {p : Fin (m+1) → Space} {q : Fin (m+1) → ℝ} {i j : Fin (m+1)}

theorem assigned (hm : 0 < m) (hp : Function.Injective p) (active : ∀ k, q k ≠ 0)
    (mass : (∑ k, q k) ≠ 0) (r : Regular p q) (dir : Directed q i j) (big : 0 < u) :
    ∀ᶠ a in 𝓝[>] (0:ℝ), Fits p q i j u a ∧
      ∃ᶠ B in 𝓝 (drop p (adjust q i j a) i),
        Chamber.AllGood (Height.parameters B.1 B.2) ∧
        (∀ k, signed p q (part p q (family p q i j a k)) =
          signed B.1 B.2 (part B.1 B.2 (family p q i j a k))) ∧
        (JointWeakDeleteIndex.all p q).card + 2 * cost B.1 B.2 (family p q i j a) ≤
          (JointWeakDeleteIndex.all B.1 B.2).card + 2 * cost p q (family p q i j a) + 1 := by
  filter_upwards [JointWeakDeleteLess.compatible p active mass dir.ne,
    eventually_fit hp active mass dir.ne big] with a near fit
  refine ⟨fit,((JointWeakDeleteBarrier.simultaneous hm (vanish q dir.ne a) r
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

theorem nearby (hm : 0 < m) (hp : Function.Injective p) (active : ∀ k, q k ≠ 0)
    (mass : (∑ k, q k) ≠ 0) (r : Regular p q) (dir : Directed q i j) (big : 0 < u) :
    ∃ᶠ B in 𝓝 (drop p (merge q i j) i), Chamber.AllGood (Height.parameters B.1 B.2) ∧
      ∃ a, Fits p q i j u a ∧
        (∀ k, signed p q (part p q (family p q i j a k)) =
          signed B.1 B.2 (part B.1 B.2 (family p q i j a k))) ∧
        (JointWeakDeleteIndex.all p q).card + 2 * cost B.1 B.2 (family p q i j a) ≤
          (JointWeakDeleteIndex.all B.1 B.2).card + 2 * cost p q (family p q i j a) + 1 := by
  have ct : Continuous (fun a => drop p (adjust q i j a) i) :=
    continuous_const.prodMk (continuous_pi fun k =>
      (continuous_apply (i.succAbove k)).comp (JointWeakDeleteAdjust.continuous q i j))
  have lim := (ct.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Set.Ioi 0))
  rw [at_zero] at lim
  intro absent
  obtain ⟨a,⟨fit,many⟩,avoid⟩ :=
    ((assigned hm hp active mass r dir big).and
      (lim.eventually absent.eventually_nhds)).exists
  obtain ⟨_,⟨ok,eq,paid⟩,bad⟩ := (many.and_eventually avoid).exists
  exact bad ⟨ok,a,fit,eq,paid⟩

end Shorten

end
end Max.Hypotheses.PolyMax.Scratch.Diagonal.JointWeakDeleteQuota

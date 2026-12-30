import Max.Hypotheses.PolyMax.Scratch.Diagonal.JointSliceSeparate
import Max.Hypotheses.PolyMax.Scratch.Diagonal.JointSlicePenalty

/-! # A component bound for closed polynomial inequalities

The compact enclosure costs no degree when the feasible points lie
in its interior. Thicken all inequalities by a single small constant.
On disjoint neighborhoods of any finite sample of distinct components,
the product of the thickened factors then gives separated peaks.
-/
namespace Max.Hypotheses.PolyMax.Scratch.Diagonal.JointSliceClosed

open Set Topology Filter MvPolynomial JointSlicePenalty JointSliceSeparate
open scoped Classical
set_option autoImplicit false
noncomputable section

variable {σ ι α : Type*} [Fintype σ] [Fintype ι] {K S : Set (σ → ℝ)}
  {D : ℕ} {p : ι → MvPolynomial σ ℝ}

def feasible (K : Set (σ → ℝ)) (p : ι → MvPolynomial σ ℝ) :=
  K ∩ {x | ∀ i, 0 ≤ eval x (p i)}

omit [Fintype σ] [Fintype ι] in
theorem compact (cp : IsCompact K) (p : ι → MvPolynomial σ ℝ) :
    IsCompact (feasible K p) := by
  apply cp.inter_right
  rw [setOf_forall]
  exact isClosed_iInter fun i => isClosed_le continuous_const (p i).continuous_eval

def shift (p : ι → MvPolynomial σ ℝ) (ε : ℝ) (j : ι) := p j + C ε

omit [Fintype σ] [Fintype ι] in
theorem limit (cp : IsCompact K) {U : Set (σ → ℝ)}
    (op : IsOpen U) (inU : feasible K p ⊆ U) :
    ∀ᶠ ε in 𝓝 (0:ℝ), feasible K (shift p ε) ⊆ U := by
  have safe : ∀ᶠ ε : ℝ in 𝓝 0, ∀ x ∈ K \ U, ∃ j, eval x (p j) + ε < 0 := by
    apply (cp.diff op).eventually_forall_of_forall_eventually
    intro x hx
    have miss : ¬ ∀ j, 0 ≤ eval x (p j) := fun h => hx.2 (inU ⟨hx.1,h⟩)
    push Not at miss
    obtain ⟨j,hj⟩ := miss
    have c : Continuous (fun z : ℝ × (σ → ℝ) => eval z.2 (p j) + z.1) :=
      ((p j).continuous_eval.comp continuous_snd).add continuous_fst
    filter_upwards [c.continuousAt (x := (0,x)) |>.eventually
      (gt_mem_nhds (show eval x (p j) + 0 < 0 by simpa))] with z hz
    exact ⟨j,hz⟩
  filter_upwards [safe] with ε h x hx
  by_contra bad
  obtain ⟨j,hj⟩ := h x ⟨hx.1,bad⟩
  exact hj.not_ge (by simpa only [shift,map_add,eval_C] using hx.2 j)

theorem separated [Fintype α] (cp : IsCompact K) (inside : feasible K p ⊆ interior K)
    (hd : 0 < D) (deg : ∑ i, (p i).totalDegree ≤ D) {x : α → σ → ℝ}
    (mem : ∀ j, x j ∈ feasible K p)
    (sep : Function.Injective (fun j => connectedComponentIn (feasible K p) (x j))) :
    Fintype.card α ≤ D ^ Fintype.card σ := by
  obtain ⟨V,cV,sub,hit,int,dis⟩ := cages cp (compact cp p) inside mem sep
  have all : ∀ᶠ ε : ℝ in 𝓝[>] 0, ∀ j, feasible (V j) (shift p ε) ⊆ interior (V j) := by
    refine (eventually_all.mpr fun j => limit (p := p) (cV j) isOpen_interior
      fun y hy => int j y hy.1 ⟨sub j hy.1,hy.2⟩).filter_mono nhdsWithin_le_nhds
  obtain ⟨ε,he,safe⟩ := (eventually_mem_nhdsWithin.and all).exists
  let q := shift p ε
  have pos (j i) : 0 < eval (x j) (q i) := by
    unfold q shift
    rw [map_add,eval_C]
    exact add_pos_of_nonneg_of_pos ((mem j).2 i) he
  refine peak_bound (K := fun j => feasible (V j) q) (p := ∏ i, q i) hd
    ((totalDegree_finsetProd ..).trans ((Finset.sum_le_sum ?_).trans deg))
    (fun j => compact (cV j) q) ?_ (fun j => ⟨x j,⟨hit j,fun i => (pos j i).le⟩,?_⟩)
    (fun j k y hy hz _ => dis j k y hy.1 hz.1)
  · intro i _
    exact (totalDegree_add ..).trans (by rw [totalDegree_C,max_eq_left (Nat.zero_le _)])
  · intro j y hy hp
    rw [map_prod] at hp
    have strict (i) : 0 < eval y (q i) :=
      lt_of_le_of_ne (hy.2 i) fun eq =>
        hp.ne' (Finset.prod_eq_zero (Finset.mem_univ i) eq.symm)
    apply inter_mem (mem_interior_iff_mem_nhds.mp (safe j hy))
    change ∀ᶠ z in 𝓝 y, ∀ i, 0 ≤ eval z (q i)
    exact eventually_all.mpr fun i => (q i).continuous_eval.continuousAt.eventually
      (le_mem_nhds (strict i))
  · rw [map_prod]
    exact Finset.prod_pos fun i _ => pos j i

def parts {X : Type*} [TopologicalSpace X] (S : Set X) := connectedComponentIn S '' S

theorem count (cp : IsCompact K) (eq : S = feasible K p) (inside : S ⊆ interior K)
    (hd : 0 < D) (deg : ∑ i, (p i).totalDegree ≤ D) :
    ∃ F : Finset (Set (σ → ℝ)), F.card ≤ D ^ Fintype.card σ ∧ (F : Set _) = parts S := by
  subst S
  apply enumerate
  intro F sub
  have one (A : F) : ∃ x ∈ feasible K p, connectedComponentIn (feasible K p) x = A.val :=
    sub A.property
  choose x mem same using one
  rw [← Fintype.card_coe]
  exact separated cp inside hd deg mem fun A B h =>
    Subtype.ext ((same A).symm.trans (h.trans (same B)))

end
end Max.Hypotheses.PolyMax.Scratch.Diagonal.JointSliceClosed

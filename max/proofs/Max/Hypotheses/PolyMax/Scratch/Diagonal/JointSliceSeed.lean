import Max.Hypotheses.PolyMax.Scratch.Diagonal.JointSliceRank

/-! # One small regularization covering all observations and all lifts

At each physical point one patch works on its whole inverse image.
Properness makes that condition persist uniformly over each compact
sample, even if no continuous inverse exists. The perturbed regions
stay within the strict positive tests on their enclosures.
-/
namespace Max.Hypotheses.PolyMax.Scratch.Diagonal.JointSliceSeed

open Set Filter Topology MvPolynomial JointSlicePenalty JointSliceFreeze JointSlicePanel
  JointSliceNetwork JointSliceRefuge
open scoped Classical
set_option autoImplicit false
noncomputable section

structure Seed (σ X : Type*) [TopologicalSpace X] (D : ℕ) where
  K : Set (Lift σ)
  cp : IsCompact K
  p : MvPolynomial (Option σ) ℝ
  deg : p.totalDegree ≤ D
  wall : ∀ z ∈ K, 0 < eval z p → z ∈ interior K
  f : Lift σ → X
  cont : Continuous f
  onto : Function.Surjective fun z => (z none,f z)
  proper : ∀ S : Region X, IsCompact S → IsCompact ((fun z => (z none,f z)) ⁻¹' S)

variable {X σ ι : Type*} [TopologicalSpace X] {D : ℕ} {S : Region X}

namespace Seed

variable (A : Seed σ X D)

def proj (z : Lift σ) := (z none,A.f z)
def accepts (w : ℝ × X) := ∀ z, A.proj z = w → z ∈ A.K ∧ 0 < eval z A.p

theorem cont_proj : Continuous A.proj := (continuous_apply none).prodMk A.cont

variable [Fintype σ]

def inner (ε : ℝ) := localSet A.K (cut A.p D ε)
def outer := A.proj '' (A.K ∩ {z | 0 < eval z A.p})

theorem panel {ε : ℝ} (he : 0 < ε) :
    ∃ P : Panel σ X (2*D+2), P.f = A.f ∧ P.image = A.proj '' A.inner ε ∧ P.image ⊆ A.outer := by
  let R := cut A.p D ε
  have ins : localSet A.K R ⊆ interior A.K :=
    fun z hz => A.wall _ hz.1 (inside he hz.2)
  obtain ⟨B,bd,reg⟩ := JointSlicePenalty.events A.deg he none
  rw [Fintype.card_option] at bd
  have rise (z) (hz : z ∈ localSet A.K R) (ok : z none ∉ B) : Rise none (localSet A.K R) z := by
    have eq : localSet A.K R = localSet (interior A.K) R :=
      Subset.antisymm (fun _ h => ⟨ins h,h.2⟩) (inter_subset_inter_left _ interior_subset)
    rw [eq] at hz ⊢
    exact enter isOpen_interior hz (reg z ok)
  exact ⟨⟨A.K,A.cp,R,degree A.deg ε,ins,A.f,A.cont,B,bd,rise⟩,rfl,rfl,
    image_mono (fun _ hz => ⟨hz.1,inside he hz.2⟩)⟩

theorem neighborhood [T2Space X] (cp : IsCompact S) {w : ℝ × X} (good : A.accepts w) :
    ∀ᶠ b in 𝓝 ((0:ℝ),w), b.2 ∈ S → b.2 ∈ A.proj '' A.inner b.1 := by
  have ct : Continuous (fun y : (ℝ × (ℝ × X)) × Lift σ =>
      eval y.2 (cut A.p D y.1.1)) := by
    simp only [cut,map_sub,map_mul,eval_C]
    exact (A.p.continuous_eval.comp continuous_snd).sub ((continuous_fst.comp continuous_fst).mul
      ((penalty (Option σ) D).continuous_eval.comp continuous_snd))
  have all : ∀ᶠ b in 𝓝 ((0:ℝ),w), ∀ z ∈ A.proj ⁻¹' S,
      A.proj z = b.2 → z ∈ A.inner b.1 := by
    apply (A.proper S cp).eventually_forall_of_forall_eventually
    intro z _
    by_cases eq : A.proj z = w
    · obtain ⟨hz,pos⟩ := good z eq
      have ph : 0 < eval z (cut A.p D 0) := by simpa [cut]
      have n : Prod.snd ⁻¹' A.K ∈ 𝓝 (((0:ℝ),w),z) :=
        continuous_snd.continuousAt.preimage_mem_nhds
          (mem_interior_iff_mem_nhds.mp (A.wall z hz pos))
      filter_upwards [ct.continuousAt (x := ((0,w),z)) |>.eventually
        (lt_mem_nhds ph),n] with y hy hn _
      exact ⟨hn,le_of_lt hy⟩
    have op : IsOpen {y : (ℝ × (ℝ × X)) × Lift σ | A.proj y.2 ≠ y.1.2} :=
      isOpen_ne_fun (A.cont_proj.comp continuous_snd) (continuous_snd.comp continuous_fst)
    filter_upwards [op.mem_nhds (show ((0,w),z) ∈ _ from eq)] with y hy h using (hy h).elim
  filter_upwards [all] with b h hb
  obtain ⟨z,eq⟩ := A.onto b.2
  exact ⟨z,h z (show A.proj z ∈ S by rw [show A.proj z = b.2 from eq]; exact hb) eq,eq⟩

end Seed

theorem uniform [Fintype σ] [T2Space X] (A : ι → Seed σ X D) (cp : IsCompact S)
    (cov : ∀ w ∈ S, ∃ i, (A i).accepts w) :
    ∃ P : ι → Panel σ X (2*D+2), (∀ i, (P i).f = (A i).f) ∧ S ⊆ area P ∧
      ∀ i, (P i).image ⊆ (A i).outer := by
  have all : ∀ᶠ ε in 𝓝 (0:ℝ), ∀ w ∈ S, ∃ i, w ∈ (A i).proj '' (A i).inner ε := by
    have aux : ∀ᶠ ε in 𝓝 (0:ℝ), ∀ w ∈ S, w ∈ S → ∃ i, w ∈ (A i).proj '' (A i).inner ε := by
      apply cp.eventually_forall_of_forall_eventually
      intro w hw
      obtain ⟨i,hi⟩ := cov w hw
      filter_upwards [(A i).neighborhood cp hi] with b h hs using ⟨i,h hs⟩
    exact aux.mono fun _ e w hw => e w hw hw
  obtain ⟨ε,he,h⟩ := ((eventually_mem_nhdsWithin (s := Ioi (0:ℝ)) (a := 0)).and
    (all.filter_mono nhdsWithin_le_nhds)).exists
  choose P f eq sub using fun i => (A i).panel he
  refine ⟨P,f,fun w hw => ?_,sub⟩
  obtain ⟨i,hi⟩ := h w hw
  exact mem_iUnion.mpr ⟨i,(eq i).symm ▸ hi⟩

end
end Max.Hypotheses.PolyMax.Scratch.Diagonal.JointSliceSeed

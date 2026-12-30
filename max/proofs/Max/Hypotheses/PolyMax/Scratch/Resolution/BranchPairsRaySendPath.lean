import Max.Hypotheses.PolyMax.Scratch.Resolution.BranchPairsRayFocusRefusal
import Max.Hypotheses.PolyMax.SignSpread.Interval
import Max.Hypotheses.PolyMax.SignSpread.Graph

/-! # One signed sender on an original regular branch

Send the whole strength of one site to another. The charge path,
solution space and first loss are definitionally the transfer used
by the deletion test. The extra bounds locate the loss strictly
before deletion and on a genuine off-site singular fiber.
-/

namespace Max.Hypotheses.PolyMax.Scratch.Resolution.BranchPairsRaySendPath

open Electrostatics BranchCircleInverse BranchPairsMoments BranchPairsData
open SignSpread SignSpread.Graph Diagonal Filter Topology Metric Set

set_option autoImplicit false
noncomputable section


variable {n : ℕ} {p : Fin n → Space} {q : Fin n → ℝ} {i j : Fin n} {x : Space}

def edge (q : Fin n → ℝ) (i j : Fin n) : RaySignedPlan.Plan n 1 :=
  ⟨fun _ => j,fun _ => i,fun _ => q i⟩

def merge (q : Fin n → ℝ) (i j : Fin n) := RaySignedPlan.add q (edge q i j)

def mix (q : Fin n → ℝ) (i j : Fin n) (s : ℝ) := q + s • (merge q i j - q)

def along (q : Fin n → ℝ) (i j : Fin n) (s : unitInterval) := mix q i j s

theorem continuous (q : Fin n → ℝ) (i j : Fin n) : Continuous (along q i j) := by
  unfold along mix
  fun_prop

def start (h : Nondegenerate p q x) (i j : Fin n) : solutions p (along q i j) :=
  ⟨(0,x),by change Nondegenerate p (mix q i j 0) x; simpa [mix]⟩

def arc (h : Nondegenerate p q x) (i j : Fin n) :=
  Subtype.val '' connectedComponent (start h i j)

def Loses (p : Fin n → Space) (q : Fin n → ℝ) (i j : Fin n) (x : Space) (ε : ℝ) :=
  ∃ (h : Nondegenerate p q x) (t : unitInterval) (y : Space),
    0 < (t:ℝ) ∧ (t:ℝ) < ε ∧ t < 1 ∧
    Equilibrium p (along q i j t) y ∧ ¬ Nondegenerate p (along q i j t) y ∧
    (t,y) ∈ closure (arc h i j) ∧ Prod.fst '' arc h i j = Iio t

theorem initial (h : Nondegenerate p q x) (i j : Fin n) : (0,x) ∈ arc h i j :=
  ⟨_,mem_connectedComponent,rfl⟩

theorem max_time {h : Nondegenerate p q x} {t : unitInterval} {y : Space}
    (hit : (t,y) ∈ closure (arc h i j)) (early : t < 1)
    (top : ∀ u ∈ closure (arc h i j), u.1 ≤ t) :
    0 < (t:ℝ) ∧ ¬ Nondegenerate p (along q i j t) y ∧
      Prod.fst '' arc h i j = Iio t := by
  have lt (u) (hu : u ∈ arc h i j) : u.1 < t := by
    obtain ⟨z,hz,rfl⟩ := hu
    let V := connectedComponent (start h i j)
    have lt : time z < 1 := (top _ (subset_closure ⟨z,hz,rfl⟩)).trans_lt early
    have op := open_time (continuous q i j) V (Interval.components
      (chart (continuous q i j)) (start h i j))
    have near := op.mem_nhds (show time z ∈ time '' V from ⟨z,hz,rfl⟩)
    haveI : (𝓝[>] time z).NeBot := nhdsGT_neBot_of_exists_gt ⟨1,lt⟩
    obtain ⟨_,⟨w,hw,rfl⟩,le⟩ :=
      (Filter.Eventually.and (mem_nhdsWithin_of_mem_nhds near) (Ioc_mem_nhdsGT lt)).exists
    exact (show time z < time w from le.1).trans_le (top w.val (subset_closure ⟨w,hw,rfl⟩))
  have base := initial h i j
  refine ⟨lt _ base,?_,Subset.antisymm (image_subset_iff.mpr fun _ h => lt _ h) ?_⟩
  · intro reg
    let z : solutions p (along q i j) := ⟨(t,y),reg⟩
    have hz := (IsInducing.subtypeVal.isClosed_iff'.mp isClosed_connectedComponent) z hit
    exact lt_irrefl t (lt (t,y) ⟨z,hz,rfl⟩)
  intro v hv
  have higher : ∀ᶠ u : unitInterval × Space in 𝓝 (t,y), v < u.1 :=
    continuousAt_fst.eventually (lt_mem_nhds (show v < t from hv))
  obtain ⟨z,hz,gt⟩ := ((mem_closure_iff_frequently.mp hit).and_eventually higher).exists
  have conn : IsPreconnected (arc h i j) :=
    isPreconnected_connectedComponent.image _ continuous_subtype_val.continuousOn
  exact conn.intermediate_value base hz continuous_fst.continuousOn
    (show v ∈ Icc (0:unitInterval) z.1 from ⟨unitInterval.nonneg v,gt.le⟩)

end
end Max.Hypotheses.PolyMax.Scratch.Resolution.BranchPairsRaySendPath

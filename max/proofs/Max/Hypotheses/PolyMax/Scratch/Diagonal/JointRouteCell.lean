import Max.Hypotheses.PolyMax.Scratch.Diagonal.JointRouteNorm
import Max.Hypotheses.PolyMax.SignSpread.TubeRows

/-! # One physical component for every retained route

Keep the original connected component of the small-field region,
enlarged only by choosing a shallower depth. All regular positions and
every off-site limit stay in that component. No bound on its diameter
or on the number of singularities inside it is assumed.
-/
namespace Max.Hypotheses.PolyMax.Scratch.Diagonal.JointRouteCell

open Electrostatics RayTrace RayAngle RaySurface RayTube RayIntegral FlowMark
open JointThresholdDomain Resolution.SplitScale Set MeasureTheory
open scoped ENNReal Classical
open SignSpread Resolution.Component Conditioned JointRoute JointRouteNorm

set_option autoImplicit false
noncomputable section

variable {n d j k : ℕ} [NeZero n] {p : Fin n → Space} {q : Fin n → ℝ} {a : Plane}
  {x y c z : Space} {u : unitInterval} {T : Finset Space}

theorem low (active : ∃ i, q i ≠ 0) (off : ∀ i, y ≠ p i) (fine : 2^j < d)
    (quiet : 2^d * ‖field p q y‖ ≤ gap p y * slope p q y) :
    y ∈ smallField p q (tau j) := by
  have upper : ‖field p q y‖ ≤ ((2:ℝ)^d)⁻¹ * scale p q y := by
    rw [le_inv_mul_iff₀ (by positivity),scale_eq]
    exact quiet
  have lt : ((2:ℝ)^d)⁻¹ < tau j :=
    inv_strictAnti₀ (by positivity) (pow_lt_pow_right₀ (by norm_num) fine)
  exact ⟨off,upper.trans_lt (mul_lt_mul_of_pos_right lt (scale_positive active off))⟩

theorem path (active : ∃ i, q i ≠ 0) (fine : 2^j < d)
    (inside : a ∈ RayBudget.square) (s : stays p q d a x)
    (cp : 0 < c 0) (ea : angle c = a) (h : (u,y) ∈ closure (route p q x c))
    (off : ∀ i, y ≠ p i) :
    y ∈ connectedComponentIn (smallField p q (tau j)) x := by
  let R := route p q x c
  let W := insert (u,y) R
  have ne : R.Nonempty := Set.Nonempty.of_closure ⟨_,h⟩
  have start : ((0:unitInterval),x) ∈ R :=
    mem_connectedComponentIn (connectedComponentIn_nonempty_iff.mp ne)
  have cr : IsPreconnected R := isPreconnected_connectedComponentIn
  have conn : IsPreconnected W :=
    cr.subset_closure (subset_insert ..) (insert_subset h subset_closure)
  have ct : IsPreconnected (Prod.snd '' W) := conn.image _ continuous_snd.continuousOn
  have sub : Prod.snd '' W ⊆ smallField p q (tau j) := by
    rintro _ ⟨⟨v,w⟩,hw,rfl⟩
    rcases mem_insert_iff.mp hw with eq|hr
    · rw [eq]
      exact low active off fine (limit inside s cp ea h off)
    · exact low active (FlowCrossing.regular hr).off fine (strict inside s cp ea hr).le
  exact ct.subset_connectedComponentIn ⟨_,mem_insert_of_mem _ start,rfl⟩ sub
    ⟨_,mem_insert _ _,rfl⟩

theorem same (active : ∃ i, q i ≠ 0) (fine : 2^j < d) (lo : j ≤ k)
    (shared : Local.Together p q T k) (hz : z ∈ T) (hx : x ∈ T)
    (inside : a ∈ RayBudget.square) (s : stays p q d a x)
    (cp : 0 < c 0) (ea : angle c = a) (h : (u,y) ∈ closure (route p q x c))
    (off : ∀ i, y ≠ p i) :
    y ∈ connectedComponentIn (smallField p q (tau j)) z := by
  have linked := connectedComponentIn_mono _ (small_anti active lo) (shared z hz x hx)
  rw [connectedComponentIn_eq linked]
  exact path active fine inside s cp ea h off

end
end Max.Hypotheses.PolyMax.Scratch.Diagonal.JointRouteCell

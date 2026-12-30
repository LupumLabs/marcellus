import Max.Hypotheses.PolyMax.Scratch.Diagonal.RaySeries

/-! # Silent signed charts are locally algebraic at regular starts

When every signed moment vanishes, the positive expansion forces
the physical field to vanish as well. The implication persists
locally without requiring the same nearest-site or coordinate choice.
One polynomial of degree at most 2n(4+8n) detects simultaneous
vanishing throughout the positive half-space.
-/
namespace Max.Hypotheses.PolyMax.Scratch.Diagonal.JointSilent

open Electrostatics RaySeriesFrame RayRationalFrame RaySeriesModel JointPolynomial JointProbe
open Resolution.HeightApolloniusJet Resolution.HeightApolloniusZeros
open MvPolynomial Set Filter Topology

set_option autoImplicit false
noncomputable section

variable {n : ℕ} {p : Fin n → Space} {q : Fin n → ℝ} {x : Space} {f : Chart n}

def Silent (p : Fin n → Space) (q : Fin n → ℝ) (f : Chart n) (x : Space) :=
  ∀ r, moment p q f r x = 0

theorem nearby (cone : Fits p f x) (q : Fin n → ℝ) :
    ∀ᶠ y in 𝓝 x, Silent p q f y → field p q y = 0 := by
  have ct : Continuous (height p f) := by unfold height; fun_prop
  have good (i : Fin n) : ∀ᶠ y in 𝓝 x, 0 < dist y (p i) ∧ dist y (p i) < lengthAt p f i y :=
    ((continuous_id.dist continuous_const).continuousAt.eventually
      (lt_mem_nhds (cone.pos.trans_le (cone.lower.trans (cone.near i))))).and
    ((isOpen_lt (continuous_id.dist (continuous_const (y := p i)))
      (show Continuous (lengthAt p f i) by unfold lengthAt; fun_prop)).eventually_mem
      (bound cone i).1)
  filter_upwards [ct.continuousAt.eventually (lt_mem_nhds cone.pos),eventually_all.mpr good]
    with y pos ok flat
  have valid (i : Fin n) : 0 < defect p f i y ∧ defect p f i y < 1 := by
    have dp := (ok i).1
    have hp := length_pos pos i
    rw [defect]
    constructor
    · rw [sub_pos,div_lt_one (by positivity)]
      exact pow_lt_pow_left₀ (ok i).2 dp.le (by decide)
    · exact sub_lt_self _ (by positivity)
  ext k
  rw [expand q pos (fun i => dist_pos.mp (ok i).1)]
  refine RaySeriesEstimate.zero (fun i _ => valid i) ?_
  intro j hj
  rw [Finset.card_univ,Fintype.card_fin] at hj
  exact flat (k,⟨j,hj⟩)

def boundDegree (n : ℕ) := n*(4+8*n)*2

theorem detect (p : Fin n → Space) (q : Fin n → ℝ) (f : Chart n) :
    ∃ P : Poly, P.totalDegree ≤ boundDegree n ∧
      ∀ y, 0 < height p f y → (read P y = 0 ↔ Silent p q f y) := by
  choose Q low eq using fun r => moment_cost (p := p) (q := q) (f := f) r
  refine ⟨∑ r, (Q r).num^2,totalDegree_finsetSum_le fun r _ =>
    (totalDegree_pow ..).trans ?_,?_⟩
  · have h := (low r).1
    unfold boundDegree
    nlinarith
  intro y pos
  have z (r) : read (Q r).num y = 0 ↔ moment p q f r y = 0 := by
    rw [← (eq r y pos).2,ratio,div_eq_zero_iff,or_iff_left (eq r y pos).1]
  rw [JointProbe.read,map_sum]
  simp only [map_pow,Finset.sum_eq_zero_iff_of_nonneg (fun _ _ => sq_nonneg _),
    sq_eq_zero_iff,Finset.mem_univ,forall_const]
  exact forall_congr' z

end
end Max.Hypotheses.PolyMax.Scratch.Diagonal.JointSilent

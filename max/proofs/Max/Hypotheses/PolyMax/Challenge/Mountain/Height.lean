import Max.Hypotheses.PolyMax.Challenge.Mountain.Puncture
import Max.Hypotheses.PolyMax.Challenge.Statement
import Max.Hypotheses.PolyMax.Energy.Flux.Limits
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan

/-! # The bounded potential on the one-point compactification

A positive pole is a strict maximum and a negative pole is a strict
minimum. Infinity behaves like a pole of charge equal to minus the
total charge for this local classification.
-/

namespace Max.Hypotheses.PolyMax.Challenge.Mountain

open Set Filter Topology Real Energy.Flux

set_option autoImplicit false
noncomputable section

variable {n : ℕ} {p : Fin n → Space} {q : Fin n → ℝ} {x : Space}

def height (p : Fin n → Space) (q : Fin n → ℝ) (y : Sphere) : ℝ := by
  classical
  exact y.elim 0 fun z => if h : z ∈ range p then
    if 0 < q h.choose then π/2 else -(π/2)
  else arctan (potential q p z)

theorem ordinary (hx : x ∉ range p) : height p q x = arctan (potential q p x) := by
  rw [height,OnePoint.elim_some,dif_neg hx]

theorem pole (hp : Function.Injective p) (q : Fin n → ℝ) (i : Fin n) :
    height p q (p i) = if 0 < q i then π/2 else -(π/2) := by
  have h : p i ∈ range p := mem_range_self i
  rw [height,OnePoint.elim_some,dif_pos h,hp h.choose_spec]

private theorem finite_near (p : Fin n → Space) (x : Space) :
    ∀ᶠ y in 𝓝[≠] x, y ∉ range p := by
  have each : ∀ᶠ y in 𝓝[≠] x, ∀ i, y ≠ p i := by
    refine eventually_all.mpr fun i => ?_
    by_cases e : x = p i
    · rw [← e]
      exact self_mem_nhdsWithin
    exact mem_nhdsWithin_of_mem_nhds (isOpen_ne.mem_nhds e)
  exact each.mono fun _ h ⟨i,eq⟩ => h i eq.symm

private theorem infinite_near (p : Fin n → Space) :
    ∀ᶠ y in cocompact Space, y ∉ range p := (finite_range p).isCompact.compl_mem_cocompact

private theorem continuous_pole (hp : Function.Injective p) (hq : ∀ i, q i ≠ 0) (i : Fin n) :
    ContinuousAt (height p q) (p i : Sphere) := by
  have van : Tendsto (fun z => dist z (p i)) (𝓝[≠] (p i)) (𝓝[>] 0) := by
    apply tendsto_nhdsWithin_iff.mpr
    refine ⟨?_,?_⟩
    · simpa using (continuous_id.dist (continuous_const (y := p i))).continuousWithinAt
        (x := p i) (s := {p i}ᶜ) |>.tendsto
    exact (eventually_mem_nhdsWithin.mono fun _ ne => dist_pos.mpr ne)
  have exactPole := pole_potential hp q i
  have same : (fun y => arctan (dist y (p i) * potential q p y * (dist y (p i))⁻¹))
      =ᶠ[𝓝[≠] (p i)] fun y => height p q y := by
    filter_upwards [finite_near p (p i),self_mem_nhdsWithin] with y off ne
    rw [ordinary off]
    have nz := dist_ne_zero.mpr (show y ≠ p i from ne)
    field_simp
  rw [← continuousWithinAt_compl_self,ContinuousWithinAt,punctured_finite,tendsto_map'_iff,
    pole hp]
  split_ifs with pos
  · exact ((tendsto_arctan_atTop.mono_right nhdsWithin_le_nhds).comp
      (exactPole.pos_mul_atTop pos (tendsto_inv_nhdsGT_zero.comp van))).congr' same
  exact ((tendsto_arctan_atBot.mono_right nhdsWithin_le_nhds).comp
    (exactPole.neg_mul_atTop (lt_of_le_of_ne (not_lt.mp pos) (hq i))
      (tendsto_inv_nhdsGT_zero.comp van))).congr' same

theorem continuous_height (hp : Function.Injective p) (hq : ∀ i, q i ≠ 0) :
    Continuous (height p q) := by
  rw [continuous_iff_continuousAt]
  intro y
  induction y using OnePoint.rec with
  | infty =>
    have t : Tendsto (potential q p) (cocompact Space) (𝓝 0) := by
      apply ((far_potential p q).div_atTop (tendsto_dist_right_cocompact_atTop 0)).congr'
      filter_upwards [(tendsto_dist_right_cocompact_atTop (0:Space)).eventually
        (eventually_gt_atTop 0)] with z hz
      exact mul_div_cancel_left₀ _ hz.ne'
    rw [OnePoint.continuousAt_infty',coclosedCompact_eq_cocompact]
    have lim : Tendsto (fun z => arctan (potential q p z)) (cocompact Space) (𝓝 0) := by
      simpa [Function.comp_def] using (continuous_arctan.tendsto _).comp t
    exact lim.congr' ((infinite_near p).mono fun _ off => (ordinary off).symm)
  | coe y =>
    by_cases off : y ∈ range p
    · obtain ⟨i,rfl⟩ := off
      exact continuous_pole hp hq i
    have ct : ContinuousAt (potential q p) y := by
      unfold ContinuousAt potential Electrostatics.Kelvin.potential
      apply tendsto_finsetSum
      intro i _
      exact continuousAt_const.div (continuousAt_id.dist continuousAt_const)
        (dist_ne_zero.mpr fun e => off ⟨i,e.symm⟩)
    rw [OnePoint.continuousAt_coe,ContinuousAt,Function.comp_apply,ordinary off]
    exact ((continuous_arctan.tendsto _).comp ct).congr'
      (((finite_range p).isClosed.isOpen_compl.eventually_mem off).mono
        fun _ hz => (ordinary hz).symm)

def location (p : Fin n → Space) : Option (Fin n) → Sphere
  | none => OnePoint.infty
  | some i => p i

def charge (q : Fin n → ℝ) : Option (Fin n) → ℝ
  | none => -(∑ i, q i)
  | some i => q i

theorem location_injective (hp : Function.Injective p) : Function.Injective (location p) := by
  rintro (_|i) (_|j) h <;> simp [location,hp.eq_iff] at h ⊢
  exact h

theorem charge_ne (hq : ∀ i, q i ≠ 0) (net : ∑ i, q i ≠ 0) (i : Option (Fin n)) :
    charge q i ≠ 0 := by cases i <;> simp [charge,net,hq]

theorem maximum_end (hp : Function.Injective p) (i : Option (Fin n)) (pos : 0 < charge q i) :
    ∀ᶠ y in 𝓝[≠] (location p i), height p q y < height p q (location p i) := by
  cases i with
  | none =>
    have neg : (∑ i, q i) < 0 := neg_pos.mp pos
    rw [location,punctured_infty,eventually_map]
    filter_upwards [(far_potential p q).eventually (gt_mem_nhds neg),infinite_near p]
      with y h off
    rw [ordinary off]
    exact arctan_lt_zero.mpr (neg_of_mul_neg_right h dist_nonneg)
  | some i =>
    rw [location,punctured_finite,eventually_map]
    filter_upwards [finite_near p (p i)] with y off
    rw [ordinary off,pole hp,if_pos (show 0 < q i from pos)]
    exact arctan_lt_pi_div_two _

theorem minimum_end (hp : Function.Injective p) (i : Option (Fin n)) (neg : charge q i < 0) :
    ∀ᶠ y in 𝓝[≠] (location p i), height p q (location p i) < height p q y := by
  cases i with
  | none =>
    have pos : 0 < ∑ i, q i := neg_neg_iff_pos.mp neg
    rw [location,punctured_infty,eventually_map]
    filter_upwards [(far_potential p q).eventually (lt_mem_nhds pos),infinite_near p]
      with y h off
    rw [ordinary off]
    exact arctan_pos.mpr (pos_of_mul_pos_right h dist_nonneg)
  | some i =>
    rw [location,punctured_finite,eventually_map]
    filter_upwards [finite_near p (p i)] with y off
    rw [ordinary off,pole hp,if_neg (show q i < 0 from neg).not_gt]
    exact neg_pi_div_two_lt_arctan _

end
end Max.Hypotheses.PolyMax.Challenge.Mountain

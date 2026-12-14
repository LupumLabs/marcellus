import Max.Fracture.FrozenPatchReachableSummary

/-! # The complete positive fiber of a four-face parallel patch

An exact capture leaves a one-dimensional interval of material states. The whole
next-step heat interval and its missing endpoints can be computed in the original
positive domain. All four signed drives lie in `(0,1]`, so every finite trajectory
has strictly positive conductances. -/

namespace Max.FrozenPatchReachableSummary.FourFace

open scoped BigOperators
set_option autoImplicit false

attribute [local simp] Matrix.cons_val_two Matrix.cons_val_three

def drives : Fin 4 → ℚ := ![1/4, 1/2, 3/4, 1]

def weights (t : ℚ) : Fin 4 → ℚ := ![2-t, 1+3*t, 4-3*t, 1+t]

/-- The common capture is `(8,5,29/8)`, with shared oriented drives and named faces. -/
def Fits (g : Fin 4 → ℚ) : Prop :=
  (∀ i, 0 < g i) ∧ (∀ v, read drives g v = read drives (weights 0) v)

theorem capture_moments :
    moment drives (weights 0) 0 = 8 ∧ moment drives (weights 0) 1 = 5 ∧
      moment drives (weights 0) 2 = 29/8 := by decide +kernel

theorem safe_drives (i : Fin 4) : 0 < drives i ∧ drives i ≤ 1 ∧ drives i ^ 2 < 2 := by
  fin_cases i <;> decide +kernel

theorem frozen_fiber (g : Fin 4 → ℚ) :
    (∀ v, read drives g v = read drives (weights 0) v) ↔ ∃ t : ℚ, g = weights t := by
  constructor
  · intro same
    have hs := (frozen_iff ..).mp same
    have h0 := hs 0 (by decide)
    have h1 := hs 1 (by decide)
    have h2 := hs 2 (by decide)
    norm_num [moment, drives, weights, Fin.sum_univ_four] at h0 h1 h2
    refine ⟨2-g 0,?_⟩
    funext i
    fin_cases i <;> simp [weights] <;> linarith
  · rintro ⟨t,rfl⟩
    apply (frozen_iff ..).mpr
    intro j hj
    interval_cases j <;> norm_num [moment, drives, weights, Fin.sum_univ_four] <;> ring

theorem positive_iff (t : ℚ) : (∀ i, 0 < weights t i) ↔ -1/3 < t ∧ t < 4/3 := by
  constructor
  · intro positive
    have hi := positive 1
    have hj := positive 2
    norm_num [weights] at hi hj
    constructor <;> linarith
  · rintro ⟨lo,hi⟩ i
    fin_cases i <;> simp [weights] <;> linarith

theorem fits_iff (g : Fin 4 → ℚ) :
    Fits g ↔ ∃ t : ℚ, -1/3 < t ∧ t < 4/3 ∧ g = weights t := by
  constructor
  · rintro ⟨hg,cap⟩
    obtain ⟨t,rfl⟩ := (frozen_fiber _).mp cap
    exact ⟨t, ((positive_iff t).mp hg).1, ((positive_iff t).mp hg).2, rfl⟩
  · rintro ⟨t,lo,hi,rfl⟩
    exact ⟨(positive_iff t).mpr ⟨lo,hi⟩,(frozen_fiber _).mpr ⟨t,rfl⟩⟩

def nextHeat (g : Fin 4 → ℚ) (v : ℚ) : ℚ := (read drives (evolve drives g 1) v).heat

theorem next_heat_formula (t v : ℚ) :
    nextHeat (weights t) v = 99/16*v^2 + 2*(229/64-3*t/64)*v + (629/256-15*t/128) := by
  norm_num [nextHeat, read, moment, evolve, step, drives, weights, Fin.sum_univ_four]
  ring

/-- A single successor heat sensor at this voltage reads the same value on the full fiber. -/
theorem blind_voltage (g : Fin 4 → ℚ) (fit : Fits g) : nextHeat g (-5/4) = 407/128 := by
  obtain ⟨t,_,_,rfl⟩ := (fits_iff _).mp fit
  rw [next_heat_formula]
  ring

/-- Exact feasible image, including both strict endpoint tags. -/
theorem next_heat_range (y : ℚ) :
    (∃ g : Fin 4 → ℚ, Fits g ∧ nextHeat g 0 = y) ↔ 589/256 < y ∧ y < 639/256 := by
  constructor
  · rintro ⟨g,fit,h⟩
    obtain ⟨t,lo,hi,rfl⟩ := (fits_iff _).mp fit
    rw [next_heat_formula] at h
    constructor <;> linarith
  · rintro ⟨lo,hi⟩
    let t := (629-256*y)/30
    refine ⟨weights t,(fits_iff _).mpr ⟨t,?_,?_,rfl⟩,?_⟩
    · dsimp [t]
      linarith
    · dsimp [t]
      linarith
    · rw [next_heat_formula]
      dsimp [t]
      ring

/-- The closed query `L ≤ H` is feasible precisely below the supremum. -/
theorem threshold (L : ℚ) :
    (∃ g : Fin 4 → ℚ, Fits g ∧ L ≤ nextHeat g 0) ↔ L < 639/256 := by
  constructor
  · rintro ⟨g,hg,hle⟩
    exact hle.trans_lt ((next_heat_range _).mp ⟨g,hg,rfl⟩).2
  · intro cap
    let b : ℚ := max L (589/256)
    have bcap : b < 639/256 := max_lt cap (by norm_num)
    have bL : L ≤ b := le_max_left _ _
    have blo : 589/256 ≤ b := le_max_right _ _
    obtain ⟨g,hg,hy⟩ := (next_heat_range ((b+639/256)/2)).mpr ⟨by linarith,by linarith⟩
    exact ⟨g,hg,by rw [hy]; linarith⟩

/-- Closing the material domain creates genuine equality witnesses for each endpoint. -/
theorem relaxed_endpoints :
    (∀ i, 0 ≤ weights (-1/3) i ∧ 0 ≤ weights (4/3) i) ∧
    (∀ v, read drives (weights (-1/3)) v = read drives (weights (4/3)) v) ∧
    nextHeat (weights (-1/3)) 0 = 639/256 ∧ nextHeat (weights (4/3)) 0 = 589/256 := by
  refine ⟨fun i => ?_,fun v => ?_,by decide +kernel,by decide +kernel⟩
  · fin_cases i <;> decide +kernel
  · exact ((frozen_fiber _).mpr ⟨_,rfl⟩ v).trans (((frozen_fiber _).mpr ⟨_,rfl⟩ v).symm)

/-- This allowed route has a constant returned value on its domain. Its closed gate
still depends on hidden conductances, including the exact equality branch. -/
def gated (g : Fin 4 → ℚ) : Option ℚ :=
  if nextHeat g 0 ≤ 599/256 then some (nextHeat g (-5/4)) else none

theorem no_guard_decoder :
    ¬ ∃ decode : (ℚ → Reading) → Option ℚ,
        ∀ g, Fits g → decode (read drives g) = gated g := by
  rintro ⟨decode, correct⟩
  have fit (t : ℚ) (lo : -1/3 < t) (hi : t < 4/3) : Fits (weights t) :=
    (fits_iff _).mpr ⟨t,lo,hi,rfl⟩
  have one := correct (weights 1) (fit _ (by norm_num) (by norm_num))
  have zero := correct (weights 0) (fit _ (by norm_num) (by norm_num))
  have same : read drives (weights 1) = read drives (weights 0) :=
    funext ((frozen_fiber _).mpr ⟨_,rfl⟩)
  rw [same,zero] at one
  exact (by decide +kernel : gated (weights 0) ≠ gated (weights 1)) one

section RealFiber

/-- The same measured signed drives are embedded in the reals. Hidden conductances
and the terminal probe are arbitrary reals, including irrational values. -/
noncomputable def realHeat (g : Fin 4 → ℝ) (v : ℝ) : ℝ :=
  ∑ i, g i*(v+(drives i : ℝ))^2

noncomputable def realNext (g : Fin 4 → ℝ) : ℝ :=
  ∑ i, g i*(1-(drives i : ℝ)^2/2)*(drives i : ℝ)^2

private noncomputable def realWeights (t : ℝ) : Fin 4 → ℝ := ![2-t,1+3*t,4-3*t,1+t]

private theorem real_capture (g : Fin 4 → ℝ) :
    (∀ v, realHeat g v = 8*v^2+10*v+29/8) ↔ ∃ t : ℝ, g=realWeights t := by
  constructor
  · intro eq
    have hm := eq (-1)
    have hz := eq 0
    have hp := eq 1
    norm_num [realHeat,drives,Fin.sum_univ_four] at hm hz hp
    refine ⟨2-g 0,?_⟩
    funext i
    fin_cases i <;> simp [realWeights] <;> linarith
  · rintro ⟨t,rfl⟩ v
    norm_num [realHeat,realWeights,drives,Fin.sum_univ_four]
    ring

private theorem real_next (t : ℝ) : realNext (realWeights t) = 629/256-15*t/128 := by
  norm_num [realNext,realWeights,drives,Fin.sum_univ_four]
  ring

/-- An equality-complete real fiber, replayed directly from the original face
heat polynomials. Strict material guards determine both endpoint tags. -/
theorem real_next_heat_range (y : ℝ) :
    (∃ g : Fin 4 → ℝ, (∀ i, 0 < g i) ∧
      (∀ v : ℝ, realHeat g v = 8*v^2+10*v+29/8) ∧ realNext g = y) ↔
      589/256 < y ∧ y < 639/256 := by
  constructor
  · rintro ⟨g,pos,cap,hy⟩
    obtain ⟨t,rfl⟩ := (real_capture g).mp cap
    have lo := pos 1
    have hi := pos 2
    norm_num [realWeights] at lo hi
    rw [real_next] at hy
    constructor <;> linarith
  · rintro ⟨lo,hi⟩
    let t := (629-256*y)/30
    refine ⟨realWeights t,?_,(real_capture _).mpr ⟨t,rfl⟩,?_⟩
    · intro i
      fin_cases i <;> simp [realWeights, t] <;> linarith
    · rw [real_next]
      dsimp [t]
      ring

end RealFiber

end Max.FrozenPatchReachableSummary.FourFace

namespace Max.FrozenPatchReachableSummary.UnboundSupport

set_option autoImplicit false

/-- Two positive two-face patches have interlaced signed supports. Their shared
catalog has four values and their initial probes agree. -/
theorem two_unknown_supports :
    let a : Fin 2 → ℚ := ![1/4,3/4]
    let b : Fin 2 → ℚ := ![1/2,1]
    let g : Fin 2 → ℚ := ![1,3]
    let u : Fin 2 → ℚ := ![3,1]
    (∀ i, 0 < g i ∧ 0 < u i ∧ 0 < a i ∧ a i ≤ 1 ∧ 0 < b i ∧ b i ≤ 1) ∧
      Through a g b u 0 ∧
      (read a (evolve a g 1) 0).heat - (read b (evolve b u 1) 0).heat = 15/128 := by
  dsimp only
  refine ⟨fun i => ?_,(through_iff_moments ..).mpr ?_,by decide +kernel⟩
  · fin_cases i <;> decide +kernel
  · intro j hj
    interval_cases j <;> decide +kernel

end Max.FrozenPatchReachableSummary.UnboundSupport

namespace Max.FrozenPatchReachableSummary.GuardedPath

open RecurrentStepCertificate (Path)

private def move (_ _ : Unit) (flip : Bool) : ℝ →ₗ[ℝ] ℝ :=
  if flip then -LinearMap.id else LinearMap.id

private def guard (_ _ : Unit) (flip : Bool) : Set ℝ :=
  if flip then Set.univ else Set.Ici 0

private def route : Path (fun _ _ : Unit => Bool) () () :=
  Path.snoc (u := ()) (.snoc .nil true) false

/-- Negating the incoming state changes which inputs satisfy the final guard. -/
theorem last_guard_uses_arrival :
    (-1 : ℝ) ∈ permits move guard route ∧ (1 : ℝ) ∉ permits move guard route := by
  norm_num [route, permits, RemeshingPhaseCertificate.propagate, move, guard]

end Max.FrozenPatchReachableSummary.GuardedPath

import Max.Remeshing.RemeshingClosedInstrument

/-! # Running intersections with Friedrichs sines

`RunningGaps W w sines X` follows the exact running intersection of the
chronological word `w`, starting from `W`. A visit whose space contains the
current intersection keeps it. A visit that moves some field of the current
intersection strictly shrinks it, and supplies the new exact intersection and
a squared Friedrichs sine: on the visited space, after removing the new
intersection, the distance to the preceding intersection controls the norm.
The squared sines are listed in chronological order, one for each strict
decrease, and the last intersection is `X`. In finite dimension the number of
listed sines is at most the drop in dimension from the first fixed space to
the last.

The squared distance constant starts at `0` and becomes `(1 + b) / s` at each
listed squared sine `s`. Its closed form is the running-intersection bound
`B² = ∑ₗ ∏_{k ≥ l} s_k⁻¹`, and the closed read constant is `√(1 + B²) + B`.
With one decrease of squared sine `1/α` this is `√(1 + α) + √α`, weaker than
the first-departure constant `√α + √(α - 1)` of `RemeshingProjectionRestriction`.
-/

namespace Max.RemeshingRunningIntersection

open RemeshingProjectionCycle
open scoped InnerProductSpace

set_option autoImplicit false

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- `RunningGaps W w sines X`: from the intersection `W`, the word `w` ends at
the intersection `X`. In `keep`, the visited space contains `W`. In `shrink`,
`W'` is the exact intersection of `W` with the visited space, the visited
projector moves some field fixed by `W`, so the intersection strictly shrinks,
and `s` is a squared Friedrichs sine on the visited fields orthogonal to `W'`. -/
inductive RunningGaps : Projection H → List (Projection H) → List ℝ → Projection H → Prop
  | nil (W : Projection H) : RunningGaps W [] [] W
  | keep {W p X : Projection H} {w : List (Projection H)} {sines : List ℝ}
      (contained : ∀ z, W z = z → p z = z) (rest : RunningGaps W w sines X) :
      RunningGaps W (p :: w) sines X
  | shrink {W W' p X : Projection H} {w : List (Projection H)} {sines : List ℝ} {s : ℝ}
      (sine_pos : 0 < s) (exact : ∀ z, W' z = z ↔ W z = z ∧ p z = z)
      (moved : ∃ z, W z = z ∧ p z ≠ z)
      (gap : ∀ y, p y = y → W' y = 0 → s * ‖y‖ ^ 2 ≤ ‖y - W y‖ ^ 2)
      (rest : RunningGaps W' w sines X) :
      RunningGaps W (p :: w) (s :: sines) X

/-- The squared distance constant after the listed squared sines, from `b`. -/
noncomputable def runningSq : List ℝ → ℝ → ℝ
  | [], b => b
  | s :: sines, b => runningSq sines ((1 + b) / s)

/-- Closed form of the recurrence from any initial value `b`. -/
theorem runningSq_eq (sines : List ℝ) (b : ℝ) :
    runningSq sines b = b * (sines.map (·⁻¹)).prod +
      ∑ l ∈ Finset.range sines.length, ((sines.drop l).map (·⁻¹)).prod := by
  induction sines generalizing b with
  | nil => simp [runningSq]
  | cons s sines ih =>
    rw [runningSq, ih, List.length_cons, Finset.sum_range_succ']
    simp only [List.drop_succ_cons, List.drop_zero, List.map_cons, List.prod_cons]
    rw [div_eq_mul_inv]
    ring

/-- The bound `B_q² = ∑_{l=1}^q ∏_{k=l}^q s_k⁻²`, indexed from zero, with `s_k⁻²`
the inverse listed squared sine. -/
theorem runningSq_zero (sines : List ℝ) :
    runningSq sines 0 = ∑ l ∈ Finset.range sines.length, ((sines.drop l).map (·⁻¹)).prod := by
  rw [runningSq_eq, zero_mul, zero_add]

/-- With every listed squared sine at least `floor`, `B² ≤ ∑_{r=1}^q floor⁻ʳ`
for `q` listed sines. The Whitney comparison uses the transferred floor
`s₀² / C_E²` and at most `N` decreases. -/
theorem runningSq_le_of_floor (sines : List ℝ) (floor : ℝ) (floor_pos : 0 < floor)
    (above : ∀ s ∈ sines, floor ≤ s) :
    runningSq sines 0 ≤ ∑ r ∈ Finset.range sines.length, floor⁻¹ ^ (r + 1) := by
  suffices general : ∀ b, 0 ≤ b → runningSq sines b ≤
      b * floor⁻¹ ^ sines.length + ∑ r ∈ Finset.range sines.length, floor⁻¹ ^ (r + 1) by
    simpa using general 0 le_rfl
  induction sines with
  | nil => simp [runningSq]
  | cons s sines ih =>
    intro b b_nonneg
    obtain ⟨s_floor, rest⟩ := List.forall_mem_cons.mp above
    have s_pos := floor_pos.trans_le s_floor
    have smaller : (1 + b) / s ≤ (1 + b) * floor⁻¹ := by
      rw [div_eq_mul_inv]
      exact mul_le_mul_of_nonneg_left ((inv_le_inv₀ s_pos floor_pos).mpr s_floor) (by linarith)
    have next := ih rest ((1 + b) / s) (div_nonneg (by linarith) s_pos.le)
    rw [runningSq, List.length_cons, Finset.sum_range_succ, pow_succ]
    have power_nonneg : 0 ≤ floor⁻¹ ^ sines.length := by positivity
    nlinarith only [next, smaller, power_nonneg]

theorem RunningGaps.runningSq_nonneg {W X : Projection H} {w : List (Projection H)}
    {sines : List ℝ} (running : RunningGaps W w sines X) {b : ℝ} (b_nonneg : 0 ≤ b) :
    0 ≤ runningSq sines b := by
  induction running generalizing b with
  | nil => exact b_nonneg
  | keep _ _ ih => exact ih b_nonneg
  | shrink sine_pos _ _ _ _ ih => exact ih (div_nonneg (by linarith only [b_nonneg]) sine_pos.le)

/-- The last intersection lies in the first one and in every visited space. -/
theorem RunningGaps.final_fixed {W X : Projection H} {w : List (Projection H)}
    {sines : List ℝ} (running : RunningGaps W w sines X) {z : H} (fixed : X z = z) :
    W z = z ∧ ∀ p ∈ w, p z = z := by
  induction running with
  | nil => exact ⟨fixed, by simp⟩
  | keep contained _ ih =>
    obtain ⟨inside, later⟩ := ih fixed
    exact ⟨inside, List.forall_mem_cons.mpr ⟨contained z inside, later⟩⟩
  | shrink _ exact _ _ _ ih =>
    obtain ⟨inside, later⟩ := ih fixed
    obtain ⟨old, visited⟩ := (exact z).mp inside
    exact ⟨old, List.forall_mem_cons.mpr ⟨visited, later⟩⟩

/-- The fields fixed by `W`. -/
def fixedSpace (W : Projection H) : Submodule ℝ H :=
  LinearMap.ker (W.toLinearMap - LinearMap.id)

theorem mem_fixedSpace {W : Projection H} {z : H} : z ∈ fixedSpace W ↔ W z = z := by
  simp [fixedSpace, sub_eq_zero]

/-- Each listed sine is recorded at a strict decrease of the fixed space, so in
finite dimension the number of listed sines plus the dimension of the last
fixed space is at most the dimension of the first. -/
theorem RunningGaps.length_add_finrank_le [FiniteDimensional ℝ H] {W X : Projection H}
    {w : List (Projection H)} {sines : List ℝ} (running : RunningGaps W w sines X) :
    sines.length + Module.finrank ℝ (fixedSpace X) ≤ Module.finrank ℝ (fixedSpace W) := by
  induction running with
  | nil => simp
  | keep _ _ ih => exact ih
  | @shrink W W' p X w sines s _ exact moved _ _ ih =>
    obtain ⟨z, inside, outside⟩ := moved
    have smaller : fixedSpace W' < fixedSpace W := by
      refine lt_of_le_of_ne (fun y hy => ?_) (fun same => outside ?_)
      · exact mem_fixedSpace.mpr ((exact y).mp (mem_fixedSpace.mp hy)).1
      · have hz : z ∈ fixedSpace W' := same ▸ mem_fixedSpace.mpr inside
        exact ((exact z).mp (mem_fixedSpace.mp hz)).2
    have drop := Submodule.finrank_lt_finrank_of_lt smaller
    simp only [List.length_cons]
    omega

/-- With every listed squared sine at least `floor`, in finite dimension `B²` is
at most `∑_{r=1}^d floor⁻ʳ`, where `d` is the dimension of the first fixed
space. -/
theorem RunningGaps.runningSq_le_of_floor_finrank [FiniteDimensional ℝ H] {W X : Projection H}
    {w : List (Projection H)} {sines : List ℝ} (running : RunningGaps W w sines X)
    (floor : ℝ) (floor_pos : 0 < floor) (above : ∀ s ∈ sines, floor ≤ s) :
    runningSq sines 0 ≤
      ∑ r ∈ Finset.range (Module.finrank ℝ (fixedSpace W)), floor⁻¹ ^ (r + 1) := by
  refine (runningSq_le_of_floor sines floor floor_pos above).trans ?_
  apply Finset.sum_le_sum_of_subset_of_nonneg
  · intro r hr
    have count := running.length_add_finrank_le
    simp only [Finset.mem_range] at hr ⊢
    omega
  · intro r _ _
    positivity

/-- A projection onto a space contained in `p` ignores a prior application of `p`. -/
private theorem fixed_after {A p : Projection H} (contained : ∀ z, A z = z → p z = z) (y : H) :
    A (p y) = A y := by
  apply ext_inner_right ℝ
  intro u
  rw [A.symmetric, p.symmetric, contained _ (A.idempotent u), ← A.symmetric]

private theorem word_fixed_after (A : Projection H) (w : List (Projection H))
    (contained : ∀ p ∈ w, ∀ z, A z = z → p z = z) (y : H) :
    A (wordMap w y) = A y := by
  induction w generalizing y with
  | nil => rfl
  | cons p w ih =>
    rw [wordMap_cons, ih (fun q hq => contained q (List.mem_cons_of_mem _ hq)),
      fixed_after (contained p (List.mem_cons_self ..))]

private theorem weighted_square {a c b past : ℝ} (a_nonneg : 0 ≤ a)
    (b_nonneg : 0 ≤ b) (past_nonneg : 0 ≤ past) (incoming : a ^ 2 ≤ b * past) :
    (a + c) ^ 2 ≤ (1 + b) * (past + c ^ 2) := by
  rcases b_nonneg.eq_or_lt with zero | positive
  · subst zero
    have : a = 0 := by nlinarith only [incoming, a_nonneg]
    subst this
    nlinarith only [past_nonneg]
  · nlinarith only [positive, incoming, sq_nonneg (a - b * c),
      mul_nonneg (by linarith only [b_nonneg] : 0 ≤ 1 + b) (sub_nonneg.mpr incoming)]

/-- If the incoming field is within `√(b · past)` of the current intersection,
the final field is within `√(B² · (past + 2 · loss))` of the last intersection,
where `B² = runningSq sines b`. -/
theorem RunningGaps.distance_sq {W X : Projection H} {w : List (Projection H)}
    {sines : List ℝ} (running : RunningGaps W w sines X) (y : H) (b past : ℝ)
    (b_nonneg : 0 ≤ b) (past_nonneg : 0 ≤ past) (incoming : ‖y - W y‖ ^ 2 ≤ b * past) :
    ‖wordMap w y - X (wordMap w y)‖ ^ 2 ≤ runningSq sines b * (past + 2 * loss w y) := by
  induction running generalizing y b past with
  | nil => simpa [runningSq, loss] using incoming
  | @keep W p X w sines contained rest ih =>
    have shifted : p y - W (p y) = p (y - W y) := by
      rw [fixed_after contained, map_sub, contained _ (W.idempotent y)]
    have closer : ‖p y - W (p y)‖ ^ 2 ≤ b * (past + ‖y - p y‖ ^ 2) := by
      rw [shifted]
      exact ((p.sq_contraction _).trans incoming).trans
        (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (sq_nonneg _)) b_nonneg)
    have next := ih (p y) b (past + ‖y - p y‖ ^ 2) b_nonneg (by positivity) closer
    rw [wordMap_cons]
    convert next using 2
    simp only [loss]
    ring
  | @shrink W W' p X w sines s sine_pos exact _ gap rest ih =>
    have into_p (z : H) (hz : W' z = z) : p z = z := ((exact z).mp hz).2
    have into_W (z : H) (hz : W' z = z) : W z = z := ((exact z).mp hz).1
    let y' := p y
    let u := y' - W' y'
    have u_visited : p u = u := by
      change p.toLinearMap (y' - W' y') = y' - W' y'
      rw [map_sub, p.idempotent, into_p _ (W'.idempotent y')]
    have u_orthogonal : W' u = 0 := by
      change W'.toLinearMap (y' - W' y') = 0
      rw [map_sub, W'.idempotent, sub_self]
    have u_old : u - W u = y' - W y' := by
      change y' - W' y' - W.toLinearMap (y' - W' y') = _
      rw [map_sub, into_W _ (W'.idempotent y')]
      abel
    have split : y' - W y' = (y - W y) - ((y - y') - W (y - y')) := by
      change p y - W (p y) = (y - W y) - ((y - p y) - W.toLinearMap (y - p y))
      rw [map_sub]
      abel
    have residual : ‖(y - y') - W (y - y')‖ ≤ ‖y - y'‖ := by
      have square := W.residual_sq_le (y - y')
      nlinarith only [square, norm_nonneg ((y - y') - W (y - y')), norm_nonneg (y - y')]
    have triangle : ‖y' - W y'‖ ≤ ‖y - W y‖ + ‖y - y'‖ := by
      rw [split]
      exact (norm_sub_le _ _).trans (add_le_add le_rfl residual)
    have old_sq : ‖y' - W y'‖ ^ 2 ≤ (1 + b) * (past + ‖y - y'‖ ^ 2) :=
      (pow_le_pow_left₀ (norm_nonneg _) triangle 2).trans
        (weighted_square (norm_nonneg _) b_nonneg past_nonneg incoming)
    have friedrichs := gap u u_visited u_orthogonal
    rw [u_old] at friedrichs
    have closer : ‖y' - W' y'‖ ^ 2 ≤ (1 + b) / s * (past + ‖y - y'‖ ^ 2) := by
      rw [div_mul_eq_mul_div, le_div_iff₀ sine_pos]
      change ‖u‖ ^ 2 * s ≤ _
      linarith only [friedrichs, old_sq]
    have next := ih y' ((1 + b) / s) (past + ‖y - y'‖ ^ 2)
      (div_nonneg (by linarith only [b_nonneg]) sine_pos.le) (by positivity) closer
    rw [wordMap_cons, runningSq]
    convert next using 2
    simp only [loss, y']
    ring

/-- A word from the start space with running intersection certificates moves
a starting field by at most `√(1 + B²) + B` times the square root of twice its
loss, where `B² = runningSq sines 0`. -/
theorem word_displacement_sq_of_running (start X : Projection H) (w : List (Projection H))
    (sines : List ℝ) (x : H) (running : RunningGaps start w sines X) (initial : start x = x) :
    ‖wordMap w x - x‖ ^ 2 ≤
      (Real.sqrt (1 + runningSq sines 0) + Real.sqrt (runningSq sines 0)) ^ 2 *
        (2 * loss w x) := by
  let b := runningSq sines 0
  have b_nonneg : 0 ≤ b := running.runningSq_nonneg le_rfl
  have energy_nonneg : 0 ≤ 2 * loss w x := mul_nonneg (by norm_num) (loss_nonnegative w x)
  have endpoint := running.distance_sq x 0 0 le_rfl le_rfl (by simp [initial])
  rw [zero_add] at endpoint
  have common : X (wordMap w x) = X x :=
    word_fixed_after X w (fun p hp z hz => (running.final_fixed hz).2 p hp) x
  rw [common] at endpoint
  have energy : ‖x - X x‖ ^ 2 = ‖wordMap w x - X x‖ ^ 2 + 2 * loss w x := by
    have before := X.pythagoras x
    have after := X.pythagoras (wordMap w x)
    rw [common] at after
    linarith only [before, after, word_loss w x]
  have startBound : ‖x - X x‖ ≤ Real.sqrt (1 + b) * Real.sqrt (2 * loss w x) := by
    rw [← Real.sqrt_mul (by linarith only [b_nonneg])]
    apply Real.le_sqrt_of_sq_le
    linarith only [energy, endpoint]
  have endBound : ‖wordMap w x - X x‖ ≤ Real.sqrt b * Real.sqrt (2 * loss w x) := by
    rw [← Real.sqrt_mul b_nonneg]
    exact Real.le_sqrt_of_sq_le endpoint
  have distance : ‖wordMap w x - x‖ ≤
      (Real.sqrt (1 + b) + Real.sqrt b) * Real.sqrt (2 * loss w x) := by
    rw [show wordMap w x - x = (wordMap w x - X x) - (x - X x) by abel, add_mul]
    exact (norm_sub_le _ _).trans (by linarith only [startBound, endBound])
  calc
    _ ≤ ((Real.sqrt (1 + b) + Real.sqrt b) * Real.sqrt (2 * loss w x)) ^ 2 :=
      pow_le_pow_left₀ (norm_nonneg _) distance 2
    _ = _ := by rw [mul_pow, Real.sq_sqrt energy_nonneg]

/-- The running intersection bound. A closed word with running
intersection certificates from the start space has read coefficient
`√(1 + B²) + B`, `B² = runningSq sines 0`, for any projected observable and any
registered space fixed by every target. -/
theorem closed_signed_read_le_of_running (start X registered : Projection H)
    (w : List (Projection H)) (sines : List ℝ) (g x : H)
    (running : RunningGaps start w sines X)
    (initial : start x = x) (final : start (wordMap w x) = wordMap w x)
    (registered_fixed : ∀ p ∈ w, p (registered g) = registered g) :
    |⟪g, wordMap w x - x⟫_ℝ| ≤
      (Real.sqrt (1 + runningSq sines 0) + Real.sqrt (runningSq sines 0)) *
        ‖start g - registered g‖ * Real.sqrt (2 * loss w x) := by
  rw [Max.RemeshingClosedInstrument.closed_read_eq_sub_common
    start w g (registered g) x initial final registered_fixed]
  let c := Real.sqrt (1 + runningSq sines 0) + Real.sqrt (runningSq sines 0)
  have energy_nonneg : 0 ≤ 2 * loss w x := mul_nonneg (by norm_num) (loss_nonnegative w x)
  have radius : ‖wordMap w x - x‖ ≤ c * Real.sqrt (2 * loss w x) := by
    apply (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp
    rw [mul_pow, Real.sq_sqrt energy_nonneg]
    exact word_displacement_sq_of_running start X w sines x running initial
  calc
    _ ≤ ‖start g - registered g‖ * ‖wordMap w x - x‖ := abs_real_inner_le_norm _ _
    _ ≤ ‖start g - registered g‖ * (c * Real.sqrt (2 * loss w x)) :=
      mul_le_mul_of_nonneg_left radius (norm_nonneg _)
    _ = _ := by ring

end Max.RemeshingRunningIntersection

/-- info: 'Max.RemeshingRunningIntersection.RunningGaps.distance_sq' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.RemeshingRunningIntersection.RunningGaps.distance_sq

/-- info: 'Max.RemeshingRunningIntersection.closed_signed_read_le_of_running' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.RemeshingRunningIntersection.closed_signed_read_le_of_running

/-- info: 'Max.RemeshingRunningIntersection.RunningGaps.length_add_finrank_le' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.RemeshingRunningIntersection.RunningGaps.length_add_finrank_le

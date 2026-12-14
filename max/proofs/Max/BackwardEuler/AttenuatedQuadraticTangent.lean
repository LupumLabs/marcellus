import Max.BackwardEuler.AttenuatedRotationReset
import Max.BackwardEuler.NeutralQuadraticEnvelope
import Mathlib.Analysis.Convex.Topology
import Mathlib.Analysis.LocallyConvex.Separation

/-! # Active quadratic pieces at a stationary axis

Both labels must be available at every phase, and descent holds on their whole
physical state space. Finite maxima of arbitrary PSD quadratic forms induce finite
convex hulls of active first derivatives at every phase minimizing the axis value.
-/

namespace Max.AttenuatedQuadraticTangent

noncomputable section
set_option autoImplicit false

open Max.NeutralQuadraticEnvelope Filter Topology
open scoped ComplexConjugate

open AttenuatedRotationReset (rowAdvance)

abbrev axis : State := (0, 1)

/-- Each registered edge descends on every physical input. Both labels are total
at each phase, and the relation can register several destinations for a label. -/
structure Certificate {V : Type*} (I : V → Type*) [∀ v, Fintype (I v)] [∀ v, Nonempty (I v)]
    (ρ Γ : ℝ) where
  pieces : ∀ v, I v → QuadraticForm ℝ State
  nonneg : ∀ v i x, 0 ≤ pieces v i x
  edge : V → Label → V → Prop
  covers : ∀ v l, ∃ w, edge v l w
  lower : ∀ v x, energy x ≤ quadraticMaximum (pieces v) x
  upper : ∀ v x, quadraticMaximum (pieces v) x ≤ Γ * energy x
  descent : ∀ {v l w}, edge v l w → ∀ x,
    quadraticMaximum (pieces w) (AttenuatedRotationReset.step ρ l x) ≤ quadraticMaximum (pieces v) x

/-- Euclidean pairing on the horizontal plane in real coordinates. -/
def dot (s u : ℂ) : ℝ := s.re * u.re + s.im * u.im

theorem dot_self (s : ℂ) : dot s s = ‖s‖ ^ 2 := by
  rw [Complex.sq_norm, Complex.normSq_apply, dot]

private theorem decompose (u : ℂ) : u = u.re • (1 : ℂ) + u.im • Complex.I := by
  apply Complex.ext <;> simp

/-- The horizontal coordinates of the polar form against the axial unit, divided by two. -/
def crossRow (q : QuadraticForm ℝ State) : ℂ :=
  ⟨QuadraticMap.polar q (1, 0) axis / 2, QuadraticMap.polar q (Complex.I, 0) axis / 2⟩

private theorem polar_eq (q : QuadraticForm ℝ State) (u : ℂ) :
    QuadraticMap.polar q (u, 0) axis = 2 * dot (crossRow q) u := by
  have h : ((u, 0) : State) = u.re • ((1, 0) : State) + u.im • ((Complex.I, 0) : State) := by
    apply Prod.ext (decompose u)
    simp
  rw [h, QuadraticMap.polar_add_left, QuadraticMap.polar_smul_left,
    QuadraticMap.polar_smul_left]
  simp only [smul_eq_mul, crossRow, dot]
  ring

theorem piece_expansion (q : QuadraticForm ℝ State) (u : ℂ) (s t : ℝ) :
    q (s • u, t) = t ^ 2 * q axis + 2 * s * t * dot (crossRow q) u + s ^ 2 * q (u, 0) := by
  have h : ((s • u, t) : State) = s • ((u, 0) : State) + t • axis := by
    apply Prod.ext <;> simp
  rw [h, QuadraticMap.map_add q (s • ((u, 0) : State)) (t • axis), QuadraticMap.polar_smul_left, QuadraticMap.polar_smul_right,
    polar_eq]
  simp only [q.map_smul, smul_eq_mul]
  ring

private theorem piece_le {ι : Type*} [Fintype ι] [Nonempty ι]
    (Q : ι → QuadraticForm ℝ State) (i : ι) (x : State) : Q i x ≤ quadraticMaximum Q x :=
  Finset.le_sup' (fun j => Q j x) (Finset.mem_univ i)

private theorem maximum_selects {ι : Type*} [Fintype ι] [Nonempty ι]
    (Q : ι → QuadraticForm ℝ State) (x : State) : ∃ i, quadraticMaximum Q x = Q i x := by
  obtain ⟨i, _, hi⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty (fun i => Q i x)
  exact ⟨i, hi⟩

/-- A polynomial lower probe touching the maximum on the axis is supported in its
horizontal direction by a piece already active there. -/
theorem active_support_of_probe {ι : Type*} [Fintype ι] [Nonempty ι]
    (Q : ι → QuadraticForm ℝ State) (u : ℂ) (L d : ℝ)
    (h : ∀ t : ℝ, 0 < t → quadraticMaximum Q axis + 2 * t * L + t ^ 2 * d ≤
      quadraticMaximum Q (t • u, 1)) :
    ∃ i, Q i axis = quadraticMaximum Q axis ∧ L ≤ dot (crossRow (Q i)) u := by
  let p (c b f t : ℝ) := c + 2 * t * b + t ^ 2 * f
  let c := quadraticMaximum Q axis
  have hi : ∃ᶠ t in 𝓝[>] (0 : ℝ), ∃ i,
      p c L d t ≤ p (Q i axis) (dot (crossRow (Q i)) u) (Q i (u, 0)) t := by
    apply (show ∀ᶠ t : ℝ in 𝓝[>] 0, 0 < t from self_mem_nhdsWithin).frequently.mono
    intro t ht
    obtain ⟨i, heq⟩ := maximum_selects Q (t • u, 1)
    have bound := h t ht
    rw [heq, piece_expansion] at bound
    exact ⟨i, by simpa [p, c] using bound⟩
  obtain ⟨i, hi⟩ := frequently_exists.mp hi
  have limit (a b f : ℝ) : Tendsto (p a b f) (𝓝[>] 0) (𝓝 a) := by
    have cont : Continuous (p a b f) := by dsimp [p]; fun_prop
    simpa [p] using (cont.tendsto 0).mono_left nhdsWithin_le_nhds
  have ha : Q i axis = c :=
    (piece_le Q i axis).antisymm (le_of_tendsto_of_tendsto_of_frequently (limit ..) (limit ..) hi)
  have lin : ∃ᶠ t in 𝓝[>] (0 : ℝ),
      2 * L + t * d ≤ 2 * dot (crossRow (Q i)) u + t * Q i (u, 0) := by
    apply (hi.and_eventually self_mem_nhdsWithin).mono
    rintro t ⟨ht, hp⟩
    change 0 < t at hp
    dsimp only [p] at ht
    rw [ha] at ht
    by_contra! hn
    nlinarith only [ht, mul_lt_mul_of_pos_left hn hp]
  have linLim (b f : ℝ) : Tendsto (fun t : ℝ => 2 * b + t * f) (𝓝[>] 0) (𝓝 (2 * b)) := by
    have cont : Continuous (fun t : ℝ => 2 * b + t * f) := by fun_prop
    simpa using (cont.tendsto 0).mono_left nhdsWithin_le_nhds
  have hL := le_of_tendsto_of_tendsto_of_frequently (linLim ..) (linLim ..) lin
  exact ⟨i, ha, by linarith⟩

/-- A point belongs to a finite convex hull if each real direction has a supporting generator. -/
theorem mem_hull_of_directional {ι : Type*} [Finite ι] (row : ι → ℂ) (x : ℂ)
    (h : ∀ u, ∃ i, dot x u ≤ dot (row i) u) : x ∈ convexHull ℝ (Set.range row) := by
  by_contra missing
  obtain ⟨f, r, hlow, hhigh⟩ := geometric_hahn_banach_closed_point (convex_convexHull _ _)
    ((Set.finite_range row).isClosed_convexHull ℝ) missing
  let u : ℂ := ⟨f 1, f Complex.I⟩
  have eval (a : ℂ) : f a = dot a u := by
    calc
      f a = f (a.re • (1 : ℂ) + a.im • Complex.I) := congrArg f (decompose a)
      _ = dot a u := by simp only [map_add, map_smul, smul_eq_mul, dot, u]
  obtain ⟨i, hi⟩ := h u
  rw [← eval, ← eval] at hi
  exact hhigh.not_ge (hi.trans (hlow _ (subset_convexHull _ _ ⟨i, rfl⟩)).le)

variable {V : Type*} {I : V → Type*} [∀ v, Fintype (I v)] [∀ v, Nonempty (I v)]
  {ρ Γ : ℝ}

namespace Certificate

abbrev value (C : Certificate I ρ Γ) (v : V) := quadraticMaximum (C.pieces v)

def Minimum (C : Certificate I ρ Γ) (v : V) := ∀ w, C.value v axis ≤ C.value w axis

abbrev Active (C : Certificate I ρ Γ) (v : V) := {i : I v // C.pieces v i axis = C.value v axis}

/-- Divide the horizontal polar vector of an active piece by the value on the axial unit. -/
def row (C : Certificate I ρ Γ) (v : V) (i : C.Active v) : ℂ :=
  (C.value v axis)⁻¹ • crossRow (C.pieces v i)

def tangent (C : Certificate I ρ Γ) (v : V) : Set ℂ := convexHull ℝ (Set.range (C.row v))

theorem one_le_axis (C : Certificate I ρ Γ) (v : V) : 1 ≤ C.value v axis := by
  simpa [energy] using C.lower v axis

theorem exists_minimum [Fintype V] [Nonempty V] (C : Certificate I ρ Γ) :
    ∃ v, C.Minimum v := by
  obtain ⟨v, _, hv⟩ := Finset.exists_mem_eq_inf' Finset.univ_nonempty (fun v => C.value v axis)
  exact ⟨v, fun w => hv ▸ Finset.inf'_le _ (Finset.mem_univ w)⟩

theorem axis_eq_of_edge (C : Certificate I ρ Γ) {v w : V} {l : Label}
    (e : C.edge v l w) (hm : C.Minimum v) : C.value w axis = C.value v axis := by
  have fixed := AttenuatedRotationReset.step_axis ρ l 1
  have d := C.descent e axis
  rw [fixed] at d
  exact d.antisymm (hm w)

theorem minimum_of_edge (C : Certificate I ρ Γ) {v w : V} {l : Label}
    (e : C.edge v l w) (hm : C.Minimum v) : C.Minimum w := by
  intro z
  rw [C.axis_eq_of_edge e hm]
  exact hm z

theorem active_nonempty (C : Certificate I ρ Γ) (v : V) : Nonempty (C.Active v) := by
  obtain ⟨i, hi⟩ := maximum_selects (C.pieces v) axis
  exact ⟨⟨i, hi.symm⟩⟩

private theorem axial_value (C : Certificate I ρ Γ) (v : V) (t : ℝ) :
    C.value v (0, t) = t ^ 2 * C.value v axis := by
  have scaled : ((0, t) : State) = t • axis := by apply Prod.ext <;> simp
  rw [scaled]
  simp only [value, quadraticMaximum, QuadraticMap.map_smul, smul_eq_mul, sq]
  exact (Finset.mul₀_sup' (mul_self_nonneg t) _ _ _).symm

theorem reset_axis_sharp (C : Certificate I ρ (17 / 16)) {v w : V}
    (e : C.edge v .reset w) : C.value w axis = 1 := by
  let x : State := (1 / 4, 1)
  have hx : energy x = 17 / 16 := by norm_num [energy, x, norm_div]
  have hreset : AttenuatedRotationReset.step ρ .reset x = (0, 17 / 16) := by
    norm_num [AttenuatedRotationReset.step, reset, resetWith, x, Complex.div_ofNat_re]
  have h := (C.descent e x).trans (C.upper v x)
  rw [hreset, hx, ← value, axial_value] at h
  exact le_antisymm (by linarith) (C.one_le_axis w)

theorem minimum_axis_sharp (C : Certificate I ρ (17 / 16)) {v : V} (hm : C.Minimum v) :
    C.value v axis = 1 := by
  obtain ⟨w, e⟩ := C.covers v .reset
  exact (C.axis_eq_of_edge e hm).symm.trans (C.reset_axis_sharp e)

private theorem dot_row (C : Certificate I ρ Γ) (v : V) (i : C.Active v) (u : ℂ) :
    dot (C.row v i) u = (C.value v axis)⁻¹ * dot (crossRow (C.pieces v i)) u := by
  simp only [dot, row, Complex.smul_re, Complex.smul_im, smul_eq_mul]
  ring

theorem anchor_mem (C : Certificate I ρ Γ) {v : V} (hm : C.Minimum v) :
    (1 / 4 : ℂ) ∈ C.tangent v := by
  obtain ⟨w, e⟩ := C.covers v .reset
  have heq := C.axis_eq_of_edge e hm
  apply mem_hull_of_directional
  intro u
  let c := C.value v axis
  have hc : 0 < c := lt_of_lt_of_le zero_lt_one (C.one_le_axis v)
  have probe (t : ℝ) (_ : 0 < t) : c + 2 * t * (c * u.re / 4) + t ^ 2 * (c * (u.re / 4) ^ 2)
      ≤ C.value v (t • u, 1) := by
    have h := C.descent e (t • u, 1)
    change C.value w (0, 1 + 1 / 4 * (t • u).re) ≤ _ at h
    rw [axial_value, heq, Complex.smul_re, smul_eq_mul] at h
    calc
      _ = (1 + 1 / 4 * (t * u.re)) ^ 2 * c := by ring
      _ ≤ _ := h
  obtain ⟨i, hi, hd⟩ := active_support_of_probe (C.pieces v) u _ _ probe
  refine ⟨⟨i, hi⟩, ?_⟩
  rw [dot_row]
  have lhs : dot (1 / 4 : ℂ) u = u.re / 4 := by norm_num [dot, Complex.div_ofNat_re]; ring
  rw [lhs]
  change u.re / 4 ≤ c⁻¹ * _
  rw [← div_eq_inv_mul, le_div_iff₀ hc]
  linarith

private theorem dot_pull (ρ : ℝ) (s u : ℂ) :
    dot (rowAdvance ρ s) u = dot s ((ρ : ℂ) * (generator : ℂ) * u) := by
  simp [dot, rowAdvance, Complex.mul_re, Complex.mul_im]
  ring

theorem pull_active_mem (C : Certificate I ρ Γ) {v w : V} (hm : C.Minimum v)
    (e : C.edge v .rotation w) (i : C.Active w) : rowAdvance ρ (C.row w i) ∈ C.tangent v := by
  have heq := C.axis_eq_of_edge e hm
  apply mem_hull_of_directional
  intro u
  let z := (ρ : ℂ) * (generator : ℂ) * u
  have probe (t : ℝ) (_ : 0 < t) :
      C.value v axis + 2 * t * dot (crossRow (C.pieces w i)) z + t ^ 2 * C.pieces w i (z, 0)
        ≤ C.value v (t • u, 1) := by
    have eqn : AttenuatedRotationReset.step ρ .rotation (t • u, 1) = (t • z, 1) := by
      simp [AttenuatedRotationReset.step, AttenuatedRotationReset.rotate, z]
      ring
    have h := (piece_le (C.pieces w) i (AttenuatedRotationReset.step ρ .rotation (t • u, 1))).trans
      (C.descent e (t • u, 1))
    rw [eqn, piece_expansion] at h
    simpa only [i.property.trans heq, one_pow, one_mul, mul_one] using h
  obtain ⟨j, hj, hd⟩ := active_support_of_probe (C.pieces v) u _ _ probe
  refine ⟨⟨j, hj⟩, ?_⟩
  rw [dot_pull, dot_row, dot_row]
  conv_lhs => lhs; rw [heq]
  exact mul_le_mul_of_nonneg_left hd (inv_nonneg.mpr (zero_le_one.trans (C.one_le_axis v)))

theorem pull_tangent_mem (C : Certificate I ρ Γ) {v w : V} (hm : C.Minimum v)
    (e : C.edge v .rotation w) {s : ℂ} (hs : s ∈ C.tangent w) :
    rowAdvance ρ s ∈ C.tangent v := by
  let T : ℂ →ₗ[ℝ] ℂ := (LinearMap.mulLeft ℂ ((ρ : ℂ) * conj (generator : ℂ))).restrictScalars ℝ
  change s ∈ convexHull ℝ _ at hs
  have hincl : Set.range (C.row w) ⊆ T ⁻¹' C.tangent v := by
    rintro _ ⟨i, rfl⟩
    exact C.pull_active_mem hm e i
  exact convexHull_min hincl ((convex_convexHull ℝ _).linear_preimage T) hs

/-- PSD and the physical upper bound jointly constrain the cross vector of every active
piece. This is the squared disk estimate before division by the axial value. -/
theorem crossRow_disk (C : Certificate I ρ Γ) (v : V) (i : C.Active v) :
    ‖crossRow (C.pieces v i)‖ ^ 2 + (C.value v axis) ^ 2 ≤ Γ * C.value v axis := by
  let q := C.pieces v (i : I v)
  let c := C.value v axis
  let s := crossRow q
  let b := ‖s‖ ^ 2
  have hc : 0 < c := zero_lt_one.trans_le (C.one_le_axis v)
  have pos := C.nonneg v i (c • s, -b)
  change 0 ≤ q (c • s, -b) at pos
  rw [piece_expansion, show q axis = c from i.property, show dot (crossRow q) s = b from dot_self s] at pos
  have lower : b ^ 2 ≤ c * q (s, 0) := by
    apply (mul_le_mul_iff_right₀ hc).mp
    nlinarith only [pos]
  have higher := (piece_le (C.pieces v) i ((1 : ℝ) • s, c)).trans (C.upper v ((1 : ℝ) • s, c))
  change q ((1 : ℝ) • s, c) ≤ Γ * energy ((1 : ℝ) • s, c) at higher
  rw [piece_expansion, show q axis = c from i.property,
    show dot (crossRow q) s = b from dot_self s] at higher
  simp only [energy, one_smul, one_pow, one_mul, mul_one] at higher
  change c ^ 2 * c + 2 * c * b + q (s, 0) ≤ Γ * (b + c ^ 2) at higher
  have hb : 0 ≤ b := sq_nonneg _
  have hbpos : 0 < b + c ^ 2 := by positivity
  change b + c ^ 2 ≤ Γ * c
  apply (mul_le_mul_iff_left₀ hbpos).mp
  nlinarith only [lower, mul_le_mul_of_nonneg_left higher hc.le]

/-- The normalized tangent rows lie in the disk of squared radius Γ/c − 1. -/
theorem row_disk (C : Certificate I ρ Γ) (v : V) (i : C.Active v) :
    ‖C.row v i‖ ^ 2 ≤ Γ / C.value v axis - 1 := by
  have h := C.crossRow_disk v i
  have hc := zero_lt_one.trans_le (C.one_le_axis v)
  rw [row, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hc)]
  rw [mul_pow, inv_pow, ← div_eq_inv_mul]
  apply (div_le_iff₀ (sq_pos_of_pos hc)).mpr
  calc
    _ ≤ Γ * C.value v axis - (C.value v axis) ^ 2 := by linarith
    _ = _ := by field_simp

/-- At the sharp gain the reset pins the disk radius to one quarter. -/
theorem sharp_row_norm (C : Certificate I ρ (17 / 16)) {v : V} (hm : C.Minimum v)
    (i : C.Active v) : ‖C.row v i‖ ≤ 1 / 4 := by
  have h := C.row_disk v i
  conv_rhs at h => rw [C.minimum_axis_sharp hm]
  nlinarith only [h, norm_nonneg (C.row v i)]

theorem sharp_tangent_disk (C : Certificate I ρ (17 / 16)) {v : V} (hm : C.Minimum v) :
    C.tangent v ⊆ Metric.closedBall 0 (1 / 4) := by
  apply convexHull_min _ (convex_closedBall _ _)
  rintro _ ⟨i, rfl⟩
  simpa using C.sharp_row_norm hm i

end Certificate
end
end Max.AttenuatedQuadraticTangent

/-- info: 'Max.AttenuatedQuadraticTangent.active_support_of_probe' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.AttenuatedQuadraticTangent.active_support_of_probe

/-- info: 'Max.AttenuatedQuadraticTangent.Certificate.anchor_mem' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.AttenuatedQuadraticTangent.Certificate.anchor_mem

/-- info: 'Max.AttenuatedQuadraticTangent.Certificate.pull_tangent_mem' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.AttenuatedQuadraticTangent.Certificate.pull_tangent_mem

/-- info: 'Max.AttenuatedQuadraticTangent.Certificate.row_disk' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.AttenuatedQuadraticTangent.Certificate.row_disk

/-- info: 'Max.AttenuatedQuadraticTangent.Certificate.sharp_tangent_disk' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.AttenuatedQuadraticTangent.Certificate.sharp_tangent_disk

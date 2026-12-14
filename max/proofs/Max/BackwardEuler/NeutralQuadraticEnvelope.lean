import Max.BackwardEuler.NeutralQuadraticEnvelopeDynamics
import Mathlib.Algebra.Order.GroupWithZero.Finset
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.LinearAlgebra.QuadraticForm.Basic
import Mathlib.Order.Filter.Cofinite
import Mathlib.Order.Filter.Finite
import Mathlib.Topology.Order.Lattice

/-! # No finite quadratic selection for the rational rotation and reset

Polarization writes any real quadratic form in the three physical coordinates.
On a horizontal rotation circle a finite selection must use one candidate at
infinitely many values of the rational circle parameter. Clearing its denominator
gives a polynomial identity. Evaluating at opposite points cancels the cross term
with the axis. The reset forces a strictly positive first-order term on the same ray.
-/

namespace Max.NeutralQuadraticEnvelope

noncomputable section
set_option autoImplicit false

open Filter Polynomial Topology

private def point (x y t : ℝ) : State := (⟨x, y⟩, t)
private def ex : State := point 1 0 0
private def ey : State := point 0 1 0
private def axis : State := point 0 0 1
private def ray (r : ℝ) : State := point r 0 1

/-- Dividing by the positive height recovers a rational parametrization of the radius circle. -/
private def circlePoint (r s : ℝ) : State :=
  point (2 * r * s) (r * (1 - s ^ 2)) (1 + s ^ 2)

/-- One coordinate expression works over the reals and over real polynomials. -/
private def coordinates {R : Type*} [CommRing R] (k : ℝ →+* R)
    (q : QuadraticForm ℝ State) (x y t : R) : R :=
  x ^ 2 * k (q ex) + y ^ 2 * k (q ey) + t ^ 2 * k (q axis) +
    x * y * k (QuadraticMap.polar q ex ey) + x * t * k (QuadraticMap.polar q ex axis) +
    y * t * k (QuadraticMap.polar q ey axis)

private theorem form_coordinates (q : QuadraticForm ℝ State) (x y t : ℝ) :
    q (point x y t) = coordinates (RingHom.id ℝ) q x y t := by
  have decomp : point x y t = x • ex + y • ey + t • axis := by
    apply Prod.ext
    · change (⟨x, y⟩ : ℂ) = x • (1 : ℂ) + y • Complex.I + t • (0 : ℂ)
      apply Complex.ext <;> simp
    · change t = x * 0 + y * 0 + t * 1
      ring
  rw [decomp, QuadraticMap.map_add q (x • ex + y • ey) (t • axis),
    QuadraticMap.map_add q (x • ex) (y • ey)]
  simp only [q.map_smul, QuadraticMap.polar_add_left, QuadraticMap.polar_smul_left,
    QuadraticMap.polar_smul_right, smul_eq_mul, coordinates, RingHom.id_apply]
  ring

/-- Each quadratic piece is continuous in the shared physical state. -/
theorem form_continuous (q : QuadraticForm ℝ State) : Continuous q := by
  have rep : (q : State → ℝ) = fun u => coordinates (RingHom.id ℝ) q u.1.re u.1.im u.2 :=
    funext fun u => form_coordinates q u.1.re u.1.im u.2
  rw [rep]
  unfold coordinates
  fun_prop

private theorem some_polynomial_zero {ι : Type*} [Finite ι] (P : ι → ℝ[X])
    (h : ∀ s : ℝ, ∃ i, (P i).IsRoot s) : ∃ i, P i = 0 := by
  obtain ⟨i, hi⟩ := frequently_exists.mp (Frequently.of_forall (f := cofinite) h)
  exact ⟨i, (P i).eq_zero_of_infinite_isRoot (frequently_cofinite_iff_infinite.mp hi)⟩

private theorem radial_selection {ι : Type*} [Finite ι] (Q : ι → QuadraticForm ℝ State)
    (W : State → ℝ) (select : ∀ x, ∃ i, W x = Q i x)
    (hc : Continuous W) (hom : ∀ (a : ℝ), 0 < a → ∀ x, W (a • x) = a ^ 2 * W x)
    (hA : ∀ x, W (rotate x) ≤ W x) (r : ℝ) :
    ∃ i, W (ray r) = Q i axis + r ^ 2 * Q i ex := by
  let P (i : ι) : ℝ[X] :=
    coordinates C (Q i) (C (2 * r) * X) (C r * (1 - X ^ 2)) (1 + X ^ 2) -
      (1 + X ^ 2) ^ 2 * C (W (ray r))
  have evalP (i : ι) (s : ℝ) :
      (P i).eval s = Q i (circlePoint r s) - (1 + s ^ 2) ^ 2 * W (ray r) := by
    rw [circlePoint, form_coordinates]
    simp [P, coordinates]
  have radial (s : ℝ) : W (circlePoint r s) = (1 + s ^ 2) ^ 2 * W (ray r) := by
    rw [← hom (1 + s ^ 2) (by positivity)]
    change W (_, 1 + s ^ 2) = W ((1 + s ^ 2) • (⟨r, 0⟩ : ℂ), (1 + s ^ 2) * 1)
    rw [mul_one]
    apply invariant_of_equal_radius W hc hA
    apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
    simp only [Complex.sq_norm, Complex.normSq_apply, Complex.smul_re, Complex.smul_im,
      smul_eq_mul]
    ring
  obtain ⟨i, hi⟩ := some_polynomial_zero P fun s => by
    obtain ⟨i, hs⟩ := select (circlePoint r s)
    exact ⟨i, by rw [Polynomial.IsRoot, evalP, ← hs, radial, sub_self]⟩
  have identity (s : ℝ) : Q i (circlePoint r s) = (1 + s ^ 2) ^ 2 * W (ray r) := by
    apply sub_eq_zero.mp
    rw [← evalP, hi, eval_zero]
  have plus := identity 1
  have minus := identity (-1)
  rw [circlePoint, form_coordinates] at plus minus
  simp only [coordinates, RingHom.id_apply] at plus minus
  exact ⟨i, by linear_combination -(plus + minus) / 8⟩

/-- Even an arbitrary selection among finitely many possibly indefinite real forms fails.
Only positivity at the axial unit and homogeneity for positive scalars are needed. -/
theorem no_finite_quadratic_selection {ι : Type*} [Finite ι] (Q : ι → QuadraticForm ℝ State)
    (W : State → ℝ) (select : ∀ x, ∃ i, W x = Q i x)
    (hc : Continuous W) (positive : 0 < W (0, 1))
    (hom : ∀ (a : ℝ), 0 < a → ∀ x, W (a • x) = a ^ 2 * W x)
    (hA : ∀ x, W (rotate x) ≤ W x) (hB : ∀ x, W (reset x) ≤ W x) : False := by
  have freq := Frequently.of_forall (f := 𝓝[>] (0 : ℝ))
    (radial_selection Q W select hc hom hA)
  obtain ⟨i, hi⟩ := frequently_exists.mp freq
  have cr : Continuous ray := by
    change Continuous (fun r : ℝ => ((r : ℂ), (1 : ℝ)))
    fun_prop
  have cq : Continuous (fun r : ℝ => Q i axis + r ^ 2 * Q i ex) := by fun_prop
  have atZero := (isClosed_eq (hc.comp cr) cq).mem_of_frequently_of_tendsto hi
    (tendsto_id.mono_left nhdsWithin_le_nhds)
  have matchAxis : W axis = Q i axis := by simpa [ray, axis] using atZero
  have axialPos : 0 < W axis := positive
  -- After subtracting the common axial value, divide the reset inequality by positive radius.
  have lin : ∃ᶠ r in 𝓝[>] (0 : ℝ), W axis / 2 ≤ r * (Q i ex - W axis / 16) := by
    apply (hi.and_eventually self_mem_nhdsWithin).mono
    rintro r ⟨hr, hrpos⟩
    change 0 < r at hrpos
    have after : reset (ray r) = (1 + r / 4) • axis := by
      change ((0 : ℂ), 1 + 1 / 4 * r) = ((1 + r / 4) • (0 : ℂ), (1 + r / 4) * 1)
      rw [smul_zero, mul_one]
      congr 1
      ring
    have hb := hB (ray r)
    rw [after, hom _ (by positivity), hr, ← matchAxis] at hb
    by_contra! h
    nlinarith [mul_lt_mul_of_pos_left h hrpos]
  have lim : Tendsto (fun r : ℝ => r * (Q i ex - W axis / 16)) (𝓝[>] 0) (𝓝 0) := by
    have idlim : Tendsto (fun r : ℝ => r) (𝓝[>] 0) (𝓝 0) := nhdsWithin_le_nhds
    simpa using idlim.mul_const (Q i ex - W axis / 16)
  exact (not_le.mpr (half_pos axialPos))
    (le_of_tendsto_of_tendsto_of_frequently tendsto_const_nhds lim lin)

/-- The exact all-word physical supremum itself escapes every finite quadratic selection. -/
theorem envelope_not_finite_selection {ι : Type*} [Finite ι] (Q : ι → QuadraticForm ℝ State) :
    ¬ ∀ x, ∃ i, envelope x = Q i x := fun select =>
  no_finite_quadratic_selection Q envelope select envelope_continuous (by simp)
    (fun a _ => envelope_homogeneous a) (fun x => (envelope_turn generator x).le) envelope_reset

/-- The maximum taken over all pieces of a nonempty finite family. -/
def quadraticMaximum {ι M : Type*} [Fintype ι] [Nonempty ι] [AddCommGroup M] [Module ℝ M]
    (Q : ι → QuadraticForm ℝ M) (x : M) : ℝ :=
  Finset.univ.sup' Finset.univ_nonempty (fun i => Q i x)

private theorem maximum_selects {ι : Type*} [Fintype ι] [Nonempty ι]
    (Q : ι → QuadraticForm ℝ State) (x : State) : ∃ i, quadraticMaximum Q x = Q i x := by
  obtain ⟨i, _, hi⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty (fun i => Q i x)
  exact ⟨i, hi⟩

private theorem maximum_continuous {ι : Type*} [Fintype ι] [Nonempty ι]
    (Q : ι → QuadraticForm ℝ State) : Continuous (quadraticMaximum Q) :=
  Continuous.finset_sup'_apply Finset.univ_nonempty fun i _ => form_continuous (Q i)

private theorem maximum_homogeneous {ι : Type*} [Fintype ι] [Nonempty ι]
    (Q : ι → QuadraticForm ℝ State) (a : ℝ) (x : State) :
    quadraticMaximum Q (a • x) = a ^ 2 * quadraticMaximum Q x := by
  simp only [quadraticMaximum, QuadraticMap.map_smul, smul_eq_mul, sq]
  exact (Finset.mul₀_sup' (mul_self_nonneg a) _ _ _).symm

/-- In particular, a finite maximum of real PSD forms positive on the axis must increase
on some allowed transition. The result also allows indefinite pieces. -/
theorem quadratic_maximum_increases {ι : Type*} [Fintype ι] [Nonempty ι]
    (Q : ι → QuadraticForm ℝ State) (positive : 0 < quadraticMaximum Q (0, 1)) :
    ∃ x, quadraticMaximum Q x < quadraticMaximum Q (rotate x) ∨
      quadraticMaximum Q x < quadraticMaximum Q (reset x) := by
  by_contra! never
  exact no_finite_quadratic_selection Q (quadraticMaximum Q) (maximum_selects Q)
    (maximum_continuous Q) positive (fun a _ => maximum_homogeneous Q a)
    (fun x => (never x).1) (fun x => (never x).2)

/-- Finite causal memory fails even with a different native space and family of forms at
each phase. Every phase offers both labels. The linear lifts transport the abstract
rotation/reset pair into each native edge. Only the axial lift has to be detected.
In particular this applies to injective lifts into varying-dimensional native spaces. -/
theorem no_finite_causal_quadratic_envelope {V : Type*} [Fintype V] [Nonempty V]
    {X : V → Type*} [∀ v, AddCommGroup (X v)] [∀ v, Module ℝ (X v)]
    {I : V → Type*} [∀ v, Fintype (I v)] [∀ v, Nonempty (I v)]
    {Edge : V → Label → V → Type*}
    (Q : ∀ v, I v → QuadraticForm ℝ (X v)) (lift : ∀ v, State →ₗ[ℝ] X v)
    (F : ∀ {v l w}, Edge v l w → X v →ₗ[ℝ] X w)
    (complete : ∀ v l, ∃ w, Nonempty (Edge v l w))
    (intertwine : ∀ {v l w} (e : Edge v l w) x, F e (lift v x) = lift w (step l x))
    (positive : ∀ v, 0 < quadraticMaximum (Q v) (lift v (0, 1)))
    (descent : ∀ {v l w} (e : Edge v l w) z,
      quadraticMaximum (Q w) (F e z) ≤ quadraticMaximum (Q v) z) : False := by
  let P (v : V) (i : I v) := (Q v i).comp (lift v)
  let H (v : V) := quadraticMaximum (P v)
  let W (x : State) := Finset.univ.inf' Finset.univ_nonempty (fun v => H v x)
  have pull (v : V) (x : State) : H v x = quadraticMaximum (Q v) (lift v x) := rfl
  have argmin (x : State) : ∃ v, W x = H v x := by
    obtain ⟨v, _, hv⟩ := Finset.exists_mem_eq_inf' Finset.univ_nonempty (fun v => H v x)
    exact ⟨v, hv⟩
  have leEdge (l : Label) (x : State) : W (step l x) ≤ W x := by
    obtain ⟨v, hv⟩ := argmin x
    obtain ⟨w, ⟨e⟩⟩ := complete v l
    calc
      W (step l x) ≤ H w (step l x) := Finset.inf'_le _ (Finset.mem_univ w)
      _ = quadraticMaximum (Q w) (F e (lift v x)) := by rw [pull, intertwine]
      _ ≤ quadraticMaximum (Q v) (lift v x) := descent e _
      _ = W x := hv.symm
  apply no_finite_quadratic_selection (fun j : Σ v, I v => P j.1 j.2) W _ _ _ _
    (leEdge .rotation) (leEdge .reset)
  · intro x
    obtain ⟨v, hv⟩ := argmin x
    obtain ⟨i, hi⟩ := maximum_selects (P v) x
    exact ⟨⟨v, i⟩, hv.trans hi⟩
  · exact Continuous.finset_inf'_apply Finset.univ_nonempty fun v _ => maximum_continuous (P v)
  · obtain ⟨v, hv⟩ := argmin (0, 1)
    rw [hv, pull]
    exact positive v
  · intro a ha x
    simp only [W, H, maximum_homogeneous]
    exact (map_finset_inf' (OrderIso.mulLeft₀ (a ^ 2) (sq_pos_of_pos ha))
      Finset.univ_nonempty (fun v => quadraticMaximum (P v) x)).symm

/-- The zero-feed control has a genuine single positive-definite quadratic witness. -/
theorem zero_feed_quadratic_certificate :
    ∃ q : QuadraticForm ℝ State, q.PosDef ∧ (∀ x, q x = energy x) ∧
      ∀ x, q (rotate x) = q x ∧ q (resetWith 0 x) ≤ q x := by
  let re := Complex.reLm.comp (LinearMap.fst ℝ ℂ ℝ)
  let im := Complex.imLm.comp (LinearMap.fst ℝ ℂ ℝ)
  let ht := LinearMap.snd ℝ ℂ ℝ
  let q : QuadraticForm ℝ State :=
    QuadraticMap.linMulLin re re + QuadraticMap.linMulLin im im + QuadraticMap.linMulLin ht ht
  have eqEnergy (x : State) : q x = energy x := by
    change x.1.re * x.1.re + x.1.im * x.1.im + x.2 * x.2 = ‖x.1‖ ^ 2 + x.2 ^ 2
    rw [Complex.sq_norm, Complex.normSq_apply, sq]
  refine ⟨q, ?_, eqEnergy, ?_⟩
  · intro x hx
    rw [eqEnergy]
    exact energy_positive x hx
  · intro x
    simpa only [eqEnergy] using zero_feed_control x

end
end Max.NeutralQuadraticEnvelope

/-- info: 'Max.NeutralQuadraticEnvelope.no_finite_quadratic_selection' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.NeutralQuadraticEnvelope.no_finite_quadratic_selection

/-- info: 'Max.NeutralQuadraticEnvelope.envelope_not_finite_selection' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.NeutralQuadraticEnvelope.envelope_not_finite_selection

/-- info: 'Max.NeutralQuadraticEnvelope.quadratic_maximum_increases' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.NeutralQuadraticEnvelope.quadratic_maximum_increases

/-- info: 'Max.NeutralQuadraticEnvelope.no_finite_causal_quadratic_envelope' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.NeutralQuadraticEnvelope.no_finite_causal_quadratic_envelope

/-- info: 'Max.NeutralQuadraticEnvelope.zero_feed_quadratic_certificate' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.NeutralQuadraticEnvelope.zero_feed_quadratic_certificate

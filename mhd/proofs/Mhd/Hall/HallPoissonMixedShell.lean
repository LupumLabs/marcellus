import Mhd.Hall.HallPoissonSmoothNoGo

/-!
# A Jacobi obstruction without translation covariance

On the unit, zero-guide `3 × 3 × 1` curl leaf, two mixed-shell Jacobi equations
are incompatible. Their inner actions are fixed by the energy flow and helicity
Casimir. After alternating the correction, the two equations involve the same
unknown coefficient. All native coefficients below use the physical mass pairing.
-/

namespace Mhd.HallLeafModes
open Mhd.HallAdjoint (dot hallCross)
open Mhd.HallAdjoint.Periodic (Field pair)
open Mhd.NativeHallGuide
open Mhd.HallJacobi (Site grid action)
open Mhd.PoissonLinearization
open Filter
open scoped Topology
noncomputable section

/-- The phase index numbered `4 * direction + 2 * polarization + phase`. -/
def phaseIndex (n : Fin 16) : I :=
  (⟨n.val / 4, by omega⟩, ⟨n.val / 2 % 2, by omega⟩, ⟨n.val % 2, by omega⟩)

private abbrev e (n : Fin 16) : X := single (phaseIndex n)

-- Evaluate the native trilinear form on phase vectors using integer numerators.
private def wrapAxis (d : Axis) := ![grid.wraps.x, grid.wraps.y, grid.wraps.z] d

private def edgeSum (a : Row → ℤ) (r : Row) : ℤ :=
  let s := wrapAxis (next r.2)
  let t := wrapAxis (next (next r.2))
  a r + a (t r.1, r.2) + a (s r.1, r.2) + a (t (s r.1), r.2)

private theorem gather_realize (a : Row → ℤ) :
    gatherEdges grid (realize a) = (1/4 : ℝ) • realize (edgeSum a) := by
  funext q
  simp [gatherEdges, realize, unpack, edgeSum, wrapAxis, next, Field.ofComponents,
    Field.x, Field.y, Field.z, Module.End.mul_apply]
  refine ⟨?_, ?_, ?_⟩ <;> ring

private def currentNum (i : I) := edgeSum (currentZ (faceZ i))
private def fieldNum (i : I) := edgeSum (pairingZ (faceZ i))

private theorem gathered_current (i : I) :
    gatherEdges grid (current grid (face (single i))) = (1/4 : ℝ) • realize (currentNum i) := by
  simp only [face, columns_single, current_realize, gather_realize, currentNum]

private theorem gathered_field (i : I) :
    gatherEdges grid (pairing grid (face (single i))) = (1/32 : ℝ) • realize (fieldNum i) := by
  have h : pairing grid (realize (faceZ i)) = (1/8 : ℝ) • realize (pairingZ (faceZ i)) := by
    rw [← pairing_realize, smul_smul]
    norm_num
  simp only [face, columns_single, h, map_smul, gather_realize, fieldNum, smul_smul]
  norm_num

private def tripleZ (a b c : Row → ℤ) (q : Site) : ℤ :=
  a (q,0) * (b (q,1) * c (q,2) - b (q,2) * c (q,1)) +
  a (q,1) * (b (q,2) * c (q,0) - b (q,0) * c (q,2)) +
  a (q,2) * (b (q,0) * c (q,1) - b (q,1) * c (q,0))

private def workNum (i j k : I) : ℤ := -∑ q, tripleZ (currentNum j) (currentNum k) (fieldNum i) q

private theorem native_basis_value (i j k : I) :
    native (single i) (single j) (single k) = (workNum i j k : ℝ) / 512 := by
  unfold native action
  rw [← (curl grid).map_neg, ← (scatter grid).map_neg, curl_adjoint, scatter_adjoint]
  simp only [gathered_current, gathered_field]
  have row (a b c : Row → ℤ) (q : Site) :
      dot (((1/4 : ℝ) • realize a) q) (-hallCross 1 (((1/4 : ℝ) • realize b) q)
        (((1/32 : ℝ) • realize c) q)) = -(tripleZ a b c q : ℝ) / 512 := by
    simp [dot, hallCross, realize, unpack, tripleZ]
    ring
  simp only [metricPair, pair, Pi.neg_apply, row, workNum, Int.cast_neg, Int.cast_sum,
    ← Finset.sum_div, Finset.sum_neg_distrib]
  norm_num [Grid.volume, grid]

private def gram (i j : I) : ℤ :=
  ∑ q : Site, (faceZ i (q,0) * faceZ j (q,0) + faceZ i (q,1) * faceZ j (q,1) +
    faceZ i (q,2) * faceZ j (q,2))

private theorem mass_basis_value (i j : I) : mass (single i) (single j) = (gram i j : ℝ) := by
  simp [mass, face, metricPair, pair, dot, realize, unpack, gram, grid, Grid.volume]

-- Each row contains the inner state and covector, the two outer covectors,
-- and the two nonzero candidates in 32 times the inner action.
private structure RowData where
  state : Fin 16
  covector : Fin 16
  left : Fin 16
  right : Fin 16
  first : Fin 16
  second : Fin 16
  a : ℤ
  b : ℤ

private def witnessRow : Fin 6 → RowData := ![
  ⟨4,15, 8,10, 1, 8,-6, 3⟩,
  ⟨4, 8,10,15, 3,15,-6,-6⟩,
  ⟨4,10,15, 8, 0,13,-6, 3⟩,
  ⟨6,13, 8,11, 0, 0, 0, 0⟩,
  ⟨6, 8,11,13, 0, 0, 0, 0⟩,
  ⟨6,11,13, 8, 3,15,-6,-12⟩]

private def inner (r : RowData) : X := ((r.a : ℝ)/32) • e r.first + ((r.b : ℝ)/32) • e r.second

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem inner_check (t : Fin 6) (j : I) :
    let r := witnessRow t
    workNum (phaseIndex r.state) j (phaseIndex r.covector) =
      16 * (r.a * gram j (phaseIndex r.first) + r.b * gram j (phaseIndex r.second)) := by
  decide +revert +kernel

private theorem native_inner (t : Fin 6) (z : X) :
    let r := witnessRow t
    native (e r.state) z (e r.covector) = mass z (inner r) := by
  let r := witnessRow t
  have eq : (nativeForm (e r.state)).flip (e r.covector) = massForm.flip (inner r) := by
    apply coordinate_ext
    intro j
    change native _ (single j) _ = massForm (single j) (inner r)
    rw [native_basis_value]
    simp only [inner, map_add, map_smul, smul_eq_mul, massForm_apply, e, mass_basis_value]
    have h : (workNum (phaseIndex r.state) j (phaseIndex r.covector) : ℝ) =
        16 * (r.a * (gram j (phaseIndex r.first) : ℝ) + r.b * (gram j (phaseIndex r.second) : ℝ)) := by
      exact_mod_cast inner_check t j
    rw [h]
    ring
  simpa only [LinearMap.flip_apply, nativeForm_apply, massForm_apply] using
    (LinearMap.congr_fun eq z)

private def phaseAction (x v : X) : X := project (action grid (face x) (face v))

private theorem phaseAction_pair (x u v : X) : massForm u (phaseAction x v) = nativeForm x u v := by
  change metricPair grid (face u) (face (project (-(curl grid _)))) =
    metricPair grid (face u) (-(curl grid _))
  rw [map_neg, map_neg, face_project_curl]

private theorem mass_ext {x y : X} (h : ∀ u, massForm u x = massForm u y) : x = y := by
  apply sub_eq_zero.mp
  apply mass_faithful face_injective
  intro u
  change massForm u (x-y) = 0
  rw [map_sub, h, sub_self]

/-- The native Faraday action in the exact-face coordinates, bundled with its state linearity. -/
def nativePhaseTensor : Tangent X := by
  let B : X →ₗ[ℝ] X →ₗ[ℝ] X := LinearMap.mk₂ ℝ phaseAction
    (by intro a b v; apply mass_ext; intro u
        simp only [phaseAction_pair, map_add, LinearMap.add_apply])
    (by intro t a v; apply mass_ext; intro u
        simp only [phaseAction_pair, map_smul, LinearMap.smul_apply])
    (by intro a v w; apply mass_ext; intro u; simp only [phaseAction_pair, map_add])
    (by intro t a v; apply mass_ext; intro u; simp only [phaseAction_pair, map_smul])
  exact LinearMap.toContinuousLinearMap (LinearMap.toContinuousLinearMap.toLinearMap.comp B)

theorem nativePhaseTensor_apply (x v : X) :
    nativePhaseTensor x v = project (action grid (face x) (face v)) := rfl

theorem nativePhaseTensor_pairing (x u v : X) : mass u (nativePhaseTensor x v) = native x u v :=
  phaseAction_pair x u v

private def outerNum (r : RowData) : ℤ :=
  r.a * workNum (phaseIndex r.first) (phaseIndex r.left) (phaseIndex r.right) +
  r.b * workNum (phaseIndex r.second) (phaseIndex r.left) (phaseIndex r.right)

private def outer (T : Tri) (t : Fin 6) : ℝ :=
  let r := witnessRow t
  T (inner r) (e r.left) (e r.right)

private def twoCycles (T : Tri) : ℝ :=
  outer T 0 + outer T 1 + outer T 2 - (outer T 3 + outer T 4 + outer T 5) / 4

private def tensorDiff (T U : Tri) : Tri where
  toFun x := T x - U x
  map_add' a b := by simp only [map_add]; abel
  map_smul' t a := by
    apply LinearMap.ext
    intro u
    apply LinearMap.ext
    intro v
    simp only [map_smul, LinearMap.smul_apply, LinearMap.sub_apply, smul_eq_mul, RingHom.id_apply]
    ring

private theorem operator_value (L : Tangent X) (x u v : X) : operatorForm L x u v = mass u (L x v) := rfl

private theorem tensorDiff_apply (T U : Tri) (x y z : X) :
    tensorDiff T U x y z = T x y z - U x y z := rfl

private theorem twoCycles_sub (T U : Tri) : twoCycles (tensorDiff T U) = twoCycles T - twoCycles U := by
  simp only [twoCycles, outer, tensorDiff_apply]
  ring

private theorem native_outer_values :
    outer nativeForm 0 = 0 ∧ outer nativeForm 1 = 81/128 ∧ outer nativeForm 2 = 81/256 ∧
    outer nativeForm 3 = 0 ∧ outer nativeForm 4 = 0 ∧ outer nativeForm 5 = 0 := by
  have eval (t : Fin 6) : outer nativeForm t = (outerNum (witnessRow t) : ℝ) / 16384 := by
    simp only [outer, inner, map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply,
      smul_eq_mul, e, nativeForm_apply, native_basis_value, outerNum, Int.cast_add, Int.cast_mul]
    ring
  have vals : outerNum (witnessRow 0) = 0 ∧ outerNum (witnessRow 1) = 10368 ∧
      outerNum (witnessRow 2) = 5184 ∧ outerNum (witnessRow 3) = 0 ∧
      outerNum (witnessRow 4) = 0 ∧ outerNum (witnessRow 5) = 0 := by decide +kernel
  obtain ⟨v₀, v₁, v₂, v₃, v₄, v₅⟩ := vals
  norm_num [eval, v₀, v₁, v₂, v₃, v₄, v₅]

private theorem native_cycles :
    outer nativeForm 0 + outer nativeForm 1 + outer nativeForm 2 = 243/256 ∧
    outer nativeForm 3 + outer nativeForm 4 + outer nativeForm 5 = 0 := by
  obtain ⟨a,b,c,d,f,g⟩ := native_outer_values
  norm_num [a,b,c,d,f,g]

private theorem twoCycles_native : twoCycles nativeForm = 243/256 := by
  rw [twoCycles, native_cycles.1, native_cycles.2]
  ring

/-- The two evaluations of the native tensor itself. The second is the zero control
in the correction-eliminating combination. -/
theorem native_mixed_shell_jacobi_values :
    let v := fun n : Fin 16 ↦ single (phaseIndex n)
    let J := fun x ↦ cyclic massPair (nativePhaseTensor x) nativePhaseTensor
    J (v 4) (v 8) (v 10) (v 15) = 243/256 ∧ J (v 6) (v 8) (v 11) (v 13) = 0 := by
  have eval (t : Fin 6) :
      let r := witnessRow t
      mass (e r.left) (nativePhaseTensor (nativePhaseTensor (e r.state) (e r.covector)) (e r.right)) =
        outer nativeForm t := by
    let r := witnessRow t
    have hi : nativePhaseTensor (e r.state) (e r.covector) = inner r := by
      apply mass_ext
      intro z
      rw [massForm_apply, nativePhaseTensor_pairing, massForm_apply]
      exact native_inner t z
    dsimp only
    rw [hi, nativePhaseTensor_pairing]
    simp only [outer, nativeForm_apply, r]
  have val := native_cycles
  simp only [← eval] at val
  exact val

private structure Correction (D : Tri) : Prop where
  skew : ∀ a b c, D a b c = -D a c b
  flow : ∀ a b, D a b a = 0
  casimir : ∀ a b, D a b (Q a) = 0

private theorem Correction.swapEnds {D : Tri} (h : Correction D) (a b c : X) :
    D a b c = -D c b a := by
  have t := h.flow (a+c) b
  simp only [map_add, LinearMap.add_apply, h.flow, zero_add, add_zero] at t
  linarith

private theorem Correction.swapFront {D : Tri} (h : Correction D) (a b c : X) :
    D a b c = -D b a c := by
  linarith only [h.swapEnds a b c, h.skew c b a, h.swapEnds c a b]

private theorem Correction.mixed {D : Tri} (h : Correction D) (i k : I) (y : X)
    (hne : shell i ≠ shell k) : D (single i) y (single k) = 0 := by
  have slide (a b : X) : D a y (Q b) = D (Q a) y b := by
    have t := h.casimir (a+b) y
    simp only [map_add, LinearMap.add_apply, h.casimir, zero_add, add_zero] at t
    linarith only [t, h.swapEnds b y (Q a)]
  have t := (slide (single i) (Q (single k))).trans (slide (Q (single i)) (single k))
  rw [Q_squared, Q_squared] at t
  simp only [map_smul, LinearMap.smul_apply, smul_eq_mul] at t
  cases hi : shell i <;> cases hk : shell k <;> simp [hi, hk] at hne
  all_goals
    norm_num [rate, hi, hk] at t
    linarith

private theorem correction_of (L : Tangent X)
    (skew : ∀ x u v, mass u (L x v) + mass v (L x u) = 0)
    (flow : ∀ x u, mass u (L x x) = native x u x)
    (casimir : ∀ x u, mass u (L x (Q x)) = 0) : Correction (tensorDiff (operatorForm L) nativeForm) := by
  constructor
  · intro x u v
    simp only [tensorDiff_apply, operator_value, nativeForm_apply]
    linarith only [skew x u v, native_skew x u v]
  · intro x u
    simp only [tensorDiff_apply, operator_value, nativeForm_apply, flow, sub_self]
  · intro x u
    simp only [tensorDiff_apply, operator_value, nativeForm_apply, casimir,
      native_casimir_of_current x u (current_Q x), sub_zero]

-- For every row the state and the inner covector lie in opposite shells.
private theorem forced_inner (L : Tangent X) (h : Correction (tensorDiff (operatorForm L) nativeForm))
    (t : Fin 6) :
    let r := witnessRow t
    L (e r.state) (e r.covector) = inner r := by
  let r := witnessRow t
  have mixed : shell (phaseIndex r.state) ≠ shell (phaseIndex r.covector) := by
    change shell (phaseIndex (witnessRow t).state) ≠ shell (phaseIndex (witnessRow t).covector)
    decide +revert +kernel
  apply sub_eq_zero.mp
  apply mass_faithful face_injective
  intro z
  change massForm z (_ - _) = 0
  rw [map_sub, massForm_apply, massForm_apply, ← native_inner t z]
  simpa only [tensorDiff_apply, operator_value, nativeForm_apply] using
    (h.mixed (phaseIndex r.state) (phaseIndex r.covector) z mixed)

private theorem twoCycles_correction {D : Tri} (h : Correction D) : twoCycles D = 0 := by
  have mixed (i j : Fin 16) (a : X) (hne : shell (phaseIndex i) ≠ shell (phaseIndex j)) :
      D (e i) a (e j) = 0 := h.mixed _ _ _ hne
  have diag (a b : X) : D a a b = 0 := by linarith only [h.swapFront a a b]
  -- The first cycle leaves 3/32 D(e13,e15,e8). The second leaves four times that amount.
  simp (disch := decide +kernel) [twoCycles, outer, witnessRow, inner, map_add, map_smul,
    LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul, mixed, h.flow, diag,
    h.swapFront (e 15) (e 13) (e 8)]
  ring

/-- For every compatible state-linear tensor, these two physical Jacobi evaluations have
a fixed nonzero linear combination. No translation hypothesis enters the certificate. -/
theorem mixed_shell_jacobi_witness (L : Tangent X)
    (skew : ∀ x u v, mass u (L x v) + mass v (L x u) = 0)
    (flow : ∀ x u, mass u (L x x) = native x u x)
    (casimir : ∀ x u, mass u (L x (Q x)) = 0) :
    let v := fun n : Fin 16 ↦ single (phaseIndex n)
    cyclic massPair (L (v 4)) L (v 8) (v 10) (v 15) -
      cyclic massPair (L (v 6)) L (v 8) (v 11) (v 13) / 4 = 243/256 := by
  have hc := correction_of L skew flow casimir
  have eval (t : Fin 6) :
      let r := witnessRow t
      outer (operatorForm L) t = mass (e r.left) (L (L (e r.state) (e r.covector)) (e r.right)) := by
    dsimp only
    rw [forced_inner L hc t]
    rfl
  have eq := twoCycles_correction hc
  rw [twoCycles_sub, twoCycles_native] at eq
  have val := sub_eq_zero.mp eq
  simp only [twoCycles, eval] at val
  exact val

/-- The exact native energy flow and native helicity Casimir preclude even the
linear-observable Jacobi identity on this leaf, for a state-linear skew tensor. -/
theorem not_linear_jacobi_without_translations (L : Tangent X)
    (skew : ∀ x u v, mass u (L x v) + mass v (L x u) = 0)
    (flow : ∀ x u, mass u (L x x) = native x u x)
    (casimir : ∀ x u, mass u (L x (Q x)) = 0) :
    ¬ ∀ x u v w, cyclic massPair (L x) L u v w = 0 := by
  intro jacobi
  have h := mixed_shell_jacobi_witness L skew flow casimir
  norm_num [jacobi] at h

/-- The symmetry-free obstruction also holds for a tensor that is C¹ locally at zero.
The identities on skewness, energy flow, helicity and Jacobi are all local. -/
theorem not_smooth_jacobi_without_translations (P : X → Action X) (smooth : ContDiffAt ℝ 1 P 0)
    (skew : ∀ᶠ x in 𝓝 (0 : X), ∀ u v, mass u (P x v) + mass v (P x u) = 0)
    (flow : ∀ᶠ x in 𝓝 (0 : X), ∀ u, mass u (P x x) = native x u x)
    (casimir : ∀ᶠ x in 𝓝 (0 : X), P x (Q x) = 0) :
    ¬ ∀ᶠ x in 𝓝 (0 : X), ∀ u v w, cyclic massPair (P x) (fderiv ℝ P x) u v w = 0 := by
  have hflow : ∀ᶠ x in 𝓝 (0 : X), ∀ u, massPair u (P x x) = native x u x := flow
  have faithful (y : X) (h : ∀ u, massPair u y = 0) : y = 0 := mass_faithful face_injective y h
  have lim := rescale_of_contDiff smooth faithful native_flow_hom hflow
  intro jacobi
  apply not_linear_jacobi_without_translations (fderiv ℝ P 0)
  · have hs : ∀ᶠ x in 𝓝 (0 : X), ∀ u v, massPair u (P x v) + massPair v (P x u) = 0 := skew
    exact linear_skew lim hs
  · exact linear_flow lim native_flow_hom hflow
  · intro x u
    let q : Action X := LinearMap.toContinuousLinearMap Q
    have hq : ∀ᶠ b in 𝓝 (0 : X), P b (q b) = 0 := casimir
    change massForm u (fderiv ℝ P 0 x (q x)) = 0
    rw [linear_casimir lim q hq x, map_zero]
  · exact linear_jacobi lim massPair rfl (smooth.continuousAt_fderiv (by decide)) jacobi

end
end Mhd.HallLeafModes

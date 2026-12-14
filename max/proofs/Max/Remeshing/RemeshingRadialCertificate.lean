import Max.Remeshing.RemeshingPhaseCertificate

/-! # Radial certificates for typed remeshing paths

A common transverse sector and scalar axis suffice for the radial envelope.
On the full coefficient spaces, the mass split and the combined action are
checked on every input, including the residual coordinates.
-/

namespace Max.RemeshingRadialCertificate

set_option autoImplicit false

open RecurrentStepCertificate (Path)
open RemeshingPhaseCertificate (ArrivalDefect Certificate evolve gain propagate)
open scoped BigOperators

noncomputable section

/-- The common transverse field and scalar axis. -/
abbrev Sector (U : Type*) := U × ℝ

variable {U : Type*} [NormedAddCommGroup U]

def energy (x : Sector U) : ℝ := ‖x.1‖ ^ 2 + x.2 ^ 2

def envelope (a : ℝ) (x : Sector U) : ℝ :=
  max (energy x) ((|x.2| + a * ‖x.1‖) ^ 2)

def squaredGain (a : ℝ) : ℝ := 1 + a ^ 2

theorem energy_nonneg (x : Sector U) : 0 ≤ energy x := by
  unfold energy
  positivity

theorem one_le_squaredGain (a : ℝ) : 1 ≤ squaredGain a := by
  unfold squaredGain
  linarith [sq_nonneg a]

theorem energy_le_envelope (a : ℝ) (x : Sector U) : energy x ≤ envelope a x :=
  le_max_left _ _

theorem envelope_le_gain (a : ℝ) (x : Sector U) : envelope a x ≤ squaredGain a * energy x := by
  refine max_le (le_mul_of_one_le_left (energy_nonneg x) (one_le_squaredGain a)) ?_
  have slack : squaredGain a * energy x - (|x.2| + a * ‖x.1‖) ^ 2 =
      (‖x.1‖ - a * |x.2|) ^ 2 := by
    unfold squaredGain energy
    rw [← sq_abs x.2]
    ring
  linarith [sq_nonneg (‖x.1‖ - a * |x.2|)]

@[simp] theorem envelope_axis (a t : ℝ) : envelope a ((0 : U), t) = t ^ 2 := by
  simp [envelope, energy]

/-- Nonnegative square roots and the equation for a maximum determine the value. -/
theorem envelope_eq_iff (a : ℝ) (x : Sector U) (y : ℝ) :
    y = envelope a x ↔
      ∃ s v : ℝ, 0 ≤ s ∧ s ^ 2 = ‖x.1‖ ^ 2 ∧ 0 ≤ v ∧ v ^ 2 = x.2 ^ 2 ∧
        energy x ≤ y ∧ (v + a * s) ^ 2 ≤ y ∧
        (y - energy x) * (y - (v + a * s) ^ 2) = 0 := by
  constructor
  · rintro rfl
    refine ⟨‖x.1‖, |x.2|, norm_nonneg _, rfl, abs_nonneg _, sq_abs _, le_max_left _ _,
      le_max_right _ _, ?_⟩
    rcases le_total (energy x) ((|x.2| + a * ‖x.1‖) ^ 2) with h | h
    · simp [envelope, max_eq_right h]
    · simp [envelope, max_eq_left h]
  · rintro ⟨s, v, hs, sqs, hv, sqv, hl, hu, branch⟩
    have hs' : s = ‖x.1‖ := (sq_eq_sq₀ hs (norm_nonneg _)).1 sqs
    have hv' : v = |x.2| := (sq_eq_sq₀ hv (abs_nonneg _)).1 (sqv.trans (sq_abs _).symm)
    subst s
    subst v
    rcases mul_eq_zero.mp branch with h | h
    · exact le_antisymm ((sub_eq_zero.mp h).le.trans (le_max_left _ _)) (max_le hl hu)
    · exact le_antisymm ((sub_eq_zero.mp h).le.trans (le_max_right _ _)) (max_le hl hu)

variable [NormedSpace ℝ U]

/-- Transport in the transverse block leaves the scalar axis unchanged. -/
def transverseAction (C : U →ₗ[ℝ] U) : Sector U →ₗ[ℝ] Sector U :=
  C.prodMap LinearMap.id

@[simp] theorem transverseAction_apply (C : U →ₗ[ℝ] U) (x : Sector U) :
    transverseAction C x = (C x.1, x.2) := rfl

/-- Reset clears the transverse block and adds its feed to the unchanged axial input. -/
def resetAction (f : U →ₗ[ℝ] ℝ) : Sector U →ₗ[ℝ] Sector U :=
  (LinearMap.inr ℝ U ℝ).comp (LinearMap.snd ℝ U ℝ + f.comp (LinearMap.fst ℝ U ℝ))

@[simp] theorem resetAction_apply (f : U →ₗ[ℝ] ℝ) (x : Sector U) :
    resetAction f x = (0, x.2 + f x.1) := rfl

/-- The entire sector edge has one of the two checked block forms. The inequalities are
squared so a Euclidean matrix instance can supply exact quadratic comparisons. -/
inductive Admitted (a : ℝ) : (Sector U →ₗ[ℝ] Sector U) → Prop
  | transverse (C : U →ₗ[ℝ] U) (contractive : ∀ u, ‖C u‖ ^ 2 ≤ ‖u‖ ^ 2) :
      Admitted a (transverseAction C)
  | reset (f : U →ₗ[ℝ] ℝ) (feed : ∀ u, (f u) ^ 2 ≤ a ^ 2 * ‖u‖ ^ 2) :
      Admitted a (resetAction f)

theorem Admitted.envelope_le {a : ℝ} {A : Sector U →ₗ[ℝ] Sector U}
    (check : Admitted a A) (ha : 0 ≤ a) (x : Sector U) : envelope a (A x) ≤ envelope a x := by
  cases check with
  | transverse C hC =>
    have h : ‖C x.1‖ ≤ ‖x.1‖ :=
      (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).1 (hC x.1)
    rw [transverseAction_apply]
    exact max_le_max (add_le_add (hC x.1) le_rfl) <| pow_le_pow_left₀
      (add_nonneg (abs_nonneg _) (mul_nonneg ha (norm_nonneg _)))
      (add_le_add le_rfl (mul_le_mul_of_nonneg_left h ha)) 2
  | reset f hf =>
    have h : |f x.1| ≤ a * ‖x.1‖ := by
      apply (sq_le_sq₀ (abs_nonneg _) (mul_nonneg ha (norm_nonneg _))).mp
      rw [sq_abs, mul_pow]
      exact hf x.1
    rw [resetAction_apply, envelope_axis, ← sq_abs]
    exact (pow_le_pow_left₀ (abs_nonneg _)
      ((abs_add_le x.2 (f x.1)).trans (add_le_add le_rfl h)) 2).trans (le_max_right _ _)

/-- A unit transverse vector attaining the declared feed gives a maximizing reset input. -/
theorem reset_attains_gain {a : ℝ} {f : U →ₗ[ℝ] ℝ} {u : U}
    (unit : ‖u‖ = 1) (tight : f u = a) :
    let x : Sector U := (a • u, 1)
    0 < energy x ∧ energy (resetAction f x) = squaredGain a * energy x := by
  dsimp
  have h : energy ((a • u, 1) : Sector U) = squaredGain a := by
    simp [energy, squaredGain, norm_smul, Real.norm_eq_abs, unit, sq_abs, add_comm]
  rw [h]
  constructor
  · exact zero_lt_one.trans_le (one_le_squaredGain a)
  · simp [energy, squaredGain, map_smul, smul_eq_mul, tight]
    ring

section Physical

variable {V : Type*} {Edge : V → V → Type*} {X R : V → Type*}
variable [∀ v, AddCommGroup (X v)] [∀ v, Module ℝ (X v)]
variable [∀ v, AddCommGroup (R v)] [∀ v, Module ℝ (R v)]
variable {H : (v : V) → X v → ℝ} {a : ℝ} {v w : V}

/-- Exact mass coordinates for the full space at each vertex. The linear equivalence covers
every native direction, and the energy identity checks the absence of mass cross terms. -/
structure MassSplit (U : Type*) [NormedAddCommGroup U] [NormedSpace ℝ U] (R : V → Type*)
    [∀ v, AddCommGroup (R v)] [∀ v, Module ℝ (R v)] (H : (v : V) → X v → ℝ) where
  coordinates : ∀ v, X v ≃ₗ[ℝ] (Sector U × R v)
  scale : ℝ
  scale_pos : 0 < scale
  residualEnergy : ∀ v, R v → ℝ
  residual_nonneg : ∀ v r, 0 ≤ residualEnergy v r
  residual_zero : ∀ v, residualEnergy v 0 = 0
  mass_eq : ∀ v x,
    H v x = scale * energy (coordinates v x).1 + residualEnergy v (coordinates v x).2

variable (D : MassSplit U R H)

def MassSplit.value (a : ℝ) (v : V) (x : X v) : ℝ :=
  D.scale * envelope a (D.coordinates v x).1 + D.residualEnergy v (D.coordinates v x).2

/-- The inverse coordinate map embeds the common sector with zero residual. -/
def MassSplit.lift (v : V) : Sector U →ₗ[ℝ] X v :=
  (D.coordinates v).symm.toLinearMap.comp (LinearMap.inl ℝ (Sector U) (R v))

@[simp] theorem MassSplit.coordinates_lift (v : V) (x : Sector U) :
    D.coordinates v (D.lift v x) = (x, 0) :=
  (D.coordinates v).apply_symm_apply _

theorem MassSplit.mass_lift (v : V) (x : Sector U) :
    H v (D.lift v x) = D.scale * energy x := by
  rw [D.mass_eq, D.coordinates_lift]
  simp [D.residual_zero]

/-- The combined edge, expressed in the checked mass coordinates, is block diagonal
between the sector and residual. The residual can change dimension between vertices. -/
structure CheckedEdge (a : ℝ) {v w : V} (F : X v →ₗ[ℝ] X w) where
  sector : Sector U →ₗ[ℝ] Sector U
  admissible : Admitted a sector
  residual : R v →ₗ[ℝ] R w
  residual_le : ∀ r, D.residualEnergy w (residual r) ≤ D.residualEnergy v r
  action_eq : ∀ x,
    D.coordinates w (F x) = (sector (D.coordinates v x).1, residual (D.coordinates v x).2)

variable {D} {A : X v →ₗ[ℝ] X w}

theorem CheckedEdge.value_le (edge : CheckedEdge D a A) (ha : 0 ≤ a) (x : X v) :
    D.value a w (A x) ≤ D.value a v x := by
  simp only [MassSplit.value, edge.action_eq]
  exact add_le_add (mul_le_mul_of_nonneg_left (edge.admissible.envelope_le ha _) D.scale_pos.le)
    (edge.residual_le _)

theorem CheckedEdge.action_lift (edge : CheckedEdge D a A) (x : Sector U) :
    A (D.lift v x) = D.lift w (edge.sector x) := by
  apply (D.coordinates w).injective
  rw [edge.action_eq, D.coordinates_lift, D.coordinates_lift]
  simp

/-- An attained sector reset is also sharp in the registered full mass. -/
theorem CheckedEdge.reset_attains_gain (edge : CheckedEdge D a A)
    {f : U →ₗ[ℝ] ℝ} {u : U} (shape : edge.sector = resetAction f)
    (unit : ‖u‖ = 1) (tight : f u = a) :
    ∃ x : X v, 0 < H v x ∧ H w (A x) = squaredGain a * H v x := by
  let x : Sector U := (a • u, 1)
  obtain ⟨positive, eq⟩ := RemeshingRadialCertificate.reset_attains_gain unit tight
  change 0 < energy x at positive
  change energy (resetAction f x) = squaredGain a * energy x at eq
  refine ⟨D.lift v x, ?_, ?_⟩
  · rw [D.mass_lift]
    exact mul_pos D.scale_pos positive
  · rw [edge.action_lift, shape, D.mass_lift, D.mass_lift, eq, ← mul_assoc, mul_comm D.scale,
      mul_assoc]

variable (D) (F : ∀ v w, Edge v w → X v →ₗ[ℝ] X w)
variable (ha : 0 ≤ a) (checks : ∀ {v w} (e : Edge v w), CheckedEdge D a (F v w e))
include ha checks

/-- The exact mass and whole-edge checks give a phase certificate for every legal path. -/
theorem MassSplit.toPhaseCertificate :
    Certificate F H (D.value a) (fun _ => 1) (fun _ => squaredGain a) where
  alpha_pos _ := zero_lt_one
  beta_pos _ := zero_lt_one.trans_le (one_le_squaredGain a)
  lower v x := by
    rw [one_mul, D.mass_eq, MassSplit.value]
    exact add_le_add
      (mul_le_mul_of_nonneg_left (energy_le_envelope a (D.coordinates v x).1) D.scale_pos.le) le_rfl
  upper v x := by
    rw [D.mass_eq, MassSplit.value, mul_add, mul_left_comm (squaredGain a)]
    exact add_le_add (mul_le_mul_of_nonneg_left (envelope_le_gain a _) D.scale_pos.le)
      (le_mul_of_one_le_left (D.residual_nonneg v _) (one_le_squaredGain a))
  edge_le e x := (checks e).value_le ha x

theorem MassSplit.physical_propagate_le (p : Path Edge v w) (x : X v) :
    H w (propagate F p x) ≤ squaredGain a * H v x := by
  simpa only [div_one] using (D.toPhaseCertificate F ha checks).physical_propagate_le p x

/-- Arrival defects use the native mass seminorm and the existing typed suffix ledger. -/
theorem MassSplit.norm_evolve_le_gains (n : ∀ v, Seminorm ℝ (X v))
    (sq_norm : ∀ v x, (n v x) ^ 2 = H v x) (p : Path Edge v w)
    (d : ArrivalDefect X p) (x : X v) :
    n w (evolve F p d x) ≤ gain (fun _ => 1) (fun _ => squaredGain a) p * n v x +
      ∑ i, gain (fun _ => 1) (fun _ => squaredGain a) (p.suffixAfter i).2 * n (p.suffixAfter i).1 (d i) :=
  (D.toPhaseCertificate F ha checks).norm_evolve_le_gains n sq_norm p d x

end Physical

end

end Max.RemeshingRadialCertificate

/-- info: 'Max.RemeshingRadialCertificate.envelope_eq_iff' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.RemeshingRadialCertificate.envelope_eq_iff

/-- info: 'Max.RemeshingRadialCertificate.Admitted.envelope_le' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.RemeshingRadialCertificate.Admitted.envelope_le

/-- info: 'Max.RemeshingRadialCertificate.CheckedEdge.reset_attains_gain' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.RemeshingRadialCertificate.CheckedEdge.reset_attains_gain

/-- info: 'Max.RemeshingRadialCertificate.MassSplit.physical_propagate_le' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.RemeshingRadialCertificate.MassSplit.physical_propagate_le

/-- info: 'Max.RemeshingRadialCertificate.MassSplit.norm_evolve_le_gains' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.RemeshingRadialCertificate.MassSplit.norm_evolve_le_gains

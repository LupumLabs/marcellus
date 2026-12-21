import Navier.Analysis.ShearColumnEnsembleBlock
import Navier.Analysis.ShearColumnEnsembleSlab
import Mathlib.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow

/-!
# An obstruction from two equal atoms

On a constant vertical velocity the true drift and the moment curve differ
in their cosine rates. The difference is odd between the atoms and normal
to the cosine amplitude. Cubic cancellation makes it invisible to the sum
of the storage derivatives. The same restriction makes an abrupt change
of direction invisible, even when the all-state bound holds only almost
everywhere in time. Neither atom is asserted to solve the equation.
-/

namespace Navier.Shear.Nonlinear.Column.Ensemble

open MeasureTheory Set

set_option autoImplicit false
noncomputable section

variable {X : Type*} [AddCommGroup X] [Module ℝ X]

def Modes.center (M : Modes X) (s r : ℝ) := s • M.E 0 + r • M.E 1

def Modes.osc (M : Modes X) (b p q : ℝ) := b • M.Z + (p • M.H 0 + q • M.H 1)

def Modes.atom (M : Modes X) (b s r p q : ℝ) := M.center s r + M.osc b p q

/-- Sum of the two readings, twice the expectation. -/
def pair (V : Storage X) (M : Modes X) (b s r A c d : ℝ) :=
  V.value (M.atom b s r (A*c) (A*d)) + V.value (M.atom (-b) s r (-(A*c)) (-(A*d)))

variable {M : Modes X} {V W : Storage X} {F : Flow X}
  {b c d e f l u τ T C : ℝ} {s r A D : ℝ → ℝ}

private theorem reverse (M : Modes X) (b p q : ℝ) :
    M.osc (-b) (-p) (-q) = -M.osc b p q := by
  simp [Modes.osc]
  ac_rfl

private theorem plane (h : Block M V) (b p q a x y : ℝ) :
    V.Q (M.osc b p q) (M.osc a x y) =
      b * a * V.Q M.Z M.Z + (p * x + q * y) * V.Q (M.H 0) (M.H 0) := by
  have diag : V.Q (M.H 0) (M.H 0) = V.Q (M.H 1) (M.H 1) := h.diagonal 0
  simp only [Modes.osc, map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply,
    smul_eq_mul, V.symm (M.H 0) M.Z, V.symm (M.H 1) M.Z, h.mixed,
    h.cross 0 1 (by decide), h.cross 1 0 (by decide), diag]
  ring

/-- Only the length of the fluctuation survives, independently of its direction. -/
theorem Block.pair_eq (h : Block M V) (unit : c ^ 2 + d ^ 2 = 1) (b s r A : ℝ) :
    pair V M b s r A c d = 2 * (V.value (M.center s r) +
      b ^ 2 * V.Q M.Z M.Z + A ^ 2 * V.Q (M.H 0) (M.H 0)) := by
  unfold pair Modes.atom
  rw [reverse]
  simp only [Storage.value, map_add, LinearMap.add_apply, map_neg, LinearMap.neg_apply,
    plane h]
  linarith only [congrArg (fun z => A ^ 2 * z * V.Q (M.H 0) (M.H 0)) unit]

private theorem slopes (h : Block M V) (b s r p q x y i j : ℝ) :
    V.slope (M.atom b s r p q) (M.atom 0 x y i j) +
    V.slope (M.atom (-b) s r (-p) (-q)) (M.atom 0 x y (-i) (-j)) =
    2 * V.slope (M.center s r) (M.center x y) +
      4 * (p * i + q * j) * V.Q (M.H 0) (M.H 0) := by
  have rev : M.osc 0 (-i) (-j) = -M.osc 0 i j := by simpa using reverse M 0 i j
  unfold Modes.atom
  rw [reverse, rev]
  simp only [Storage.slope, map_add, LinearMap.add_apply, map_neg, LinearMap.neg_apply,
    plane h]
  ring

/-- The physical field on the support plane. Each cosine is transported
by its own sine with no exchange between the two horizontal frequencies. -/
def Slice (F : Flow X) (M : Modes X) :=
  ∀ b s r p q : ℝ, F.field (M.atom b s r p q) =
    M.atom 0 (-s + 6 + b*p) (-2*r + b*q) (-p - b*s) (-2*q - b*r)

private theorem comparison (p : Probes F M) (field : Slice F M)
    (s r A b c d δ : ℝ) (unit : c ^ 2 + d ^ 2 = 1) (h : AllStates F V W δ) :
    let x := -s + 6 + b*A*c
    let y := -2*r + b*A*d
    let a := -(c^2 + 2*d^2)*A - b*(c*s + d*r)
    let plus := M.atom b s r (A*c) (A*d)
    let minus := M.atom (-b) s r (-(A*c)) (-(A*d))
    (W.value plus + V.slope plus (M.atom 0 x y (a*c) (a*d))) +
    (W.value minus + V.slope minus (M.atom 0 x y (-(a*c)) (-(a*d)))) ≤ δ + δ := by
  intro x y a plus minus
  have hp := h plus
  have hm := h minus
  have fp : F.field plus = M.atom 0 x y (-(A*c) - b*s) (-2*(A*d) - b*r) := by
    unfold plus x y
    rw [field, mul_assoc b, mul_assoc b A d]
  have fm : F.field minus =
      M.atom 0 x y (-(-(A*c) - b*s)) (-(-2*(A*d) - b*r)) := by
    unfold minus x y
    rw [field]
    congr 1 <;> ring
  rw [fp] at hp
  rw [fm] at hm
  have radial : A*c * (a*c) + A*d * (a*d) =
      A*c * (-(A*c) - b*s) + A*d * (-2*(A*d) - b*r) := by
    calc
      _ = A * a * (c^2 + d^2) := by ring
      _ = _ := by rw [unit]; unfold a; ring
  have eq := slopes (h.block p) b s r (A*c) (A*d) x y (a*c) (a*d)
  rw [radial, ← slopes (h.block p)] at eq
  unfold plus at hp
  unfold minus at hm
  unfold plus minus
  linarith only [hp, hm, eq]

/-- The scalar energy identity is exact on each open slab. -/
theorem Slab.energy (path : Slab s r A b c d l u) {t : ℝ} (ht : t ∈ Ioo l u) :
    HasDerivAt (fun v => s v ^ 2 + r v ^ 2 + A v ^ 2)
      (-2 * (s t ^ 2 + 2 * r t ^ 2 + A t ^ 2 * (c ^ 2 + 2 * d ^ 2)) + 12 * s t) t := by
  obtain ⟨hs, hr, ha⟩ := path.rates t ht
  exact (((hs.pow 2).add (hr.pow 2)).add (ha.pow 2)).congr_deriv (by norm_num; ring)

/-- Continuous endpoint traces and an interior derivative extending
continuously to both ends of the interval. -/
structure Arc (x v : ℝ → ℝ) (l u : ℝ) : Prop where
  continuous : ContinuousOn x (Icc l u)
  velocity : ContinuousOn v (Icc l u)
  rate : ∀ t ∈ Ioo l u, HasDerivAt x (v t) t

/-- The comparison data. The endpoint tests are needed only on the
constant mean and four scalar coordinates. W supplies the partial time
derivative. The chain rule is tested on ordinary coordinate paths, with
no dynamical constraint. D is the primitive of the state-independent
defect. -/
structure Certificate (X : Type*) [AddCommGroup X] [Module ℝ X]
    (T C : ℝ) (D : ℝ → ℝ) where
  M : Modes X
  F : Flow X
  probes : Probes F M
  field : Slice F M
  V : ℝ → Storage X
  W : ℝ → Storage X
  paid : AbsolutelyContinuousOnInterval D 0 T
  bound : ∀ᵐ t ∂volume.restrict (Icc 0 T), AllStates F (V t) (W t) (deriv D t)
  chain : ∀ l u : ℝ, 0 ≤ l → l ≤ u → u ≤ T → ∀ (b : ℝ) (s r p q x y i j : ℝ → ℝ),
    Arc s x l u → Arc r y l u → Arc p i l u → Arc q j l u →
    let z := fun t => M.atom b (s t) (r t) (p t) (q t)
    let g := fun t => (V t).value (z t)
    AbsolutelyContinuousOnInterval g l u ∧
      ∀ᵐ t ∂volume.restrict (Icc l u), HasDerivAt g
        ((W t).value (z t) + (V t).slope (z t) (M.atom 0 (x t) (y t) (i t) (j t))) t
  launch : ∀ b s r p q : ℝ, (V 0).value (M.atom b s r p q) ≤
    C + 0.192 * (b ^ 2 / 2 + (s - 6) ^ 2 + r ^ 2 + p ^ 2 + q ^ 2)
  terminal : ∀ b s r p q : ℝ, r ≤ (V T).value (M.atom b s r p q)

private theorem constant (x l u : ℝ) : Arc (fun _ => x) (fun _ => 0) l u :=
  ⟨continuousOn_const, continuousOn_const, fun t _ => hasDerivAt_const t x⟩

private theorem scale {x v : ℝ → ℝ} (h : Arc x v l u) (c : ℝ) :
    Arc (fun t => x t * c) (fun t => v t * c) l u :=
  ⟨h.continuous.mul continuousOn_const, h.velocity.mul continuousOn_const,
    fun t ht => (h.rate t ht).mul_const c⟩

private theorem opposite {x v : ℝ → ℝ} (h : Arc x v l u) :
    Arc (fun t => -x t) (fun t => -v t) l u :=
  ⟨h.continuous.neg, h.velocity.neg, fun t ht => (h.rate t ht).neg⟩

/-- Equality at the switch follows from equality almost everywhere
and continuity on constant paths. No differential test at τ is needed. -/
theorem Certificate.switch (test : Certificate X T C D) (mid : τ ∈ Ioo 0 T)
    (first : c^2 + d^2 = 1) (second : e^2 + f^2 = 1) (b s r A : ℝ) :
    pair (test.V τ) test.M b s r A c d = pair (test.V τ) test.M b s r A e f := by
  have time := mid.1.trans mid.2
  have trace (b p q : ℝ) : ContinuousOn
      (fun t => (test.V t).value (test.M.atom b s r p q)) (Icc 0 T) := by
    rw [← uIcc_of_le time.le]
    exact (test.chain 0 T le_rfl time.le le_rfl b _ _ _ _ _ _ _ _
      (constant s _ _) (constant r _ _) (constant p _ _) (constant q _ _)).1.continuousOn
  have cont (c d : ℝ) : ContinuousOn (fun t => pair (test.V t) test.M b s r A c d)
      (Icc 0 T) := (trace _ _ _).add (trace _ _ _)
  refine Measure.eqOn_Icc_of_ae_eq volume time.ne ?_ (cont c d) (cont e f)
    (show τ ∈ Icc 0 T from ⟨mid.1.le, mid.2.le⟩)
  filter_upwards [test.bound] with t h
  exact ((h.block test.probes).pair_eq first b s r A).trans
    ((h.block test.probes).pair_eq second b s r A).symm

/-- Integrated all-state comparison on a single slab. -/
theorem Certificate.step (test : Certificate X T C D)
    (lo : 0 ≤ l) (order : l ≤ u) (hi : u ≤ T) (path : Slab s r A b c d l u) :
    pair (test.V u) test.M b (s u) (r u) (A u) c d -
    pair (test.V l) test.M b (s l) (r l) (A l) c d ≤ 2 * (D u - D l) := by
  let x := fun t => -s t + 6 + b*A t*c
  let y := fun t => -2*r t + b*A t*d
  let a := fun t => -(c^2 + 2*d^2)*A t - b*(c*s t + d*r t)
  obtain ⟨cs, cr, ca⟩ := path.continuous
  have sx : Arc s x l u :=
    ⟨cs, by unfold x; fun_prop, fun t ht => (path.rates t ht).1⟩
  have ry : Arc r y l u :=
    ⟨cr, by unfold y; fun_prop, fun t ht => (path.rates t ht).2.1⟩
  have aa : Arc A a l u :=
    ⟨ca, by unfold a; fun_prop, fun t ht => (path.rates t ht).2.2⟩
  have hp := test.chain l u lo order hi b _ _ _ _ _ _ _ _ sx ry (scale aa c) (scale aa d)
  have hm := test.chain l u lo order hi (-b) _ _ _ _ _ _ _ _ sx ry
    (opposite (scale aa c)) (opposite (scale aa d))
  let g := fun t => pair (test.V t) test.M b (s t) (r t) (A t) c d
  have ac : AbsolutelyContinuousOnInterval g l u := hp.1.add hm.1
  have sub : uIcc l u ⊆ uIcc 0 T := by
    rw [uIcc_of_le order, uIcc_of_le (lo.trans (order.trans hi))]
    exact Icc_subset_Icc lo hi
  have paid := test.paid.mono sub
  have bound : (∫ t in l..u, deriv g t) ≤ ∫ t in l..u, deriv D t + deriv D t := by
    apply intervalIntegral.integral_mono_ae_restrict order ac.intervalIntegrable_deriv
      (paid.intervalIntegrable_deriv.add paid.intervalIntegrable_deriv)
    have mono : ae (volume.restrict (Icc l u)) ≤ ae (volume.restrict (Icc 0 T)) :=
      ae_mono (Measure.restrict_mono (Icc_subset_Icc lo hi) le_rfl)
    filter_upwards [mono test.bound, hp.2, hm.2] with t h dp dm
    rw [show deriv g t = _ from (dp.add dm).deriv]
    exact comparison test.probes test.field (s t) (r t) (A t) b c d _ path.unit h
  rw [ac.integral_deriv_eq_sub,
    intervalIntegral.integral_add paid.intervalIntegrable_deriv paid.intervalIntegrable_deriv,
    paid.integral_deriv_eq_sub, ← two_mul] at bound
  exact bound

/-- Weak duality for the two directions. Increasing an integrable paid
defect cannot evade this bound on the total charge. -/
theorem obstruction (test : Certificate X T C D) (mid : τ ∈ Ioo 0 T)
    (first : Slab s r A b c d 0 τ) (second : Slab s r A b e f τ T) :
    r T - 0.192 * (b ^ 2 / 2 + (s 0 - 6) ^ 2 + (r 0) ^ 2 + (A 0) ^ 2) ≤ C + (D T - D 0) := by
  have left := test.step le_rfl mid.1.le mid.2.le first
  have right := test.step mid.1.le mid.2.le le_rfl second
  rw [test.switch mid first.unit second.unit] at left
  have endpt := add_le_add (test.terminal b (s T) (r T) (A T*e) (A T*f))
    (test.terminal (-b) (s T) (r T) (-(A T*e)) (-(A T*f)))
  have start := add_le_add (test.launch b (s 0) (r 0) (A 0*c) (A 0*d))
    (test.launch (-b) (s 0) (r 0) (-(A 0*c)) (-(A 0*d)))
  have unit := congrArg (fun z => A 0 ^ 2 * z) first.unit
  unfold pair at left right
  linarith only [left, right, endpt, start, unit]

end
end Navier.Shear.Nonlinear.Column.Ensemble

/-- info: 'Navier.Shear.Nonlinear.Column.Ensemble.Block.pair_eq' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Shear.Nonlinear.Column.Ensemble.Block.pair_eq

/-- info: 'Navier.Shear.Nonlinear.Column.Ensemble.Slab.energy' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Shear.Nonlinear.Column.Ensemble.Slab.energy

/-- info: 'Navier.Shear.Nonlinear.Column.Ensemble.Certificate.switch' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Shear.Nonlinear.Column.Ensemble.Certificate.switch

/-- info: 'Navier.Shear.Nonlinear.Column.Ensemble.Certificate.step' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Shear.Nonlinear.Column.Ensemble.Certificate.step

/-- info: 'Navier.Shear.Nonlinear.Column.Ensemble.obstruction' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Shear.Nonlinear.Column.Ensemble.obstruction

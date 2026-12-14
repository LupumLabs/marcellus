import Max.Remeshing.RemeshingWhitneyNoDwell

/-! # Signed forcing on a transported neutral line

After two edges, an arrival contributes a scalar determined by the first edge it
traversed. An online ledger keeps the sum of these signed contributions and the
two most recent native fields. The initial field enters the same recurrence as a
new arrival. The controls below use the actual changing Whitney meshes.
-/

namespace Max.RemeshingNeutralForcing

set_option autoImplicit false

open RecurrentStepCertificate (Path)
open RemeshingPhaseCertificate (ArrivalDefect prefixDefect lastDefect snocDefect evolve)
open scoped BigOperators

variable {V : Type*} {Edge : V → V → Type*} {X : V → Type*}
variable {v u w t : V}

section Linear

variable [∀ v, AddCommGroup (X v)] [∀ v, Module ℝ (X v)]

/-- The source row of the first edge gives the coefficient for every legal second edge. -/
structure TwoEdgeCollapse (F : ∀ v w, Edge v w → X v →ₗ[ℝ] X w) where
  neutral : (v : V) → X v
  nonzero : ∀ v, neutral v ≠ 0
  fixed : ∀ {v w} (e : Edge v w), F v w e (neutral v) = neutral w
  charge : ∀ {v w}, Edge v w → X v →ₗ[ℝ] ℝ
  collapse : ∀ {v w t} (e : Edge v w) (f : Edge w t) (x : X v),
    F w t f (F v w e x) = charge e x • neutral t

variable {F : ∀ v w, Edge v w → X v →ₗ[ℝ] X w}

/-- `recent` has traversed one edge. Its recorded scalar is valid on every possible
continuation. The newest arrival still lies in its native space. -/
structure Ledger (C : TwoEdgeCollapse F) (w : V) where
  settled : ℝ
  pending : ℝ
  recent : X w
  newest : X w
  pending_eq : ∀ {t} (f : Edge w t), F w t f recent = pending • C.neutral t

namespace Ledger

def start (C : TwoEdgeCollapse F) (x : X v) : Ledger C v :=
  ⟨0, 0, 0, x, fun _ => by simp⟩

variable {C : TwoEdgeCollapse F}

def readout (s : Ledger C w) : X w := s.settled • C.neutral w + s.recent + s.newest

def push (s : Ledger C u) (e : Edge u w) (z : X w) : Ledger C w :=
  ⟨s.settled + s.pending, C.charge e s.newest, F u w e s.newest, z,
    fun f => C.collapse e f s.newest⟩

theorem readout_push (s : Ledger C u) (e : Edge u w) (z : X w) :
    (s.push e z).readout = F u w e s.readout + z := by
  simp only [push, readout, add_smul, map_add, map_smul, C.fixed, s.pending_eq]

end Ledger

namespace TwoEdgeCollapse

variable (C : TwoEdgeCollapse F)

/-- On any edge admitting a continuation, the row reads one on the fixed section. -/
theorem charge_neutral (e : Edge u w) (f : Edge w t) : C.charge e (C.neutral u) = 1 := by
  apply smul_left_injective ℝ (C.nonzero t)
  simpa only [C.fixed, one_smul] using (C.collapse e f (C.neutral u)).symm

/-- Process a typed history in chronological order. Each update uses one source row. -/
def ledger : {w : V} → (p : Path Edge v w) → ArrivalDefect X p → X v → Ledger C w
  | _, .nil, _, x => Ledger.start C x
  | _, .snoc p e, d, x => (ledger p (prefixDefect d) x).push e (lastDefect d)
termination_by structural _ p => p

@[simp] theorem ledger_snocDefect (p : Path Edge v u) (e : Edge u w)
    (d : ArrivalDefect X p) (z : X w) (x : X v) :
    C.ledger (p.snoc e) (snocDefect d z) x = (C.ledger p d x).push e z := by
  rw [ledger, RemeshingPhaseCertificate.prefixDefect_snocDefect,
    RemeshingPhaseCertificate.lastDefect_snocDefect]

theorem evolve_eq_readout (p : Path Edge v w) (d : ArrivalDefect X p) (x : X v) :
    evolve F p d x = (C.ledger p d x).readout := by
  induction p with
  | nil => simp [evolve, ledger, Ledger.readout, Ledger.start]
  | snoc p e ih => rw [evolve, ledger, Ledger.readout_push, ih]

/-- At length at least two, the settled total accounts for the earlier fields.
The penultimate arrival has a one-edge suffix and the final arrival an identity suffix. -/
theorem evolve_two_snoc (p : Path Edge v u) (e : Edge u w) (f : Edge w t)
    (d : ArrivalDefect X ((p.snoc e).snoc f)) (x : X v) :
    evolve F ((p.snoc e).snoc f) d x =
      (C.ledger ((p.snoc e).snoc f) d x).settled • C.neutral t +
        F w t f (lastDefect (prefixDefect d)) + lastDefect d := by
  rw [C.evolve_eq_readout]
  rfl

/-- An observation annihilating the terminal neutral field sees exactly the final
two arrivals, with their one-edge and identity suffixes. -/
theorem observe_evolve_two_snoc {Y : Type*} [AddCommGroup Y] [Module ℝ Y]
    (obs : X t →ₗ[ℝ] Y) (annihilates : obs (C.neutral t) = 0)
    (p : Path Edge v u) (e : Edge u w) (f : Edge w t)
    (d : ArrivalDefect X ((p.snoc e).snoc f)) (x : X v) :
    obs (evolve F ((p.snoc e).snoc f) d x) =
      obs (F w t f (lastDefect (prefixDefect d))) + obs (lastDefect d) := by
  rw [C.evolve_two_snoc, map_add, map_add, map_smul, annihilates, smul_zero, zero_add]

variable (n : ∀ v, Seminorm ℝ (X v))

/-- This bound includes the empty history, with the initial state in `newest`,
and a single edge, with the transferred initial state in `recent`. -/
theorem norm_evolve_le_readout (p : Path Edge v w) (d : ArrivalDefect X p) (x : X v) :
    n w (evolve F p d x) ≤ |(C.ledger p d x).settled| * n w (C.neutral w) +
      n w (C.ledger p d x).recent + n w (C.ledger p d x).newest := by
  rw [C.evolve_eq_readout, Ledger.readout]
  refine (map_add_le_add (n w) _ _).trans (add_le_add ?_ le_rfl)
  simpa only [map_smul_eq_mul, Real.norm_eq_abs] using
    map_add_le_add (n w) ((C.ledger p d x).settled • C.neutral w) (C.ledger p d x).recent

/-- The signed total is priced only after summation. The two residual terms use
their actual terminal seminorms. -/
theorem norm_evolve_two_snoc (p : Path Edge v u) (e : Edge u w) (f : Edge w t)
    (d : ArrivalDefect X ((p.snoc e).snoc f)) (x : X v) :
    n t (evolve F ((p.snoc e).snoc f) d x) ≤
      |(C.ledger ((p.snoc e).snoc f) d x).settled| * n t (C.neutral t) +
        n t (F w t f (lastDefect (prefixDefect d))) + n t (lastDefect d) :=
  C.norm_evolve_le_readout n ((p.snoc e).snoc f) d x

/-- A one-edge gain and the native energy of the last two arrivals give a
length-independent bound for the field remaining outside the settled term. -/
theorem norm_evolve_two_snoc_l2 (p : Path Edge v u) (e : Edge u w) (f : Edge w t)
    (d : ArrivalDefect X ((p.snoc e).snoc f)) (x : X v) {L : ℝ}
    (gain : ∀ y, n t (F w t f y) ≤ L * n w y) :
    n t (evolve F ((p.snoc e).snoc f) d x) ≤
      |(C.ledger ((p.snoc e).snoc f) d x).settled| * n t (C.neutral t) +
        Real.sqrt (L ^ 2 + 1) * Real.sqrt
          ((n w (lastDefect (prefixDefect d))) ^ 2 + (n t (lastDefect d)) ^ 2) := by
  refine (C.norm_evolve_two_snoc n p e f d x).trans ?_
  rw [add_assoc]
  apply add_le_add le_rfl
  refine (add_le_add (gain _) le_rfl).trans ?_
  let a := n w (lastDefect (prefixDefect d))
  let b := n t (lastDefect d)
  change L * a + b ≤ Real.sqrt (L ^ 2 + 1) * Real.sqrt (a ^ 2 + b ^ 2)
  rw [← Real.sqrt_mul (by positivity)]
  apply Real.le_sqrt_of_sq_le
  nlinarith only [sq_nonneg (L * b - a)]

end TwoEdgeCollapse

end Linear

/-- Sum a native cost at the actual arrival vertex of each defect. -/
def arrivalCost (H : (v : V) → X v → ℝ) (p : Path Edge v w) (d : ArrivalDefect X p) : ℝ :=
  ∑ i, H (p.suffixAfter i).1 (d i)

private theorem cost_cast (H : (v : V) → X v → ℝ) (a b : Σ u, Path Edge u w)
    (h : a = b) (z : X a.1) :
    H a.1 z = H b.1 (cast (congrArg (fun q => X q.1) h) z) := by
  cases h
  rfl

theorem arrivalCost_snoc (H : (v : V) → X v → ℝ) (p : Path Edge v u) (e : Edge u w)
    (d : ArrivalDefect X p) (z : X w) :
    arrivalCost H (p.snoc e) (snocDefect d z) = arrivalCost H p d + H w z := by
  let D := snocDefect (e := e) d z
  unfold arrivalCost
  rw [Fin.sum_univ_castSucc]
  refine (congrArg₂ (· + ·)
    (Finset.sum_congr rfl fun i _ => cost_cast H _ _ (p.suffixAfter_castSucc e i) (D i.castSucc))
    (cost_cast H _ _ (p.suffixAfter_last e) (D (Fin.last p.length)))).trans ?_
  change (∑ i, H _ (prefixDefect D i)) + H w (lastDefect D) = _
  simp only [D, RemeshingPhaseCertificate.prefixDefect_snocDefect,
    RemeshingPhaseCertificate.lastDefect_snocDefect]

namespace Whitney

open RemeshingWhitneyNoDwell
open RemeshingPrimalNeutralControl (edgeCharge two_edges_eq_charge)

noncomputable section

/-- The first actual edge supplies the row through the native read. The second
may select either transfer label on the next mesh. -/
def collapse {V : Type*} (phase : V → Bool) (next : V → Bool → V) :
    TwoEdgeCollapse (menu phase next).action where
  neutral v := neutral (phase v)
  nonzero v := neutral_ne_zero (phase v)
  fixed e := edge_fixes _ _ e.label
  charge {v _} e := (edgeCharge e.label).comp (read (phase v))
  collapse e f x := by
    change edge _ _ f.label (edge _ _ e.label x) = edgeCharge e.label (read _ x) • neutral _
    rw [edge_eq_lift, edge_eq_lift, read_lift, two_edges_eq_charge, map_smul]
    rfl

/-- Read the row from component zero after the first native combined edge. -/
theorem charge_apply {V : Type*} (phase : V → Bool) (next : V → Bool → V) {v w : V}
    (e : RemeshingWhitneyNoDwell.Edge phase next v w) (x : State (phase v)) :
    (collapse phase next).charge e x =
      (read (phase w) ((menu phase next).action v w e x)).1 0 / 2 -
        (read (phase w) ((menu phase next).action v w e x)).2 0 := by
  change edgeCharge e.label (read (phase v) x) =
    (read _ (edge _ _ e.label x)).1 0 / 2 - (read _ (edge _ _ e.label x)).2 0
  rw [edge_eq_lift, read_lift, RemeshingPrimalNeutralControl.edgeCharge_apply]

abbrev registeredCollapse : TwoEdgeCollapse (X := State) registeredMenu.action := collapse id nextMesh

private def physicalPair (p : Bool) : LinearMap.BilinForm ℝ (State p) :=
  PassiveFeedback.productForm (mass p) (magnetic p)

private theorem pair_metric (p : Bool) : PassiveFeedback.IsMetric (physicalPair p) :=
  registeredMenu.massPair_metric p

@[reducible] private def physicalCore (p : Bool) : PreInnerProductSpace.Core ℝ (State p) where
  inner := fun x y => physicalPair p x y
  conj_inner_symm x y := by simpa using (pair_metric p).symm.eq y x
  re_inner_nonneg x := by
    change 0 ≤ physicalPair p x x
    by_cases hx : x = 0
    · simp [hx]
    · exact ((pair_metric p).pos x hx).le
  add_left x y z := LinearMap.BilinForm.add_left (B := physicalPair p) x y z
  smul_left x y r := LinearMap.BilinForm.smul_left (B := physicalPair p) r x y

private def nativeSeminorm (p : Bool) : Seminorm ℝ (State p) :=
  letI := physicalCore p
  letI := InnerProductSpace.Core.toSeminormedAddCommGroup (𝕜 := ℝ) (F := State p)
  letI := InnerProductSpace.Core.toNormedSpace (𝕜 := ℝ) (F := State p)
  normSeminorm ℝ (State p)

private theorem nativeSeminorm_apply (p : Bool) (x : State p) :
    nativeSeminorm p x = Real.sqrt (physical p x) := rfl

private theorem physical_nonneg (p : Bool) (x : State p) : 0 ≤ physical p x :=
  (physicalCore p).re_inner_nonneg x

/-- In the assembled Whitney mass norm the neutral radius is `√(25/8)`.
The squared one-edge bound `7375/896` gives the joint suffix factor `√(8271/896)`. -/
theorem physical_evolve_two_snoc {v u w t : Bool} (p : Path RegisteredEdge v u)
    (e : RegisteredEdge u w) (f : RegisteredEdge w t)
    (d : ArrivalDefect State ((p.snoc e).snoc f)) (x : State v) :
    Real.sqrt (physical t (evolve (X := State) registeredMenu.action ((p.snoc e).snoc f) d x)) ≤
      |(registeredCollapse.ledger ((p.snoc e).snoc f) d x).settled| * Real.sqrt (25 / 8) +
        Real.sqrt (8271 / 896) * Real.sqrt
          (physical w (lastDefect (prefixDefect d)) + physical t (lastDefect d)) := by
  have gain (y : State w) : nativeSeminorm t (registeredMenu.action w t f y) ≤
      Real.sqrt (7375 / 896) * nativeSeminorm w y := by
    rw [nativeSeminorm_apply, nativeSeminorm_apply, ← Real.sqrt_mul (by norm_num)]
    exact Real.sqrt_le_sqrt (path_gain id nextMesh (Path.nil.snoc f) y)
  have factor : Real.sqrt ((7375 : ℝ) / 896) ^ 2 + 1 = 8271 / 896 := by
    rw [Real.sq_sqrt (by norm_num)]
    norm_num
  have q (a : Bool) : registeredCollapse.neutral a = neutral a := rfl
  have h := registeredCollapse.norm_evolve_two_snoc_l2 nativeSeminorm p e f d x gain
  simp only [factor, nativeSeminorm_apply, q, neutral_energy, Real.sq_sqrt (physical_nonneg _ _)] at h
  exact h

/-- The difference of the two lifted kernel summands on the current mesh. -/
def signedDefect (p : Bool) : State p := kernelPart p false - kernelPart p true

theorem signedDefect_eq_lift (p : Bool) :
    signedDefect p = lift p
      (RemeshingPrimalNeutralControl.kernelPart false - RemeshingPrimalNeutralControl.kernelPart true) := by
  rw [map_sub]
  rfl

private theorem pair_self (p : Bool) (x : State p) :
    physicalPair p x x = physical p x := rfl

/-- The unpropagated forcing is orthogonal to the neutral field in the full physical metric. -/
theorem neutral_pair_signedDefect (p : Bool) :
    registeredMenu.massPair p (neutral p) (signedDefect p) = 0 := by
  change physicalPair p (neutral p) (signedDefect p) = 0
  rw [kernel_split p]
  simp only [signedDefect, map_add, LinearMap.add_apply, map_sub, pair_self, kernel_energy]
  rw [(pair_metric p).symm.eq (kernelPart p true) (kernelPart p false)]
  ring

theorem signedDefect_energy (p : Bool) : physical p (signedDefect p) = 150 := by
  have h : physicalPair p (kernelPart p false + kernelPart p true)
      (kernelPart p false + kernelPart p true) = 25 / 8 := by
    rw [← kernel_split p, pair_self, neutral_energy]
  rw [← pair_self]
  simp only [signedDefect, map_sub, LinearMap.sub_apply, map_add, LinearMap.add_apply] at h ⊢
  simp only [pair_self, kernel_energy] at h ⊢
  linarith

/-- The two labels turn this direction into opposite copies of the native neutral section. -/
theorem edge_signedDefect (src dst b : Bool) :
    edge src dst b (signedDefect src) = (if b then (1 : ℝ) else -1) • neutral dst := by
  cases b with
  | false =>
    change _ = (-1 : ℝ) • neutral dst
    rw [signedDefect, map_sub, edge_kills, show edge src dst false (kernelPart src true) = _ from
      opposite_edge src dst true, zero_sub, neg_one_smul]
  | true =>
    change _ = (1 : ℝ) • neutral dst
    rw [signedDefect, map_sub, edge_kills, show edge src dst true (kernelPart src false) = _ from
      opposite_edge src dst false, sub_zero, one_smul]

theorem charge_signedDefect (p b : Bool) :
    edgeCharge b (read p (signedDefect p)) = if b then 1 else -1 := by
  have first : RemeshingPrimalNeutralControl.edge b (read p (signedDefect p)) =
      (if b then (1 : ℝ) else -1) • RemeshingPrimalNeutralControl.q := by
    simpa only [edge_eq_lift, neutral, read_lift, map_smul] using
      congrArg (read (!p)) (edge_signedDefect p (!p) b)
  apply smul_left_injective ℝ RemeshingPrimalNeutralControl.q_ne_zero
  simpa only [first, map_smul, RemeshingPrimalNeutralControl.edge_fixes_q] using
    (two_edges_eq_charge b b (read p (signedDefect p))).symm

/-- Each pair of raw injections sums to zero in the common read coordinates. -/
theorem alternating_reads (a : ℝ) :
    read true (a • signedDefect true) + read false ((-a) • signedDefect false) = 0 := by
  simp only [map_smul, signedDefect_eq_lift, read_lift, neg_smul, map_neg, add_neg_cancel]

private theorem physical_smul (p : Bool) (a : ℝ) (x : State p) :
    physical p (a • x) = a ^ 2 * physical p x := by
  rw [← pair_self, LinearMap.BilinForm.smul_left, LinearMap.BilinForm.smul_right]
  simp only [pair_self]
  ring

/-- Each pair refines with the negative row, then coarsens with the selected row. -/
def pairPath (b : Bool) : ℕ → Path RegisteredEdge false false
  | 0 => .nil
  | n + 1 => ((pairPath b n).snoc (refine false)).snoc (coarsen b)

/-- Append the positive native injection on the fine mesh and its negative on the coarse mesh. -/
def pairArrivals (b : Bool) (a : ℝ) : (n : ℕ) → ArrivalDefect State (pairPath b n)
  | 0 => fun i => i.elim0
  | n + 1 => snocDefect (snocDefect (pairArrivals b a n) (a • signedDefect true))
      ((-a) • signedDefect false)

/-- A final refine transports the last coarse injection and adds zero at the fine destination. -/
def controlledPath (b : Bool) (n : ℕ) : Path RegisteredEdge false true :=
  (pairPath b n).snoc (refine false)

def controlledArrivals (b : Bool) (a : ℝ) (n : ℕ) : ArrivalDefect State (controlledPath b n) :=
  snocDefect (pairArrivals b a n) 0

theorem controlled_length (b : Bool) (n : ℕ) : (controlledPath b n).length = 2 * n + 1 := by
  have h (k : ℕ) : (pairPath b k).length = 2 * k := by
    induction k with
    | zero => rfl
    | succ k ih =>
      change (pairPath b k).length + 1 + 1 = 2 * (k + 1)
      omega
  exact congrArg (· + 1) (h n)

/-- Fixed negative rows cancel the pair. Selecting the positive coarsening row
rectifies both signs, giving two units of neutral amplitude per pair. -/
theorem controlled_evolve (b : Bool) (a : ℝ) (n : ℕ) :
    evolve (X := State) registeredMenu.action (controlledPath b n) (controlledArrivals b a n) 0 =
      (if b then 2 * (n : ℝ) * a else 0) • neutral true := by
  change evolve (X := State) registeredMenu.action ((pairPath b n).snoc (refine false))
    (snocDefect (pairArrivals b a n) 0) 0 = _
  rw [RemeshingPhaseCertificate.evolve_snocDefect, add_zero]
  induction n with
  | zero =>
    change edge false true false 0 = _
    cases b <;> simp
  | succ n ih =>
    simp only [pairArrivals, pairPath, RemeshingPhaseCertificate.evolve_snocDefect, ih]
    change edge false true false
      (edge true false b ((if b then 2 * (n : ℝ) * a else 0) • neutral true + a • signedDefect true)
        + (-a) • signedDefect false) = _
    simp only [map_add, map_smul, edge_fixes, edge_signedDefect, smul_smul, ← add_smul]
    congr 1
    cases b <;> norm_num
    ring

/-- The cost counts every actual native arrival, including the final zero load. -/
theorem controlled_arrival_energy (b : Bool) (a : ℝ) (n : ℕ) :
    arrivalCost physical (controlledPath b n) (controlledArrivals b a n) = 300 * n * a ^ 2 := by
  have h (k : ℕ) : arrivalCost physical (pairPath b k) (pairArrivals b a k) = 300 * k * a ^ 2 := by
    induction k with
    | zero => simp [pairPath, arrivalCost, Path.length]
    | succ k ih =>
      simp only [pairArrivals, pairPath, arrivalCost_snoc, ih, physical_smul, signedDefect_energy]
      push_cast
      ring
  change arrivalCost physical ((pairPath b n).snoc (refine false)) (snocDefect (pairArrivals b a n) 0) = _
  rw [arrivalCost_snoc, h]
  change _ + physicalPair true 0 0 = _
  simp

def unitAmplitude (n : ℕ) : ℝ := Real.sqrt (1 / (300 * (n : ℝ)))

private theorem unitAmplitude_sq (n : ℕ) : unitAmplitude n ^ 2 = 1 / (300 * (n : ℝ)) :=
  Real.sq_sqrt (by positivity)

theorem rectified_amplitude_sq (n : ℕ) (hn : 0 < n) :
    (2 * (n : ℝ) * unitAmplitude n) ^ 2 = (n : ℝ) / 75 := by
  have pos : 0 < (n : ℝ) := Nat.cast_pos.mpr hn
  rw [mul_pow, unitAmplitude_sq]
  field_simp [pos.ne']
  ring

/-- At exactly unit total native injection energy, fixed labels end at zero
and alternating labels have terminal physical energy `n/24`. -/
theorem unit_energy_controls (b : Bool) (n : ℕ) (hn : 0 < n) :
    arrivalCost physical (controlledPath b n) (controlledArrivals b (unitAmplitude n) n) = 1 ∧
      physical true (evolve (X := State) registeredMenu.action (controlledPath b n)
        (controlledArrivals b (unitAmplitude n) n) 0) = if b then (n : ℝ) / 24 else 0 := by
  have pos : 0 < (n : ℝ) := Nat.cast_pos.mpr hn
  constructor
  · rw [controlled_arrival_energy, unitAmplitude_sq]
    field_simp [pos.ne']
  · rw [controlled_evolve, physical_smul, neutral_energy]
    cases b with
    | false => norm_num
    | true =>
      change (2 * (n : ℝ) * unitAmplitude n) ^ 2 * (25 / 8) = (n : ℝ) / 24
      rw [rectified_amplitude_sq n hn]
      ring

/-- One further zero-arrival edge transports the same neutral amplitude to the
coarse endpoint. Both terminal meshes realize the unit-energy family. -/
theorem rectified_on_mesh (t : Bool) (n : ℕ) (hn : 0 < n) :
    ∃ (p : Path RegisteredEdge false t) (d : ArrivalDefect State p),
      p.length = 2 * n + (if t then 1 else 2) ∧ arrivalCost physical p d = 1 ∧
      evolve (X := State) registeredMenu.action p d 0 = (2 * (n : ℝ) * unitAmplitude n) • neutral t := by
  have budget := (unit_energy_controls true n hn).1
  have output := controlled_evolve true (unitAmplitude n) n
  simp only [if_true] at output
  cases t with
  | true => exact ⟨_, _, controlled_length true n, budget, output⟩
  | false =>
    refine ⟨(controlledPath true n).snoc (coarsen false),
      snocDefect (controlledArrivals true (unitAmplitude n) n) 0, ?_, ?_, ?_⟩
    · change (controlledPath true n).length + 1 = 2 * n + 2
      rw [controlled_length]
    · rw [arrivalCost_snoc, budget]
      change 1 + physicalPair false 0 0 = 1
      simp
    · rw [RemeshingPhaseCertificate.evolve_snocDefect]
      change edge true false false (evolve (X := State) registeredMenu.action (controlledPath true n)
        (controlledArrivals true (unitAmplitude n) n) 0) + 0 = _
      rw [output, map_smul, edge_fixes, add_zero]

theorem unbounded_unit_energy (t : Bool) (R : ℝ) :
    ∃ (p : Path RegisteredEdge false t) (d : ArrivalDefect State p),
      arrivalCost physical p d = 1 ∧ R < physical t (evolve (X := State) registeredMenu.action p d 0) := by
  obtain ⟨n, hn⟩ := exists_nat_gt (24 * R)
  obtain ⟨p, d, _, budget, state⟩ := rectified_on_mesh t (n + 1) (by omega)
  refine ⟨p, d, budget, ?_⟩
  rw [state, physical_smul, neutral_energy, rectified_amplitude_sq _ (by omega), Nat.cast_succ]
  linarith

/-- Every terminal linear observation detecting the neutral field has unbounded
squared output at fixed unit native arrival energy, on either mesh. -/
theorem unbounded_unit_observation {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    (t : Bool) (obs : State t →ₗ[ℝ] Y) (detects : obs (neutral t) ≠ 0) (R : ℝ) :
    ∃ (p : Path RegisteredEdge false t) (d : ArrivalDefect State p),
      arrivalCost physical p d = 1 ∧ R < ‖obs (evolve (X := State) registeredMenu.action p d 0)‖ ^ 2 := by
  have energy : 0 < ‖obs (neutral t)‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr detects)
  obtain ⟨n, hn⟩ := exists_nat_gt (75 * R / ‖obs (neutral t)‖ ^ 2)
  have large := (div_lt_iff₀ energy).mp hn
  obtain ⟨p, d, _, budget, state⟩ := rectified_on_mesh t (n + 1) (by omega)
  refine ⟨p, d, budget, ?_⟩
  rw [state, map_smul, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs,
    rectified_amplitude_sq _ (by omega), Nat.cast_succ]
  linarith only [large, energy]

end

end Whitney

end Max.RemeshingNeutralForcing

/-- info: 'Max.RemeshingNeutralForcing.TwoEdgeCollapse.evolve_eq_readout' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.RemeshingNeutralForcing.TwoEdgeCollapse.evolve_eq_readout

/-- info: 'Max.RemeshingNeutralForcing.TwoEdgeCollapse.observe_evolve_two_snoc' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.RemeshingNeutralForcing.TwoEdgeCollapse.observe_evolve_two_snoc

/-- info: 'Max.RemeshingNeutralForcing.TwoEdgeCollapse.norm_evolve_two_snoc_l2' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.RemeshingNeutralForcing.TwoEdgeCollapse.norm_evolve_two_snoc_l2

/-- info: 'Max.RemeshingNeutralForcing.Whitney.collapse' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.RemeshingNeutralForcing.Whitney.collapse

/-- info: 'Max.RemeshingNeutralForcing.Whitney.physical_evolve_two_snoc' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.RemeshingNeutralForcing.Whitney.physical_evolve_two_snoc

/-- info: 'Max.RemeshingNeutralForcing.Whitney.neutral_pair_signedDefect' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.RemeshingNeutralForcing.Whitney.neutral_pair_signedDefect

/-- info: 'Max.RemeshingNeutralForcing.Whitney.charge_signedDefect' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.RemeshingNeutralForcing.Whitney.charge_signedDefect

/-- info: 'Max.RemeshingNeutralForcing.Whitney.controlled_evolve' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.RemeshingNeutralForcing.Whitney.controlled_evolve

/-- info: 'Max.RemeshingNeutralForcing.Whitney.unit_energy_controls' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.RemeshingNeutralForcing.Whitney.unit_energy_controls

/-- info: 'Max.RemeshingNeutralForcing.Whitney.unbounded_unit_energy' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.RemeshingNeutralForcing.Whitney.unbounded_unit_energy

/-- info: 'Max.RemeshingNeutralForcing.Whitney.unbounded_unit_observation' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.RemeshingNeutralForcing.Whitney.unbounded_unit_observation

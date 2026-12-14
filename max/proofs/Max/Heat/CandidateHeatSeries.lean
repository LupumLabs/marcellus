import Max.Heat.CandidateHeat
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Tactic.LinearCombination

/-!
# Exact reuse across an unloaded series split

One face `t → h` becomes `t → y` and `y → h` through a new last cell `y` with zero
injection. Segment resistances, motional drops and probe drops sum to those of the old
face. Steady heat and every split probe then agree exactly, in both directions. The old
face may join two electrodes.
-/

namespace Max.CandidateHeat

open Max.CurrentCertificate (Circuit Node finiteSum)
open Max.SteadyDriveResponse (driveWork)
open scoped BigOperators

set_option autoImplicit false

variable {cells electrodes faces : Nat}

private theorem finiteSum_eq_sum {n : Nat} (f : Fin n → Rat) : finiteSum f = ∑ i, f i :=
  List.sum_ofFn

/-- Endpoint potential: the free potential at a cell, the fixed potential at an electrode. -/
def nodeVoltage (p : Fin cells → Rat) (fixed : Fin electrodes → Rat) :
    Node cells electrodes → Rat
  | .cell v => p v
  | .electrode k => fixed k

/-- The same endpoint in a circuit with one more free cell, placed last. -/
def liftNode : Node cells electrodes → Node (cells + 1) electrodes
  | .cell v => .cell v.castSucc
  | .electrode k => .electrode k

theorem liftNode_eq_cell (n : Node cells electrodes) (v : Fin cells) :
    liftNode n = .cell v.castSucc ↔ n = .cell v := by
  cases n <;> simp [liftNode, Fin.castSucc_inj]

theorem liftNode_ne_last (n : Node cells electrodes) :
    liftNode n ≠ .cell (Fin.last cells) := by
  cases n <;> simp [liftNode, Fin.castSucc_ne_last]

theorem nodeVoltage_lift (p : Fin cells → Rat) (y : Rat) (fixed : Fin electrodes → Rat)
    (n : Node cells electrodes) :
    nodeVoltage (Fin.snoc p y : Fin (cells + 1) → Rat) fixed (liftNode n) = nodeVoltage p fixed n := by
  cases n <;> simp [liftNode, nodeVoltage, Fin.snoc_castSucc]

variable (c : Circuit cells electrodes faces)

theorem incidence_eq (v : Fin cells) (e : Fin faces) :
    c.incidence v e =
      (if c.tail e = .cell v then 1 else 0) - (if c.head e = .cell v then 1 else 0) := rfl

private theorem gradient_nodes (p : Fin cells → Rat) (e : Fin faces) :
    c.gradient p e = nodeVoltage p 0 (c.tail e) - nodeVoltage p 0 (c.head e) := by
  unfold Circuit.gradient
  cases c.tail e <;> cases c.head e <;> rfl

private theorem offset_nodes (e : Fin faces) :
    c.offset e = c.motionalVoltage e +
      (nodeVoltage 0 c.electrodePotential (c.tail e) -
        nodeVoltage 0 c.electrodePotential (c.head e)) := by
  unfold Circuit.offset
  cases c.tail e <;> cases c.head e <;> rfl

private theorem nodeVoltage_add (p : Fin cells → Rat) (fixed : Fin electrodes → Rat)
    (n : Node cells electrodes) :
    nodeVoltage p fixed n = nodeVoltage p 0 n + nodeVoltage 0 fixed n := by
  cases n <;> simp [nodeVoltage]

/-- The replay is conductance times motional voltage plus the endpoint potential drop. -/
theorem replay_eq_nodes (p : Fin cells → Rat) (e : Fin faces) :
    c.replay p e = c.conductance e * (c.motionalVoltage e +
      nodeVoltage p c.electrodePotential (c.tail e) -
        nodeVoltage p c.electrodePotential (c.head e)) := by
  rw [Circuit.replay, gradient_nodes, offset_nodes, nodeVoltage_add p c.electrodePotential (c.tail e),
    nodeVoltage_add p c.electrodePotential (c.head e)]
  ring

/-- An unloaded series split of one face. Resistances, motional drops and the new
free row's zero injection are fixed here. Probe drops are split separately. -/
structure SeriesSplit where
  face : Fin faces
  firstConductance : Rat
  secondConductance : Rat
  first_pos : 0 < firstConductance
  second_pos : 0 < secondConductance
  resistance_sum : 1 / firstConductance + 1 / secondConductance = 1 / c.conductance face
  firstDrive : Rat
  secondDrive : Rat
  drive_sum : firstDrive + secondDrive = c.motionalVoltage face

namespace SeriesSplit

variable {c} (s : SeriesSplit c)

/-- The old face becomes `tail → y` and the new last face is `y → head`. -/
def target : Circuit (cells + 1) electrodes (faces + 1) where
  tail := Fin.snoc (fun e => liftNode (c.tail e)) (.cell (Fin.last cells))
  head := Fin.snoc (fun e => if e = s.face then .cell (Fin.last cells) else liftNode (c.head e))
    (liftNode (c.head s.face))
  conductance := Fin.snoc (fun e => if e = s.face then s.firstConductance else c.conductance e)
    s.secondConductance
  conductance_pos := by
    intro e
    induction e using Fin.lastCases with
    | last => simpa only [Fin.snoc_last] using s.second_pos
    | cast e =>
      simp only [Fin.snoc_castSucc]
      split_ifs
      · exact s.first_pos
      · exact c.conductance_pos e
  electrodePotential := c.electrodePotential
  motionalVoltage := Fin.snoc (fun e => if e = s.face then s.firstDrive else c.motionalVoltage e)
    s.secondDrive
  portInflow := Fin.snoc c.portInflow 0

/-- A split probe row whose two segment drops `w₁` and `w₂` replace the old drop. -/
def probe (w : Fin faces → Rat) (w₁ w₂ : Rat) : Fin (faces + 1) → Rat :=
  Fin.snoc (fun e => if e = s.face then w₁ else w e) w₂

/-- The old face current repeated on both segments. -/
def liftCurrent (f : Fin faces → Rat) : Fin (faces + 1) → Rat := Fin.snoc f (f s.face)

private theorem incidence_castSucc (v : Fin cells) (e : Fin faces) :
    s.target.incidence v.castSucc e.castSucc =
      c.incidence v e + if e = s.face then (if c.head e = .cell v then 1 else 0) else 0 := by
  rw [incidence_eq, incidence_eq]
  simp only [target, Fin.snoc_castSucc, liftNode_eq_cell]
  by_cases he : e = s.face
  · subst he
    simp [(Fin.castSucc_ne_last v).symm]
  · simp [he, liftNode_eq_cell]

private theorem incidence_castSucc_last (v : Fin cells) :
    s.target.incidence v.castSucc (Fin.last faces) =
      -(if c.head s.face = .cell v then 1 else 0) := by
  rw [incidence_eq]
  simp [target, Fin.snoc_last, liftNode_eq_cell, (Fin.castSucc_ne_last v).symm]

private theorem incidence_last_castSucc (e : Fin faces) :
    s.target.incidence (Fin.last cells) e.castSucc = -(if e = s.face then 1 else 0) := by
  rw [incidence_eq]
  by_cases he : e = s.face <;> simp [target, Fin.snoc_castSucc, liftNode_ne_last, he]

private theorem incidence_last_last :
    s.target.incidence (Fin.last cells) (Fin.last faces) = 1 := by
  rw [incidence_eq]
  simp [target, Fin.snoc_last, liftNode_ne_last]

/-- Target outflow at an old cell: the old outflow plus the segment imbalance at the head. -/
theorem outflow_castSucc (F : Fin (faces + 1) → Rat) (v : Fin cells) :
    s.target.outflow F v.castSucc = c.outflow (fun e => F e.castSucc) v +
      if c.head s.face = .cell v then F s.face.castSucc - F (Fin.last faces) else 0 := by
  simp only [Circuit.outflow, finiteSum_eq_sum, Fin.sum_univ_castSucc, incidence_castSucc,
    incidence_castSucc_last, add_mul, Finset.sum_add_distrib, ite_mul, zero_mul,
    Finset.sum_ite_eq', Finset.mem_univ, if_true]
  split_ifs <;> ring

/-- Target outflow at the new cell is the second segment current minus the first. -/
theorem outflow_last (F : Fin (faces + 1) → Rat) :
    s.target.outflow F (Fin.last cells) = F (Fin.last faces) - F s.face.castSucc := by
  simp only [Circuit.outflow, finiteSum_eq_sum, Fin.sum_univ_castSucc, incidence_last_castSucc,
    incidence_last_last, neg_mul, ite_mul, one_mul, zero_mul, Finset.sum_neg_distrib,
    Finset.sum_ite_eq', Finset.mem_univ, if_true]
  ring

private theorem replay_castSucc (p : Fin cells → Rat) (y : Rat) (e : Fin faces) :
    s.target.replay (Fin.snoc p y) e.castSucc =
      if e = s.face then s.firstConductance * (s.firstDrive +
        nodeVoltage p c.electrodePotential (c.tail e) - y) else c.replay p e := by
  rw [replay_eq_nodes, replay_eq_nodes]
  by_cases he : e = s.face
  · simp only [target, Fin.snoc_castSucc, he, if_true, nodeVoltage_lift]
    simp [nodeVoltage, Fin.snoc_last]
  · simp only [target, Fin.snoc_castSucc, he, if_false, nodeVoltage_lift]

private theorem replay_last (p : Fin cells → Rat) (y : Rat) :
    s.target.replay (Fin.snoc p y) (Fin.last faces) = s.secondConductance * (s.secondDrive + y -
      nodeVoltage p c.electrodePotential (c.head s.face)) := by
  rw [replay_eq_nodes]
  simp only [target, Fin.snoc_last, nodeVoltage_lift]
  simp [nodeVoltage, Fin.snoc_last]

/-- The potential of the new cell for a source potential. -/
def splitPotential (p : Fin cells → Rat) : Rat :=
  nodeVoltage p c.electrodePotential (c.tail s.face) + s.firstDrive -
    c.replay p s.face / s.firstConductance

/-- Any source potential extends so that both segments carry the old face current. -/
theorem replay_extend (p : Fin cells → Rat) :
    s.target.replay (Fin.snoc p (s.splitPotential p)) = s.liftCurrent (c.replay p) := by
  have h₁ := ne_of_gt s.first_pos
  have h₂ := ne_of_gt s.second_pos
  have hg := ne_of_gt (c.conductance_pos s.face)
  have hOld := replay_eq_nodes c p s.face
  have hSum := s.resistance_sum
  have hDrive := s.drive_sum
  funext e
  induction e using Fin.lastCases with
  | last =>
    rw [replay_last]
    simp only [liftCurrent, Fin.snoc_last, splitPotential]
    field_simp at hSum ⊢
    rw [hOld]
    rw [← hDrive]
    linear_combination -(s.firstDrive + s.secondDrive +
      nodeVoltage p c.electrodePotential (c.tail s.face) -
        nodeVoltage p c.electrodePotential (c.head s.face)) * hSum
  | cast e =>
    rw [replay_castSucc]
    simp only [liftCurrent, Fin.snoc_castSucc]
    split_ifs with he
    · subst he
      simp only [splitPotential]
      field_simp
      ring
    · rfl

private theorem liftCurrent_castSucc (f : Fin faces → Rat) :
    (fun e => s.liftCurrent f e.castSucc) = f := by
  funext e
  simp [liftCurrent, Fin.snoc_castSucc]

/-- A steady source potential extends to a steady target potential. -/
theorem steady_extend {p : Fin cells → Rat} (hp : c.Steady p) :
    s.target.Steady (Fin.snoc p (s.splitPotential p)) := by
  intro v
  rw [s.replay_extend p]
  induction v using Fin.lastCases with
  | last =>
    rw [s.outflow_last]
    simp [liftCurrent, target, Fin.snoc_last, Fin.snoc_castSucc]
  | cast v =>
    rw [s.outflow_castSucc, s.liftCurrent_castSucc]
    simp [liftCurrent, target, Fin.snoc_last, Fin.snoc_castSucc, hp v]

/-- Every steady target potential restricts to a steady source potential, and the target
current is the lifted source current. -/
theorem steady_restrict {P : Fin (cells + 1) → Rat} (hP : s.target.Steady P) :
    c.Steady (fun v => P v.castSucc) ∧
      s.target.replay P = s.liftCurrent (c.replay fun v => P v.castSucc) := by
  set p : Fin cells → Rat := fun v => P v.castSucc
  have hSnoc : P = Fin.snoc p (P (Fin.last cells)) := (Fin.snoc_init_self P).symm
  set y := P (Fin.last cells)
  have hLast := hP (Fin.last cells)
  rw [s.outflow_last] at hLast
  have hIn : s.target.portInflow (Fin.last cells) = 0 := by simp [target, Fin.snoc_last]
  rw [hIn, sub_eq_zero] at hLast
  have hFirst : s.target.replay P s.face.castSucc = s.firstConductance * (s.firstDrive +
      nodeVoltage p c.electrodePotential (c.tail s.face) - y) := by
    rw [hSnoc, replay_castSucc]
    simp
  have hSecond : s.target.replay P (Fin.last faces) = s.secondConductance * (s.secondDrive + y -
      nodeVoltage p c.electrodePotential (c.head s.face)) := by
    rw [hSnoc, replay_last]
  have hFace : c.replay p s.face = s.target.replay P s.face.castSucc := by
    have h₁ := ne_of_gt s.first_pos
    have h₂ := ne_of_gt s.second_pos
    have hg := ne_of_gt (c.conductance_pos s.face)
    have hSum := s.resistance_sum
    have hDrive := s.drive_sum
    rw [replay_eq_nodes, ← hDrive]
    set x := s.target.replay P s.face.castSucc
    have ha : s.firstDrive + nodeVoltage p c.electrodePotential (c.tail s.face) - y =
        x / s.firstConductance := by
      rw [hFirst]
      field_simp
    have hb : s.secondDrive + y - nodeVoltage p c.electrodePotential (c.head s.face) =
        x / s.secondConductance := by
      rw [← hLast, hSecond]
      field_simp
    have hab : s.firstDrive + s.secondDrive + nodeVoltage p c.electrodePotential (c.tail s.face) -
        nodeVoltage p c.electrodePotential (c.head s.face) =
          x * (1 / s.firstConductance + 1 / s.secondConductance) := by
      linear_combination ha + hb
    rw [hab, hSum]
    field_simp
  have hReplay : s.target.replay P = s.liftCurrent (c.replay p) := by
    funext e
    induction e using Fin.lastCases with
    | last => simp only [liftCurrent, Fin.snoc_last, hFace, hLast]
    | cast e =>
      simp only [liftCurrent, Fin.snoc_castSucc]
      by_cases he : e = s.face
      · subst he
        exact hFace.symm
      · rw [hSnoc, replay_castSucc, if_neg he]
  refine ⟨fun v => ?_, hReplay⟩
  have hv := hP v.castSucc
  rw [hReplay, s.outflow_castSucc, s.liftCurrent_castSucc] at hv
  simpa [liftCurrent, target, Fin.snoc_last, Fin.snoc_castSucc] using hv

/-- Heat of a lifted current equals the source heat. -/
theorem heat_liftCurrent (f : Fin faces → Rat) : s.target.heat (s.liftCurrent f) = c.heat f := by
  have h₁ := ne_of_gt s.first_pos
  have h₂ := ne_of_gt s.second_pos
  have hg := ne_of_gt (c.conductance_pos s.face)
  have hSum := s.resistance_sum
  have hTerm (e : Fin faces) : s.target.faceHeat (s.liftCurrent f) e.castSucc =
      c.faceHeat f e + if e = s.face then f e ^ 2 * (1 / s.firstConductance - 1 / c.conductance e)
        else 0 := by
    simp only [Circuit.faceHeat, target, liftCurrent, Fin.snoc_castSucc]
    split_ifs with he
    · subst he
      ring
    · ring
  simp only [Circuit.heat, finiteSum_eq_sum, Fin.sum_univ_castSucc, hTerm,
    Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, if_true]
  simp only [Circuit.faceHeat, target, liftCurrent, Fin.snoc_last]
  have hSplit : f s.face ^ 2 * (1 / s.firstConductance - 1 / c.conductance s.face) +
      f s.face ^ 2 / s.secondConductance = 0 := by
    rw [← hSum]
    ring
  linarith

/-- Work of a split probe on a lifted current equals the source probe work. -/
theorem driveWork_liftCurrent (w : Fin faces → Rat) {w₁ w₂ : Rat} (hw : w₁ + w₂ = w s.face)
    (f : Fin faces → Rat) : driveWork (s.probe w w₁ w₂) (s.liftCurrent f) = driveWork w f := by
  have hTerm (e : Fin faces) : s.probe w w₁ w₂ e.castSucc * s.liftCurrent f e.castSucc =
      w e * f e + if e = s.face then (w₁ - w e) * f e else 0 := by
    simp only [probe, liftCurrent, Fin.snoc_castSucc]
    split_ifs <;> ring
  simp only [driveWork, finiteSum_eq_sum, Fin.sum_univ_castSucc, hTerm, Finset.sum_add_distrib,
    Finset.sum_ite_eq', Finset.mem_univ, if_true]
  simp only [probe, liftCurrent, Fin.snoc_last]
  rw [← hw]
  ring

/-- Unloaded series reuse: the split target has exactly the source steady heat. -/
theorem isSteadyHeat_iff (H : Rat) : s.target.IsSteadyHeat H ↔ c.IsSteadyHeat H := by
  constructor
  · rintro ⟨P, hP, rfl⟩
    obtain ⟨hp, hReplay⟩ := s.steady_restrict hP
    exact ⟨_, hp, by rw [hReplay, heat_liftCurrent]⟩
  · rintro ⟨p, hp, rfl⟩
    exact ⟨_, s.steady_extend hp, by rw [s.replay_extend, heat_liftCurrent]⟩

/-- Unloaded series reuse: every split probe has exactly the source steady work. -/
theorem isSteadyWork_iff (w : Fin faces → Rat) {w₁ w₂ : Rat} (hw : w₁ + w₂ = w s.face)
    (W : Rat) : IsSteadyWork s.target (s.probe w w₁ w₂) W ↔ IsSteadyWork c w W := by
  constructor
  · rintro ⟨P, hP, rfl⟩
    obtain ⟨hp, hReplay⟩ := s.steady_restrict hP
    exact ⟨_, hp, by rw [hReplay, driveWork_liftCurrent _ _ hw]⟩
  · rintro ⟨p, hp, rfl⟩
    exact ⟨_, s.steady_extend hp, by rw [s.replay_extend, driveWork_liftCurrent _ _ hw]⟩

/-- Any steady target current is the lift of any steady source current. -/
theorem steadyReplay_lift {P : Fin (cells + 1) → Rat} {p : Fin cells → Rat}
    (hP : s.target.Steady P) (hp : c.Steady p) :
    s.target.replay P = s.liftCurrent (c.replay p) := by
  obtain ⟨hq, hReplay⟩ := s.steady_restrict hP
  rw [hReplay, c.steadyReplay_eq hq hp]

end SeriesSplit

end Max.CandidateHeat

/-- info: 'Max.CandidateHeat.SeriesSplit.isSteadyHeat_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.CandidateHeat.SeriesSplit.isSteadyHeat_iff

/-- info: 'Max.CandidateHeat.SeriesSplit.isSteadyWork_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.CandidateHeat.SeriesSplit.isSteadyWork_iff

/-- info: 'Max.CandidateHeat.SeriesSplit.steadyReplay_lift' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.CandidateHeat.SeriesSplit.steadyReplay_lift

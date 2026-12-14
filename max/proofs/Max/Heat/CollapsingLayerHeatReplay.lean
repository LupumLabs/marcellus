import Max.Heat.CollapsingLayerHeat

/-! # Rational attainment in a steady series circuit

The exterior leads have unit resistance. Integrating the proposed Ohmic drops gives the
cell and electrode potentials. Their constitutive replay is checked on every face, and
the original cell rows give exactly the prescribed injections. One internal resistor
suffices at the lower endpoint and two strictly positive resistors suffice everywhere.
-/

namespace Max.CollapsingLayerHeat

open CurrentCertificate (Circuit Node)
open Matrix
open scoped BigOperators

set_option autoImplicit false

variable {n cells electrodes faces : ℕ} {c : Circuit cells electrodes faces}

/-- Attestation for this particular path and potential. -/
structure Path.Observes (s : Path c n) (p : Fin cells → ℚ) (a b R D H : ℚ) : Prop where
  steady : c.Steady p
  ports : s.NonnegativePorts
  entrance : s.entrance p = a
  exitCurrent : s.exitCurrent p = b
  resistance : s.resistance = R
  voltageJump : s.voltageJump p = D
  heat : s.heat p = H

theorem Path.Observes.bounds {s : Path c n} {p : Fin cells → ℚ} {a b R D H : ℚ}
    (h : s.Observes p a b R D H) : Bounds a b R D H := by
  simpa only [h.entrance, h.exitCurrent, h.resistance, h.voltageJump, h.heat] using s.bounds h.steady h.ports

/-- The two electrodes bracket all cells. The resistances include both exterior leads. -/
def seriesCircuit (r : Fin (n+2) → ℚ) (hr : ∀ e, 0 < r e) (left right : ℚ)
    (inflow : Fin (n+1) → ℚ) : Circuit (n+1) 2 (n+2) where
  tail := Fin.cons (.electrode 0) Node.cell
  head := Fin.snoc Node.cell (.electrode 1)
  conductance e := (r e)⁻¹
  conductance_pos e := inv_pos.mpr (hr e)
  electrodePotential := ![left, right]
  motionalVoltage _ := 0
  portInflow := inflow

def seriesPath (hn : 0 < n) (r : Fin (n+2) → ℚ) (hr : ∀ e, 0 < r e)
    (left right : ℚ) (inflow : Fin (n+1) → ℚ) : Path (seriesCircuit r hr left right inflow) n where
  nonempty := hn
  cell := Function.Embedding.refl _
  face := Function.Embedding.refl _
  forward _ := true
  tail_iff k e := by
    refine Fin.cases ?_ (fun i => ?_) e <;> simp [fromNode, seriesCircuit]
    exact (Fin.succ_ne_zero k).symm
  head_iff k e := by
    refine Fin.lastCases ?_ (fun i => ?_) e <;> simp [toNode, seriesCircuit]
    exact (Fin.castSucc_ne_last k).symm
  zeroMotion _ := rfl

/-- The complete node voltage vector includes both electrodes. -/
theorem series_replay (r : Fin (n+2) → ℚ) (hr : ∀ e, 0 < r e)
    (V : Fin (n+3) → ℚ) (q : Fin (n+1) → ℚ) (e : Fin (n+2)) :
    (seriesCircuit r hr (V 0) (V (Fin.last (n+2))) q).replay (fun k => V k.succ.castSucc) e =
      (r e)⁻¹ * (V e.castSucc - V e.succ) := by
  let p := fun k : Fin (n+1) => V k.succ.castSucc
  let fixed : Fin 2 → ℚ := ![V 0, V (Fin.last (n+2))]
  have tail (i : Fin (n+2)) : CandidateHeat.nodeVoltage p fixed
      ((seriesCircuit r hr (V 0) (V (Fin.last (n+2))) q).tail i) = V i.castSucc := by
    refine Fin.cases ?_ (fun j => ?_) i
    · rfl
    · simp [seriesCircuit, p, CandidateHeat.nodeVoltage]
  have head (i : Fin (n+2)) : CandidateHeat.nodeVoltage p fixed
      ((seriesCircuit r hr (V 0) (V (Fin.last (n+2))) q).head i) = V i.succ := by
    refine Fin.lastCases ?_ (fun j => ?_) i
    · simp [seriesCircuit, fixed, CandidateHeat.nodeVoltage]
    · simp [seriesCircuit, p, CandidateHeat.nodeVoltage, Fin.castSucc_succ]
  rw [CandidateHeat.replay_eq_nodes]
  change (r e)⁻¹ * (0 + CandidateHeat.nodeVoltage p fixed _ - CandidateHeat.nodeVoltage p fixed _) = _
  rw [zero_add, tail, head]

/-- Range feasibility allows a new circuit with n strictly positive internal resistors. -/
def RealizableWith (n : ℕ) (a b R D H : ℚ) : Prop :=
  ∃ (c : Circuit (n+1) 2 (n+2)) (s : Path c n) (p : Fin (n+1) → ℚ), s.Observes p a b R D H

def withLeads {α : Type*} (left right : α) (interior : Fin n → α) : Fin (n+2) → α :=
  Fin.cons left (Fin.snoc interior right)

private theorem withLeads_last {α : Type*} (left right : α) (f : Fin n → α) :
    withLeads left right f (Fin.last (n+1)) = right := by
  rw [show Fin.last (n+1) = (Fin.last n).succ from rfl]
  simp [withLeads]

private theorem withLeads_internal {α : Type*} (left right : α) (f : Fin n → α) (i : Fin n) :
    withLeads left right f i.castSucc.succ = f i := by simp [withLeads]

/-- A proposed finite resistive profile is realized by original face replay on a circuit
with two unit leads. The cumulative voltage drop sets both electrodes and every free cell. -/
theorem realize_profile {a b : ℚ} (hn : 0 < n) (r j : Fin n → ℚ) (hr : ∀ i, 0 < r i)
    (ordered : ∀ k : Fin (n+1), withLeads a b j k.castSucc ≤ withLeads a b j k.succ) :
    RealizableWith n a b (∑ i, r i) (∑ i, r i*j i) (∑ i, r i*(j i)^2) := by
  let res := withLeads 1 1 r
  let current := withLeads a b j
  have hres (e : Fin (n+2)) : 0 < res e := by
    refine Fin.cases (show 0 < (1:ℚ) by norm_num) (fun k => ?_) e
    refine Fin.lastCases ?_ (fun i => ?_) k
    · simp [res, withLeads]
    · simpa [res, withLeads] using hr i
  let q := fun k : Fin (n+1) => current k.succ - current k.castSucc
  let V := fun k => -Fin.partialSum (fun e => res e*current e) k
  let p := fun k : Fin (n+1) => V k.succ.castSucc
  let c := seriesCircuit res hres (V 0) (V (Fin.last (n+2))) q
  let s := seriesPath hn res hres (V 0) (V (Fin.last (n+2))) q
  have reads : c.replay p = current := by
    funext e
    rw [show c.replay p e = (res e)⁻¹*(V e.castSucc-V e.succ) from series_replay res hres V q e]
    simp [V, Fin.partialSum_succ, (hres e).ne']
  have steady : c.Steady p := by
    intro k
    rw [reads]
    exact s.outflow_eq current k
  refine ⟨c, s, p, steady, (fun k => sub_nonneg.mpr (ordered k)), ?_, ?_, ?_, ?_, ?_⟩
  · change c.replay p 0 = a
    rw [reads]
    rfl
  · change c.replay p (Fin.last (n+1)) = b
    rw [reads]
    exact withLeads_last a b j
  · change ∑ i : Fin n, ((res i.castSucc.succ)⁻¹)⁻¹ = _
    simp [res, withLeads_internal]
  · rw [s.voltageJump_eq]
    change ∑ i : Fin n, ((res i.castSucc.succ)⁻¹)⁻¹ * c.replay p i.castSucc.succ = _
    rw [reads]
    simp [res, current, withLeads_internal]
  · change ∑ i : Fin n, (c.replay p i.castSucc.succ)^2/(res i.castSucc.succ)⁻¹ = _
    rw [reads]
    simp [res, current, withLeads_internal, div_eq_mul_inv, mul_comm]

theorem one_resistor {a b R m : ℚ} (hR : 0 < R) (ha : a ≤ m) (hb : m ≤ b) :
    RealizableWith 1 a b R (R*m) (R*m^2) := by
  have h := realize_profile (a := a) (b := b) (n := 1) (by decide)
    (fun _ => R) (fun _ => m) (fun _ => hR) (by
      intro k
      fin_cases k
      · exact ha
      · exact hb)
  simpa using h

theorem two_resistors {a b x y r t : ℚ} (hr : 0 < r) (ht : 0 < t)
    (ha : a ≤ x) (hxy : x ≤ y) (hb : y ≤ b) :
    RealizableWith 2 a b (r+t) (r*x+t*y) (r*x^2+t*y^2) := by
  have h := realize_profile (a := a) (b := b) (n := 2) (by decide)
    ![r,t] ![x,y] (by intro i; fin_cases i; exact hr; exact ht) (by
      intro k
      fin_cases k
      · exact ha
      · exact hxy
      · exact hb)
  simpa [Fin.sum_univ_two] using h

/-- Exact range criterion. It quantifies over possible finite steady replays. For a fixed
supplied circuit, `Path.heat` still has to be evaluated on its own replay. -/
theorem bounds_iff_realizable {a b R D H : ℚ} :
    Bounds a b R D H ↔ ∃ n ≤ 2, RealizableWith n a b R D H := by
  constructor
  · intro range
    have hR := range.1
    let m := D/R
    have hm : R*m = D := by dsimp [m]; field_simp
    rw [← hm] at range ⊢
    obtain ⟨ha, hb, hl, hu⟩ := (bounds_iff_mean hR).mp range
    rcases hl.eq_or_lt with bottom | strict
    · exact ⟨1, by decide, bottom ▸ one_resistor hR ha hb⟩
    · have ham : a < m := lt_of_le_of_ne ha (by
        intro eq
        rw [eq] at hu
        nlinarith only [hu, strict])
      have hden : 0 < R*(m-a) := mul_pos hR (sub_pos.mpr ham)
      let y := (H-R*a*m)/(R*(m-a))
      have hmy : m < y := (lt_div_iff₀ hden).mpr (by nlinarith only [strict])
      have hyb : y ≤ b := (div_le_iff₀ hden).mpr (by nlinarith only [hu])
      have hay := ham.trans hmy
      have hy : y*(R*(m-a)) = H-R*a*m := div_mul_cancel₀ _ hden.ne'
      let t := R*(m-a)/(y-a)
      have ht : t*(y-a) = R*(m-a) := div_mul_cancel₀ _ (sub_pos.mpr hay).ne'
      have htp : 0 < t := div_pos hden (sub_pos.mpr hay)
      have htr : t < R := (div_lt_iff₀ (sub_pos.mpr hay)).mpr (by
        nlinarith only [mul_pos hR (sub_pos.mpr hmy)])
      have built := two_resistors (sub_pos.mpr htr) htp (le_refl a) hay.le hyb
      have voltage : (R-t)*a+t*y = R*m := by nlinarith only [ht]
      have energy : (R-t)*a^2+t*y^2 = H := calc
        _ = R*a^2 + (t*(y-a))*(y+a) := by ring
        _ = H := by rw [ht]; nlinarith only [hy]
      rw [sub_add_cancel, voltage, energy] at built
      exact ⟨2, by decide, built⟩
  · rintro ⟨_, _, _, _, _, observed⟩
    exact observed.bounds

end Max.CollapsingLayerHeat

import Navier.Stokes3Analytic.DecayCentre
import Navier.Stokes3Analytic.DefectAnchorsSound
import Navier.Stokes3Analytic.SchurSparse
import Navier.Stokes3Analytic.TubeRecords
import Navier.Stokes3Analytic.AnchorRecord0
import Navier.Stokes3Analytic.AnchorRecord13
import Navier.Stokes3Analytic.AnchorRecord26
import Navier.Stokes3Analytic.AnchorRecord41
import Navier.Stokes3Analytic.AnchorRecord61
import Navier.Stokes3Analytic.AnchorRecord94
import Navier.Stokes3Analytic.AnchorRecord146
import Navier.Stokes3Analytic.AnchorRecord243
import Navier.Stokes3Analytic.AnchorRecord800

/-! Coercivity along the recorded curve from the decay anchors.

`sineRows_eq_control : centreOk R b S.rows = true -> sineRows S.l S.v = control b 0`: the Schur
rows are a permutation of `centreRows R b` (`List.Nodup.subperm`, `Subperm.perm_of_length_le`),
the sine field is the sum of the row fields over either list, the zero rows contribute nothing
(`sum_filterMap`), and the row field of `(l, 2 (2^e/d) m)` at `±l` is the sine field of the
record row (`rowFields_eq`). `anchor_coercive`: `S.ν = 1/20`, the native verdicts `gatesOkFast`,
`sectorOkFast .cosine`, `.sine` and `centreOk` give `Coercive (1/20) L Λ_K (control b 0) S.α`
(`verifySparse_sound`, `verifySparse_eq_fast`). `coercive_of_records` composes these with
`coercive_curve_of_anchors`: an anchor list `ps` of pairs (anchor, Schur record) with
`checkAnchors` and every floor `S.α - A.delta/2 >= a` gives `Coercive (curve t) a` on every
cell. -/

namespace Navier.Stokes3Analytic.BernsteinDefect

open Finset Lattice Energy EnergyBasis SchurReplay SchurSparse TubeEnergy BRecord

/-- The field of one Schur row `(l, v)`: `v sin(kappa_l x)`. -/
noncomputable def rowField (x : Z3 × Q3) : Coeff :=
  single (SchurReplay.Z3.mode x.1) (rowAmp (-1 / 2) (SchurReplay.Q3.vec x.2)) +
    single (-SchurReplay.Z3.mode x.1) (rowAmp (1 / 2) (SchurReplay.Q3.vec x.2))

theorem sineRows_rows (S : SparseData) :
    sineRows S.toSchur.l S.toSchur.v = (S.rows.map rowField).sum := by
  rw [← Fin.sum_univ_fun_getElem]
  rfl

theorem sum_filterMap {α : Type*} (g : ℕ → Option α) (f : α → Coeff) (l : List ℕ) :
    ((l.filterMap g).map f).sum = (l.map fun r => (g r).elim 0 f).sum := by
  induction l with
  | nil => rfl
  | cons x l ih =>
    rcases h : g x with _ | y
    · simp [h, ih]
    · simp [h, ih]

theorem sum_list_range (f : ℕ → Coeff) (n : ℕ) :
    ((List.range n).map f).sum = ∑ r ∈ range n, f r := by
  induction n with
  | zero => rfl
  | succ n ih => rw [List.range_succ, List.map_append, List.sum_append, ih, sum_range_succ]; simp

theorem rowField_zero (l : Z3) : rowField (l, (0, 0, 0)) = 0 := by
  funext m
  have : Q3.vec ((0, 0, 0) : Q3) = 0 := by funext i; fin_cases i <;> rfl
  have z : vecC 0 = 0 := by ext i; simp [vecC]
  simp only [rowField, this, rowAmp, z, smul_zero]
  simp [single]

namespace BRecord

variable (B : BRecord)

/-- The Schur row of record row `r` of control `0` of cell `b`. -/
def crow (b r : ℕ) : Z3 × Q3 :=
  (B.row r, (2 * sigmaQ B.e B.d * B.mant b 0 r 0, 2 * sigmaQ B.e B.d * B.mant b 0 r 1,
    2 * sigmaQ B.e B.d * B.mant b 0 r 2))

theorem centreRows_sum (b : ℕ) :
    ((centreRows B b).map rowField).sum = ∑ r ∈ range B.R, rowField (B.crow b r) := by
  rw [centreRows, sum_filterMap, sum_list_range]
  refine sum_congr rfl fun r _ => ?_
  split_ifs with h
  · obtain ⟨h0, h1, h2⟩ := h
    simp only [Option.elim, crow, h0, h1, h2, Int.cast_zero, mul_zero]
    exact (rowField_zero _).symm
  · rfl

theorem sigma_cast : ((sigmaQ B.e B.d : ℚ) : ℂ) = ((B.sigma : ℝ) : ℂ) := by
  rw [← Complex.ofReal_ratCast, sigmaQ_cast]
  rfl

theorem crow_vec (b r : ℕ) (a : Fin 3) :
    (((B.crow b r).2.vec a : ℚ) : ℂ) = 2 * ((B.amp b 0 r a : ℝ) : ℂ) := by
  have hs := B.sigma_cast
  fin_cases a <;>
  · simp only [crow, SchurReplay.Q3.vec, amp]
    push_cast
    rw [hs]
    ring_nf

/-- The row fields of the record rows sum to the sine field of control `0` of cell `b`. -/
theorem rowFields_eq (b : ℕ) : ∑ r ∈ range B.R, rowField (B.crow b r) = B.control b 0 := by
  funext μ
  ext a
  rw [control, sfield_apply, sre, two_mul, sum_range_add]
  simp only [Finset.sum_apply, WithLp.ofLp_sum, rowField, Pi.add_apply, WithLp.ofLp_add, single,
    rowAmp]
  have hR : ∀ x ∈ range B.R, (B.sig x = B.row x ∧ B.sgn x = 1 ∧ B.base x = x) ∧
      (B.sig (B.R + x) = neg3 (B.row x) ∧ B.sgn (B.R + x) = -1 ∧ B.base (B.R + x) = x) := by
    intro x hx
    have := mem_range.1 hx
    simp [sig, sgn, base, this]
  rw [Complex.ofReal_add, Complex.ofReal_sum, Complex.ofReal_sum, mul_add, mul_sum, mul_sum,
    ← sum_add_distrib]
  refine sum_congr rfl fun x hx => ?_
  obtain ⟨⟨h1, h2, h3⟩, h4, h5, h6⟩ := hR x hx
  rw [h1, h2, h3, h4, h5, h6, toMode_neg3]
  have hv := B.crow_vec b x a
  have hm : SchurReplay.Z3.mode (B.crow b x).1 = toMode (B.row x) := rfl
  rw [hm]
  simp only [@eq_comm _ (toMode (B.row x)) μ, @eq_comm _ (-toMode (B.row x)) μ]
  split_ifs <;> simp [vecC, hv] <;> ring

end BRecord

/-- The Schur rows of a record are a permutation of the centre rows: the sine field is the anchor
centre `control b 0`. -/
theorem sineRows_eq_control {R : BRecord} {b : ℕ} {S : SparseData}
    (h : centreOk R b S.rows = true) : sineRows S.toSchur.l S.toSchur.v = R.control b 0 := by
  simp only [centreOk, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at h
  obtain ⟨⟨hnd, hlen⟩, hsub⟩ := h
  have hp : S.rows.Perm (centreRows R b) :=
    (hnd.subperm fun x hx => hsub x hx).perm_of_length_le hlen
  rw [sineRows_rows, (hp.map rowField).sum_eq, R.centreRows_sum, R.rowFields_eq]

/-- The native verdicts of one anchor record. -/
def anchorVerdict (R : BRecord) (b : ℕ) (S : SparseData) : Bool :=
  S.gatesOkFast && S.sectorOkFast .cosine && S.sectorOkFast .sine && centreOk R b S.rows

/-- Coercivity of an anchor centre from its record's native verdicts. -/
theorem anchor_coercive {R : BRecord} {b : ℕ} {S : SparseData} (hν : S.ν = 1 / 20)
    (h : anchorVerdict R b S = true) :
    Coercive (1 / 20) fixtureLengths fixtureLattice (R.control b 0) (S.α : ℝ) := by
  simp only [anchorVerdict, Bool.and_eq_true] at h
  obtain ⟨⟨⟨hg, hc⟩, hs⟩, hok⟩ := h
  have h := verifySparse_sound S (by rw [verifySparse_eq_fast, hg, hc, hs]; rfl)
  rw [hν, sineRows_eq_control hok] at h
  simpa using h

/-- Coercivity along the curve from anchor records: `checkAnchors`, the records' verdicts and
every floor at least `a` give `Coercive (curve t) a` on every cell. -/
theorem coercive_of_records {a : ℝ} {R : BRecord} {F : Frame} (hF : buildFrame R = some F)
    (h_defect : checkAll F = true) {ps : List (Anchor × SparseData)}
    (h_anchors : checkAnchors F (ps.map Prod.fst) = true)
    (hν : ∀ p ∈ ps, p.2.ν = 1 / 20) (h_records : ∀ p ∈ ps, anchorVerdict R p.1.boundary p.2 = true)
    (floor : ∀ p ∈ ps, a ≤ (p.2.α : ℝ) - p.1.delta / 2) :
    ∀ c < R.cells, ∀ t ∈ Set.Icc (R.τ c) (R.τ (c + 1)),
      Coercive (1 / 20) fixtureLengths fixtureLattice (R.curve t) a := by
  classical
  let P : Anchor → ℝ → Prop := fun A α =>
    Coercive (1 / 20) fixtureLengths fixtureLattice (R.control A.boundary 0) α ∧
      a ≤ α - (A.delta : ℝ) / 2
  have hP : ∀ A ∈ ps.map Prod.fst, ∃ α, P A α := fun A hA => by
    obtain ⟨p, hp, rfl⟩ := List.mem_map.1 hA
    exact ⟨p.2.α, anchor_coercive (hν p hp) (h_records p hp), floor p hp⟩
  let lev : Anchor → ℝ := fun A => if h : ∃ α, P A α then h.choose else 0
  have hlev : ∀ A ∈ ps.map Prod.fst, P A (lev A) := fun A hA => by
    have h := hP A hA
    simp only [lev, dif_pos h]
    exact h.choose_spec
  intro c hc t ht
  obtain ⟨A, hA, -, -, hco⟩ := coercive_of_anchors hF h_defect h_anchors
    (fun A hA => (hlev A hA).1) c hc
  exact (hco t ht).mono (hlev A hA).2

/-- The decay anchors of the support-32 reference (`docs/periodic-terminal-decay.adoc`): boundary,
cells, `delta = transfer + 10^-18` with the exact `transfer` of `decay.rs` (Lean's bound exceeds it
by about `10^-21` relative, from `piHi`), and the anchor's Schur record. -/
def decayAnchors : List (Anchor × SparseData) := [
  (⟨0, 0, 7, 7746491072703360432092046720615751/41538374868278621028243970633760768 + 1 / 10 ^ 18⟩, Decay.anchor0Data),
  (⟨13, 7, 20, 898124840587755995848494478709938369/5316911983139663491615228241121378304 + 1 / 10 ^ 18⟩, Decay.anchor13Data),
  (⟨26, 20, 34, 217509024755541838031837421998921763/1329227995784915872903807060280344576 + 1 / 10 ^ 18⟩, Decay.anchor26Data),
  (⟨41, 34, 51, 425654047150908781327903981530993625/2658455991569831745807614120560689152 + 1 / 10 ^ 18⟩, Decay.anchor41Data),
  (⟨61, 51, 77, 114154956361821122910007715270299627/664613997892457936451903530140172288 + 1 / 10 ^ 18⟩, Decay.anchor61Data),
  (⟨94, 77, 120, 925151630265494964581787655288677973/5316911983139663491615228241121378304 + 1 / 10 ^ 18⟩, Decay.anchor94Data),
  (⟨146, 120, 189, 981162908830940542993478706959047851/5316911983139663491615228241121378304 + 1 / 10 ^ 18⟩, Decay.anchor146Data),
  (⟨243, 189, 584, 1041993079730816793188805577719057565/5316911983139663491615228241121378304 + 1 / 10 ^ 18⟩, Decay.anchor243Data),
  (⟨800, 584, 800, 1284321046219892791989669360771672093/170141183460469231731687303715884105728 + 1 / 10 ^ 18⟩, Decay.anchor800Data)]

/-- The scalars of the records: `ν = 1/20` and every floor `α - delta/2` at least `1/4`. -/
theorem decay_scalars : decayAnchors.all (fun p => decide (p.2.ν = 1 / 20) &&
    decide (1 / 4 ≤ p.2.α - p.1.delta / 2)) = true := by decide +kernel

/-- The native verdicts of every anchor record against the Bernstein record. -/
def decayVerdicts (R : BRecord) : Bool :=
  decayAnchors.all fun p => anchorVerdict R p.1.boundary p.2

/-- Coercivity at `1/4` on every cell of the recorded curve from the native checks. -/
theorem coercive_curve {R : BRecord} {F : Frame} (hF : buildFrame R = some F)
    (h_defect : checkAll F = true)
    (h_anchors : checkAnchors F (decayAnchors.map Prod.fst) = true)
    (h_decay : decayVerdicts R = true) :
    ∀ c < R.cells, ∀ t ∈ Set.Icc (R.τ c) (R.τ (c + 1)),
      Coercive (1 / 20) fixtureLengths fixtureLattice (R.curve t) (1 / 4) := by
  have hs := decay_scalars
  simp only [List.all_eq_true, Bool.and_eq_true, decide_eq_true_eq] at hs
  simp only [decayVerdicts, List.all_eq_true] at h_decay
  refine coercive_of_records hF h_defect h_anchors (fun p hp => (hs p hp).1) h_decay
    fun p hp => ?_
  have h := (hs p hp).2
  have : ((1 / 4 : ℚ) : ℝ) ≤ ((p.2.α - p.1.delta / 2 : ℚ) : ℝ) := by exact_mod_cast h
  push_cast at this
  exact this

end Navier.Stokes3Analytic.BernsteinDefect

namespace Navier.Stokes3Analytic.TubeRecords

open Set Bilinear Energy EnergyIdentity Mild Local Gluing Lattice TailBarrier TubeEnergy
  TubeBarrier BernsteinDefect BRecord

/-- `tube_of_records_production` with the per-cell coercivity discharged by the decay anchors:
`Λ = Λ_K`, `α c = 1/4`. -/
theorem tube_of_decay {ρ M d₀ : ℝ} {u0 g0 : Coeff} {u : ℝ → Coeff} {D : ℕ → ℝ}
    {W : ℕ → ℝ → ℝ} {R : BRecord} {F : Frame}
    (hF : buildFrame R = some F) (h_defect : checkAll F = true)
    (h_bounds : checkBounds F (11 / 10) (176 / 5) = true)
    (h_anchors : checkAnchors F (decayAnchors.map Prod.fst) = true)
    (h_decay : decayVerdicts R = true)
    (h_datum : g0 = viscous (1 / 20) fixtureLengths (R.control 0 0)) (lt : 1 / 50 < ρ)
    (sol : Solves (1 / 20) ρ fixtureLengths M u0 (fun _ => g0) R.span u)
    (support : Supported fixtureLattice u0) (gsupport : Supported fixtureLattice g0)
    (vsupport : ∀ r ∈ Icc 0 R.span, Supported fixtureLattice (R.curve r))
    (hNv : ∀ r < R.R, ‖kappa fixtureLengths (toMode (R.row r))‖ ≤ 32)
    (energyStart : Real.sqrt (energy (u (R.τ 0) - R.curve (R.τ 0))) ≤ D 0)
    (step : ∀ c < R.cells, envelope R (fun _ => 1 / 4) D c (R.τ (c + 1)) ≤ D (c + 1))
    (cW : ∀ c < R.cells, ContinuousOn (W c) (Icc (R.τ c) (R.τ (c + 1))))
    (upper : ∀ c < R.cells, UpperSlope (W c) (fun x =>
      -(1 / 20 * 68 ^ 2 - 11 / 10 * 68 - 176 / 5) * W c x +
        ((11 / 10 * 68 + 176 / 5) * (lowConst (1 / 50) fixtureLengths fixtureLattice 68 *
          envelope R (fun _ => 1 / 4) D c x) + 68 * (7 / 500) ^ 2)) (R.τ c) (R.τ (c + 1)))
    (start : normRho (1 / 50) fixtureLengths
      (highPart fixtureLengths 68 (u (R.τ 0) - R.curve (R.τ 0))) ≤ d₀)
    (init : d₀ ≤ W 0 (R.τ 0))
    (jump : ∀ c, c + 1 < R.cells → W c (R.τ (c + 1)) ≤ W (c + 1) (R.τ (c + 1)))
    (guard : ∀ c < R.cells, ∀ t ∈ Icc (R.τ c) (R.τ (c + 1)),
      lowConst (1 / 50) fixtureLengths fixtureLattice 68 * envelope R (fun _ => 1 / 4) D c t +
        W c t < 7 / 500) :
    ∀ c < R.cells, ∀ t ∈ Icc (R.τ c) (R.τ (c + 1)),
      normRho (1 / 50) fixtureLengths (u t - R.curve t) < 7 / 500 ∧
        normRho (1 / 50) fixtureLengths (highPart fixtureLengths 68 (u t - R.curve t)) ≤ W c t :=
  tube_of_records_production hF h_defect h_bounds h_datum lt sol support gsupport vsupport hNv
    (coercive_curve hF h_defect h_anchors h_decay) (fun _ _ => by norm_num) energyStart step cW
    upper start init jump guard

end Navier.Stokes3Analytic.TubeRecords

/-! ### Axiom guards -/

/-- info: 'Navier.Stokes3Analytic.BernsteinDefect.BRecord.rowFields_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Stokes3Analytic.BernsteinDefect.BRecord.rowFields_eq

/-- info: 'Navier.Stokes3Analytic.BernsteinDefect.sineRows_eq_control' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Stokes3Analytic.BernsteinDefect.sineRows_eq_control

/-- info: 'Navier.Stokes3Analytic.BernsteinDefect.anchor_coercive' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Stokes3Analytic.BernsteinDefect.anchor_coercive

/-- info: 'Navier.Stokes3Analytic.BernsteinDefect.coercive_of_records' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Stokes3Analytic.BernsteinDefect.coercive_of_records

/-- info: 'Navier.Stokes3Analytic.BernsteinDefect.decay_scalars' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Stokes3Analytic.BernsteinDefect.decay_scalars

/-- info: 'Navier.Stokes3Analytic.BernsteinDefect.coercive_curve' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Stokes3Analytic.BernsteinDefect.coercive_curve

/-- info: 'Navier.Stokes3Analytic.TubeRecords.tube_of_decay' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Stokes3Analytic.TubeRecords.tube_of_decay

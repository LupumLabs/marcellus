import Max.Remeshing.RemeshingPhaseCertificate
import Max.Remeshing.RemeshingWhitneyControls

/-! Legal histories on the two exact Whitney coefficient spaces. -/

namespace Max.RemeshingWhitneyCertificate

open Matrix
open RecurrentStepCertificate (Path)
open RemeshingPhaseCertificate
open RemeshingWhitneyControls

set_option autoImplicit false

inductive Mesh where
  | coarse
  | fine

abbrev dimension : Mesh → ℕ
  | .coarse => 4
  | .fine => 7

abbrev State (v : Mesh) := Fin (dimension v) → ℝ

inductive Edge : Mesh → Mesh → Type
  | coarseDwell : Edge .coarse .coarse
  | refine : Edge .coarse .fine
  | fineDwell : Edge .fine .fine
  | coarsen : Edge .fine .coarse

/-- A changing edge runs the source kernel before the selected rectangular transfer. -/
noncomputable def action (τ : ℚ) : ∀ v w, Edge v w → State v →ₗ[ℝ] State w
  | _, _, .coarseDwell => (realMat (coarseStep τ)).toLin'
  | _, _, .refine => (realMat (refineTransfer * coarseStep τ)).toLin'
  | _, _, .fineDwell => (realMat (fineStep τ)).toLin'
  | _, _, .coarsen => (realMat (coarsenTransfer * fineStep τ)).toLin'

noncomputable def physical : (v : Mesh) → State v → ℝ
  | .coarse => squaredEnergy (realMat coarseH)
  | .fine => squaredEnergy (realMat fineH)

noncomputable def phase (τ : ℚ) : (v : Mesh) → State v → ℝ
  | .coarse => squaredEnergy (realMat (coarseQ τ))
  | .fine => squaredEnergy (realMat (fineQ τ))

noncomputable def lowerComparison : Mesh → ℝ
  | .coarse => 16 / 25
  | .fine => 7 / 25

/-- The safe transfers on the same mesh pair and step as the growing return. -/
theorem safe_at_one_fifth :
    Certificate (action (1 / 5)) physical (phase (1 / 5)) lowerComparison (fun _ => 1) := by
  refine ⟨?_, fun _ => zero_lt_one, ?_, ?_, ?_⟩
  · intro v
    cases v <;> norm_num [lowerComparison]
  · intro v x
    cases v with
    | coarse => exact (coarse_fifth_bounds x).1
    | fine => exact (fine_fifth_bounds x).1
  · intro v x
    rw [one_mul]
    cases v with
    | coarse => exact (coarse_fifth_bounds x).2
    | fine => exact (fine_fifth_bounds x).2
  · intro v w e x
    cases e with
    | coarseDwell => exact (coarse_fifth_dwell x).le
    | refine => exact (safe_fifth_refine x).le
    | fineDwell => exact (fine_fifth_dwell x).le
    | coarsen => exact safe_fifth_coarsen x

/-- The two endpoint bounds hold for all paths, including suffixes starting fine. -/
theorem safe_physical_gain {v w : Mesh} (p : Path Edge v w) (x : State v) :
    physical w (propagate (action (1 / 5)) p x) ≤ (1 / lowerComparison w) * physical v x :=
  safe_at_one_fifth.physical_propagate_le p x

noncomputable def unstableAction : ∀ v w, Edge v w → State v →ₗ[ℝ] State w
  | _, _, .coarseDwell => action (1 / 5) _ _ .coarseDwell
  | _, _, .refine => (realMat unstableForwardEdge).toLin'
  | _, _, .fineDwell => action (1 / 5) _ _ .fineDwell
  | _, _, .coarsen => (realMat unstableBackwardEdge).toLin'

def alternatingPath : ℕ → Path Edge .coarse .coarse
  | 0 => .nil
  | n + 1 => ((alternatingPath n).snoc .refine).snoc .coarsen

theorem alternatingPath_propagates (n : ℕ) :
    propagate unstableAction (alternatingPath n) (realVec unstableInitial) =
      realVec (unstableCoarseOrbit n) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [alternatingPath, propagate_snoc, ih, unstableAction, Matrix.toLin'_apply]
    rw [← (unstable_real_orbit_edges n).1, ← (unstable_real_orbit_edges n).2]

/-- The growing legal return refutes any phase certificate on this physical metric. -/
theorem unstable_no_certificate (P : (v : Mesh) → State v → ℝ) (alpha beta : Mesh → ℝ) :
    ¬ Certificate unstableAction physical P alpha beta := by
  intro cert
  obtain ⟨n, exceeds⟩ := unstable_real_no_uniform_squared_gain (beta .coarse / alpha .coarse)
  have bound := cert.physical_propagate_le (alternatingPath n) (realVec unstableInitial)
  rw [alternatingPath_propagates] at bound
  exact (not_lt_of_ge bound) exceeds

/-- Changing one destination face orientation requires rebinding the transfer. -/
theorem stale_face_orientation (badCurl : Mat 2 5)
    (flip : badCurl = diagonal (![-1, 1] : Fin 2 → ℚ) * fineCurl) :
    badCurl * unstableRefineE - unstableRefineB * coarseCurl = !![-1, 1, -1; 0, 0, 0] ∧
      badCurl * unstableRefineE ≠ unstableRefineB * coarseCurl := by
  subst badCurl
  decide +kernel

private def refineThenDwell : Path Edge .coarse .fine :=
  (Path.nil.snoc Edge.refine).snoc Edge.fineDwell

private def fineArrival (d : State .fine) : ArrivalDefect State refineThenDwell :=
  snocDefect (e := Edge.fineDwell) (snocDefect (e := Edge.refine) (fun i => i.elim0) d) 0

private theorem fineArrival_evolves (τ : ℚ) (d : State .fine) :
    evolve (action τ) refineThenDwell (fineArrival d) 0 = action τ .fine .fine .fineDwell d := by
  simp [refineThenDwell, fineArrival, evolve]

private def fineMagnetic : Fin 7 → ℚ := ![0, 0, 0, 0, 0, 1, -1]

/-- A fine error on a coarse-starting path can exceed the coarse arrival comparison. -/
theorem fine_arrival_squared_gain :
    let d : State .fine := realVec fineMagnetic
    let out := physical .fine (evolve (action (1 / 5)) refineThenDwell (fineArrival d) 0)
    out = (1921 / 625 : ℝ) * physical .fine d ∧
      (1 / lowerComparison .coarse) * physical .fine d < out := by
  dsimp only
  rw [fineArrival_evolves]
  simp only [action, Matrix.toLin'_apply, realMat_mulVec, physical, squaredEnergy_realVec]
  have start : squaredEnergy fineH fineMagnetic = 8 := by decide +kernel
  have finish : squaredEnergy fineH (fineStep (1 / 5) *ᵥ fineMagnetic) = 15368 / 625 := by
    decide +kernel
  rw [start, finish]
  norm_num [lowerComparison]

end Max.RemeshingWhitneyCertificate

/-- info: 'Max.RemeshingWhitneyCertificate.safe_physical_gain' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.RemeshingWhitneyCertificate.safe_physical_gain

/-- info: 'Max.RemeshingWhitneyCertificate.unstable_no_certificate' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.RemeshingWhitneyCertificate.unstable_no_certificate

/-- info: 'Max.RemeshingWhitneyCertificate.fine_arrival_squared_gain' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.RemeshingWhitneyCertificate.fine_arrival_squared_gain

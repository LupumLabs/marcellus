import Navier.HangingFaceFluxSource.RT0Repair.Link

/-! Source replay of the witnessed rows on the cell-centre field from
`tests/cartesian/rt0_repair.rs`. Each accepted row specifies the whole certificate. -/

open Aeneas Aeneas.Std Result
open NavierRt0RepairSource
open Navier.HangingFaceFlux.RepairContract.RectangularSweep

namespace Navier.HangingFaceFluxSource.RT0Repair.Replay

def faces (west east south north : I32) : leaf.Rt0Faces := ⟨west, east, south, north⟩

def zeroFaces : leaf.Rt0Faces := faces 0#i32 0#i32 0#i32 0#i32

def zeroPatch : leaf.Rt0Patch := ⟨zeroFaces, zeroFaces, zeroFaces, zeroFaces, zeroFaces⟩

def zeroData : leaf.Rt0PatchData :=
  ⟨0#i32, 0#i32, 0#i32, 0#i32, 0#i32, 0#i32, 0#i32, 0#i32, 0#i32, 0#i32, 0#i32, 0#i32, 0#i32,
    0#i32⟩

/-- Cell centres `(y_c, x_c)` in face words. -/
def cellCentres : leaf.Rt0Patch :=
  ⟨faces 32768#i32 32768#i32 32768#i32 32768#i32, faces 16384#i32 16384#i32 81920#i32 81920#i32,
    faces 16384#i32 16384#i32 114688#i32 114688#i32,
    faces 49152#i32 49152#i32 114688#i32 114688#i32,
    faces 49152#i32 49152#i32 81920#i32 81920#i32⟩

def row (a b c d e : I32) : Array I32 5#usize := ⟨[a, b, c, d, e], rfl⟩

def constantRow (x : I32) : Array I32 5#usize := row x x x x x

/-- The frozen witness at amplitude `40960 / 65536`, constant in y. -/
def frozen : leaf.Rt0WeakWitness :=
  ⟨⟨[constantRow 0#i32, constantRow 5120#i32, constantRow 20480#i32, constantRow 30720#i32,
    constantRow 40960#i32, constantRow 48640#i32, constantRow 51200#i32], rfl⟩⟩

/-- The rounded optimal biquadratic witness for the cell-centre field. -/
def optimal : leaf.Rt0WeakWitness :=
  ⟨⟨[row (-142514)#i32 (-133286)#i32 (-124654)#i32 (-116022)#i32 (-106795)#i32,
    row (-126138)#i32 (-117766)#i32 (-108270)#i32 (-98774)#i32 (-90402)#i32,
    row (-118756)#i32 (-104900)#i32 (-91886)#i32 (-78872)#i32 (-65016)#i32,
    row (-122005)#i32 (-102325)#i32 (-83694)#i32 (-65063)#i32 (-45384)#i32,
    row (-122654)#i32 (-98867)#i32 (-75502)#i32 (-52137)#i32 (-28351)#i32,
    row (-122434)#i32 (-94482)#i32 (-67310)#i32 (-40139)#i32 (-12187)#i32,
    row (-118236)#i32 (-90121)#i32 (-59118)#i32 (-28115)#i32 0#i32], rfl⟩⟩

def request (factor : U16) (witness : leaf.Rt0WeakWitness) : leaf.Rt0RepairRequest :=
  ⟨zeroData, cellCentres, zeroPatch, .Witnessed factor witness⟩

private theorem admitted : AdmitsWords zeroData zeroPatch := by
  constructor <;> decide

private theorem certified (r : leaf.Rt0RepairRequest) (m : U128)
    (admits : AdmitsWords r.data r.candidate) (passes : BudgetPasses r)
    (mismatch : mismatchNumerator r.target r.candidate = m.val) :
    leaf.verify_rt0_repair r = ok (.Ok ⟨r, m⟩) := by
  obtain ⟨result, returned, spec⟩ := WP.spec_imp_exists (verify_spec r)
  rw [returned]
  cases result with
  | Ok cert =>
    obtain ⟨same, numerator, _, _⟩ := spec
    obtain ⟨request, numeratorWord⟩ := cert
    simp only at same numerator
    subst same
    have hm : numeratorWord = m :=
      (UScalar.eq_equiv numeratorWord m).mpr (by exact_mod_cast numerator.trans mismatch)
    rw [hm]
  | Err reason =>
    obtain ⟨cert, accepted⟩ := (verify_accepts_iff r).mpr ⟨admits, passes⟩
    rw [returned] at accepted
    cases accepted

/-- The frozen witness needs squared factor `8` on the cell-centre field. -/
theorem frozen_rows :
    leaf.verify_rt0_repair (request 725#u16 frozen) =
      ok (.Ok ⟨request 725#u16 frozen, 161061273600#u128⟩) ∧
    leaf.verify_rt0_repair (request 724#u16 frozen) =
      ok (.Err .InsufficientRelativeEvidence) := by
  refine ⟨certified _ _ admitted (by simp only [BudgetPasses, request]; decide) (by decide), ?_⟩
  exact (verify_refusal_iff _ _).mpr ⟨admitted, by simp only [request]; decide⟩

/-- The optimal submitted witness needs squared factor `(260/256)^2` on the same field. -/
theorem optimal_rows :
    leaf.verify_rt0_repair (request 260#u16 optimal) =
      ok (.Ok ⟨request 260#u16 optimal, 161061273600#u128⟩) ∧
    leaf.verify_rt0_repair (request 259#u16 optimal) =
      ok (.Err .InsufficientRelativeEvidence) := by
  refine ⟨certified _ _ admitted (by simp only [BudgetPasses, request]; decide) (by decide), ?_⟩
  exact (verify_refusal_iff _ _).mpr ⟨admitted, by simp only [request]; decide⟩

private theorem meets_of_accepted {r : leaf.Rt0RepairRequest} {cert : leaf.CertifiedRt0Repair}
    (accepted : leaf.verify_rt0_repair r = ok (.Ok cert)) : MeetsBudget r := by
  have spec := verify_physical_spec r
  rw [accepted, WP.spec_ok] at spec
  exact spec.2.2.2.2

/-- The accepted optimal row bounds the candidate against every weak-feasible field. -/
theorem optimal_physical (v : Broken Reflection.V)
    (feasible : RT0Weak.WeakFeasible (decodeData zeroData) v) :
    ‖patchField cellCentres - patchField zeroPatch‖ ≤
      (260 / 256 : ℝ) * ‖patchField cellCentres - v‖ := by
  have budget := meets_of_accepted optimal_rows.1
  have hf : decodeFactor 260#u16 = 260 / 256 := by
    norm_num [decodeFactor, leaf.RT0_FACTOR_SCALE]
  rw [MeetsBudget] at budget
  exact hf ▸ budget v feasible

end Navier.HangingFaceFluxSource.RT0Repair.Replay

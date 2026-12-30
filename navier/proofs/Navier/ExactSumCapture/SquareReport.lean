import Navier.ExactSumCapture.SquareSlab
import Navier.ExactSumCapture.ScaledTotal

/-! Canonical merge trees for the kinetic measurement. -/

namespace Navier.ExactSumCapture

open Aeneas Aeneas.Std Result WP NavierExactSumCapture

set_option autoImplicit false
set_option exponentiation.threshold 16384
noncomputable section

open Worker (Acc Good)

namespace Squares

inductive Schedule where
  | batch (xs : List U64)
  | merge (left right : Schedule)

namespace Schedule

def faces : Schedule → List U64
  | batch xs => xs
  | merge left right => left.faces ++ right.faces

def run : Schedule → Result Acc
  | batch xs => slab xs
  | merge left right => do
    let (w, xs) ← left.run
    let (v, ys) ← right.run
    kulisch.merge xs w ys v false

/-- No per-worker magnitude hypothesis. Every subtree fits by count,
including a slab of maximum finite inputs. -/
theorem exact_sum (p : Schedule) (hf : FiniteInputs p.faces) (count : p.faces.length < 2^64) :
    ∃ acc, p.run = ok acc ∧ Good acc ∧ stored acc.2 acc.1 = total p.faces := by
  induction p with
  | batch xs => exact slab_spec xs hf count
  | merge left right ihl ihr =>
    have fits := room _ hf count
    simp only [faces, List.length_append] at hf count
    obtain ⟨⟨w, xs⟩, lc, lv, le⟩ := ihl (fun x h => hf x (List.mem_append_left _ h)) (by omega)
    obtain ⟨⟨v, ys⟩, rc, rv, re⟩ := ihr (fun x h => hf x (List.mem_append_right _ h)) (by omega)
    obtain ⟨⟨u, zs⟩, merge, canonical, value⟩ := spec_imp_exists (merge_spec xs ys w v false lv rv)
    have eq : stored zs u = total (left.merge right).faces := by
      change stored xs w = _ at le
      change stored ys v = _ at re
      simpa [faces, total, direction, le, re] using value
    refine ⟨(u, zs), by simp! only [run, lc, rc, bind_tc_ok, merge],
      ⟨canonical, (guard_iff _ _ canonical).mpr ?_⟩, eq⟩
    rw [Fits, eq, ← Int.ofNat_lt, Int.natCast_natAbs, abs_of_nonneg (positive _), Nat.cast_pow]
    exact fits

theorem permutation (p q : Schedule) (hf : FiniteInputs p.faces)
    (count : p.faces.length < 2^64) (perm : p.faces.Perm q.faces) :
    ∃ acc, p.run = ok acc ∧ q.run = ok acc ∧ Good acc ∧
      Worker.amount acc / 2^4352 = normSq p.faces := by
  obtain ⟨⟨w, xs⟩, left, lv, le⟩ := p.exact_sum hf count
  obtain ⟨⟨v, ys⟩, right, rv, re⟩ :=
    q.exact_sum (fun x h => hf x (perm.mem_iff.mpr h)) (by rwa [← perm.length_eq])
  obtain ⟨rfl, rfl⟩ := canonical_unique lv.1 rv.1
    (le.trans ((perm.map integer).sum_eq.trans re.symm))
  refine ⟨(w, xs), left, right, lv, ?_⟩
  rw [Worker.amount, le, total_value _ hf]

/-- Scale only the completed global sum, for any scratch contents. -/
theorem report (p q : Schedule) (hf : FiniteInputs p.faces)
    (count : p.faces.length < 2^64) (perm : p.faces.Perm q.faces)
    (half volume : U64) (hh : Navier.SourceProofs.Word.exponent half < 2047)
    (hv : Navier.SourceProofs.Word.exponent volume < 2047) :
    Report.SameScaled p.run q.run half volume 1#u32 (normSq p.faces) := by
  obtain ⟨acc, left, right, good, eq⟩ := p.permutation q hf count perm
  exact Report.same_scaled left right good eq _ _ _ hh hv (by decide)

end Schedule
end Squares

/-- info: 'Navier.ExactSumCapture.Squares.Schedule.permutation' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Squares.Schedule.permutation

/-- info: 'Navier.ExactSumCapture.Squares.Schedule.report' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Squares.Schedule.report

end
end Navier.ExactSumCapture

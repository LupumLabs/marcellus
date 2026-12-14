import Navier.CompleteWorkWitness.Words

/-! Direct views of all24 original I64 words. No decoding, normalization or
reconstruction of a caller's test is used to establish its source meaning. -/
namespace Navier.CompleteWorkWitness.SourceInput
open Aeneas Aeneas.Std Result NavierCompleteWorkSource
open Navier.CompleteWork Navier.CompleteWork.Representation
set_option autoImplicit false
set_option maxHeartbeats 4000000
noncomputable section

abbrev SourceTest := free_surface.complete_work.paired_witness.LowerTestQ48
abbrev SourceMode := free_surface.complete_work.paired_witness.ModeTestQ48
abbrev SourceAffine := free_surface.complete_work.paired_witness.AffineQ48

def modeWords (test : SourceTest) (m : Fin 6) : SourceMode :=
  test.modes.val[m.val]'(by rw [test.modes.property]; exact m.isLt)

def affineView (value : SourceAffine) : TestPolynomial.AffineCoefficients :=
  ⟨value.constant.val,value.slope.val⟩

def view (test : SourceTest) : TestPolynomial.Test := fun m =>
  ⟨affineView (modeWords test m).transverse,affineView (modeWords test m).poloidal⟩

theorem modes_identity (test : SourceTest) : test.modes=Arrays.ofFn 6#usize (modeWords test) := by
  apply Subtype.ext
  apply List.ext_getElem
  · simp only [test.modes.property,Arrays.ofFn,List.length_ofFn]
  · intro index in_first in_second
    simp only [Arrays.ofFn,List.getElem_ofFn,modeWords]

theorem mode_index (test : SourceTest) (m : Fin 6) :
    Array.index_usize test.modes (ModeLeaves.wordOfFin 6#usize m)=ok (modeWords test m) := by
  rw [modes_identity test]
  have inside : (ModeLeaves.wordOfFin 6#usize m).val<(6#usize:Std.Usize).val := by
    rw [ModeLeaves.wordOfFin_val]
    exact m.isLt
  have same : (⟨(ModeLeaves.wordOfFin 6#usize m).val,inside⟩ : Fin 6)=m := by
    apply Fin.ext
    exact ModeLeaves.wordOfFin_val 6#usize m
  have called:=Arrays.index_ofFn 6#usize (modeWords test) (ModeLeaves.wordOfFin 6#usize m) inside
  rw (config:={transparency:=.default}) [same] at called
  exact called

theorem coefficient_exact (value : SourceAffine) (t : Fin 2) :
    free_surface.complete_work.paired_witness.test_coefficient value (ModeLeaves.wordOfFin 2#usize t)=
      ok (encodeSigned (TestPolynomial.affineCoefficient (affineView value) t.castSucc)) := by
  fin_cases t <;>
    simp [free_surface.complete_work.paired_witness.test_coefficient,TestPolynomial.affineCoefficient,
      affineView,ModeLeaves.wordOfFin,Words.signed_word_exact]

theorem view_bounded (test : SourceTest) (m : Fin 6) :
    ((view test m).transverse.constant).natAbs≤2^63 ∧
    ((view test m).transverse.slope).natAbs≤2^63 ∧
    ((view test m).poloidal.constant).natAbs≤2^63 ∧
    ((view test m).poloidal.slope).natAbs≤2^63 :=
  ⟨Words.word_natAbs_bound _,Words.word_natAbs_bound _,Words.word_natAbs_bound _,Words.word_natAbs_bound _⟩

theorem coefficient_bound (test : SourceTest) (m : Fin 6) (i j : Fin 3) (t : Fin 3) (d : Fin 5) :
    (TestPolynomial.polynomial (view test) m i j t d).natAbs<2^70 :=
  TestPolynomial.coefficient_bound (view test) (view_bounded test) m i j t d

end
end Navier.CompleteWorkWitness.SourceInput

import Max.Hypotheses.PolyMax.Scratch.Maxima.Duality.ModeQuadrants

/-! # Nonvacuity of the forced gradient quadrants

Both examples admit certificates. In the physical ratio variable the
two determinants each have three prescribed double roots and a residual
polynomial with nine strictly positive rational coefficients. The only
root checks are strict Schur pivot tests.
-/

namespace Max.Hypotheses.PolyMax.Scratch.Maxima.Duality.ModeExamples

open ModeQuadrants ModeCanonical ModeChord Angular Schur

set_option autoImplicit false
set_option maxHeartbeats 3000000
noncomputable section

private theorem all {W : Weights} (h : Pencil.Positive e (test e W)) :
    ∀ p q, p ≠ q → 0 ≤ kernel W p q := by
  have pos := (Pencil.nonnegative_iff (Ne.symm (by simp [e] : e ≠ (0 : Jet.V)))).mpr
    (show Pencil.Positive (e - 0) (test e W) by simpa using h)
  intro p q ne
  obtain ⟨a,b⟩ := ModeSlope.away (ModeSlope.off ne)
  exact (sign ne).mp (pos _ a b)

namespace West

def W : Weights := ⟨-1,3,
  2668813/310875,
  244/125,
  3033616/932625,
  8128141/875424,
  -7078475/3501696,
  122777243/42020352⟩

def S : Shift := ⟨1,
  -40428181/2487000,
  71669353/3316000,
  -18617467/1989600⟩

def rest (t : ℝ) :=
  27018646251696724517/147672146908800000 +
  679758327042833402239/590688587635200000 * t ^ 1 +
  5098241973313434473791/2362754350540800000 * t ^ 2 +
  59915926479275154736717/25990297855948800000 * t ^ 3 +
  128745708450634256041/35003768156160000 * t ^ 4 +
  1809609575156653314444629/831689531390361600000 * t ^ 5 +
  248946205016382157384313/166337906278072320000 * t ^ 6 +
  1368060023650121621027/1663379062780723200 * t ^ 7 +
  234972528890788905709/1663379062780723200 * t ^ 8

theorem factorization (t : ℝ) :
    det (block W S t) = ((t - 1) * (t - 4/5) * (t - 8/5)) ^ 2 * rest t := by
  norm_num [W,S,rest,det,block,num]
  ring

theorem positive : Pencil.Positive e (test e W) := by
  apply from_factor (S := S) (r := 4/5) (s := 8/5) (P := rest) (by simp [e])
  · norm_num [S]
  · norm_num [Good,pivot,W,S,block,num]
  · norm_num [Good,pivot,W,S,block,num]
  · norm_num [Good,pivot,W,S,block,num]
  · intro t ht
    unfold rest
    positivity
  exact factorization

theorem support : Pair (3/4) W := by
  refine ⟨?_,?_,?_,all positive⟩
  · intro h
    have := congrFun h 0
    norm_num [vector,W] at this
  · norm_num [kernel,left,right,chord,force,blockValue,W,r₀,r₁]
  norm_num [kernel,left,right,chord,force,blockValue,W,r₂,r₃]

end West

namespace East

def W : Weights := ⟨1,3,
  4997048490786465887/696100713885135000,
  3885/4394,
  612883489221610/417660428331081,
  226031872548285247/12825742784738400,
  -8226257456400509/3206435696184600,
  7380601870149269/2404826772138450⟩

def S : Shift := ⟨1,
  -28078541886662479/2141848350415800,
  1570297177552643/45765990393500,
  -184219863105690067/10709241752079000⟩

def rest (t : ℝ) :=
  475306523906969407760345891331459897394497851 /
    2683411940725683000592490910442467777600000 +
  17817957101236156859842001231557624390410058811471 /
    13578064420071955982998004006838886954656000000 * t ^ 1 +
  34758194610217572687195302207138039215837951015472663 /
    14341830543701003507041641732223574345855400000000 * t ^ 2 +
  195564312813077923365660113759994755912235838150035127 /
    57367322174804014028166566928894297383421600000000 * t ^ 3 +
  519458033008522102893173388121857704912657323119893 /
    58478412002858322148997519805192963693600000000 * t ^ 4 +
  100977260351703006302111272481795617500008383941190349 /
    28683661087402007014083283464447148691710800000000 * t ^ 5 +
  4460516529121257829471129089767551701852035367679087 /
    882574187304677138894870260444527652052640000000 * t ^ 6 +
  98923099302142549795622509390957825623001580641 /
    26519657070453039029292976575857201083312500 * t ^ 7 +
  1044647783668295566825157819038116546069163951 /
    1631978896643263940264183173898904682050000 * t ^ 8

theorem factorization (t : ℝ) :
    det (block W S t) = ((t - 1) * (t - 5/13) * (t - 8/5)) ^ 2 * rest t := by
  norm_num [W,S,rest,det,block,num]
  ring

theorem positive : Pencil.Positive e (test e W) := by
  apply from_factor (S := S) (r := 5/13) (s := 8/5) (P := rest) (by simp [e])
  · norm_num [S]
  · norm_num [Good,pivot,W,S,block,num]
  · norm_num [Good,pivot,W,S,block,num]
  · norm_num [Good,pivot,W,S,block,num]
  · intro t ht
    unfold rest
    positivity
  exact factorization

theorem support : Pair (12/5) W := by
  refine ⟨?_,?_,?_,all positive⟩
  · intro h
    have := congrFun h 0
    norm_num [vector,W] at this
  · norm_num [kernel,left,right,chord,force,blockValue,W,r₀,r₄]
  norm_num [kernel,left,right,chord,force,blockValue,W,r₂,r₃]

end East

end
end Max.Hypotheses.PolyMax.Scratch.Maxima.Duality.ModeExamples

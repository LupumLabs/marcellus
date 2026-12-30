import Max.Hypotheses.PolyMax.Offplane.Split.Triple
import Mathlib.Data.Nat.Sqrt

/-! # Three upper maxima from one upper positive site

The line through the two negative marks is the horizontal coordinate axis.
Only label 4 is strictly above it. Each of three disjoint upper disks contains
a strict regular maximum of the very same physical potential. There are nine
positive sites in total. These three maxima disprove the proposed upper
side bound. They do not contradict the bound by the total positive count.

The example came from a sixth-order flat extremum along a curved ridge.
The proof uses ordinary finite rational charges and rational bounds only.
It makes no assumption that the disk centres are exact critical points.
-/

namespace Max.Hypotheses.PolyMax.Offplane.Split.Eleven

open Offplane.Split Chart Derivatives DiskCheck Triple
open scoped RealInnerProductSpace

set_option autoImplicit false
set_option maxHeartbeats 20000000
set_option maxRecDepth 64000

def site : Fin 11 → Point :=
  ![(-1,0),
    (1,0),
    (-99999997947558304311214/10^23,0),
    (100000002052441695688786/10^23,0),
    (-1,2052441695688786/10^23),
    (5752713393550819/10^16,0),
    (6924988955355746/10^16,0),
    (7950730071935058/10^16,0),
    (9426419164724354/10^16,0),
    (-2052433500734638688917/10^16,0),
    (8194954147311083/10^16,-2052441695688786/10^10)]

def strength : Fin 11 → ℚ :=
  ![-22085000256106317632679053991304874428755556867766528604132760965/10^54,
    -199267941415240622584439495775832929629574588550651630956602/10^54,
    18793060527698528460740032275386670478249772276493572558490102933/10^54,
    19926793205430492720828957735722324910944796330289517298011/10^53,
    3291939079790005600440564852622891453852135996080206878609646253/10^54,
    7181112089941094/10^17,
    259832509384001784027970900362647061373750119498287/10^53,
    111893015380258030002372955332172783570692246328034/10^53,
    9027931003569181566955257289866787143614222560991694/10^54,
    2726068459372395516468892976624739976612426204791767404118798964548/10^54,
    472828237826350155587220280642037268695692773348189181187652129482/10^54]

def centre : Fin 3 → Point :=
  ![(819346180877456168655677056339691763701453075964808548/10^54,
      97548724398570298518128836289608780690957984288836634/10^54),
    (8194954147311083/10^16,
      9768963015041056/10^17),
    (81964474483731997197960292162586824004274285070700803/10^53,
      97830433891558916293239070887300432976240542273247321/10^54)]

def radius : ℚ := 1/10^30

def certificate (j : Fin 3) : Data 11 where
  x := centre j
  r := radius
  m := 1/10^14
  d i :=
    let d := squared (centre j) (site i)
    let k : ℕ := 10^70
    (Nat.sqrt (d.num.natAbs*k^2/d.den) : ℚ)/k
  t _ := 1/10^70

theorem checked : ∀ j, valid site strength (certificate j) := by
  unfold valid distances
  decide +kernel

theorem incidence : labels site strength 0 1 4 := by
  unfold labels
  decide +kernel

theorem boxes : separated certificate radius := by
  unfold separated
  decide +kernel

noncomputable section

def p := sites site
def q := charges strength

/-- A physical witness with ordinary finite sites. -/
theorem witness : Witness p q 0 1 4 normal e := soundness incidence boxes checked

/-- The proposed side inequality fails for coplanar point charges. -/
theorem counterexample :
    {i | 0 < q i ∧ 0 < ⟪e,p i - p 0⟫}.encard + 1 <
      {x | 0 < ⟪e,x - p 0⟫ ∧ Peak.Maximum p q normal 0 x}.encard :=
  witness.excess

end
end Max.Hypotheses.PolyMax.Offplane.Split.Eleven

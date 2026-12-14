import Max.Whitney.WhitneySharpReturn

/-! # Rational invariant polytopes for the two-run Whitney comparison

At anchors 0 and 14 each peripheral tail uses five rational matrices. The first
is fixed, two rays straddle the slowest moving eigendirection, the fourth adds
the middle mode and the fifth is the actual anchor power. Exact barycentric
rows certify forward invariance under the physical peripheral transfer. Every
endpoint factor is reconstructed and verified from the Gram data; discovery of
the rational rays or of a triangular factor need not be trusted.
-/

namespace Max.WhitneyTwoRunRationalData

open Matrix
open WhitneyFiniteReturnControls (Gram Coordinates G0 A01 A10 A03 A30 etaSq f)
open WhitneyReturnRuns (Peripheral Bridge)
open WhitneyReturnFanTransfer (transferMatrix)
open WhitneySharpReturn (sharpGain)
open FanBridgeGain (rowsOf ldlL ofL vecL)

set_option autoImplicit false
noncomputable section

def enter : Peripheral → Gram
  | .one => A10
  | .three => A30

def leave : Peripheral → Gram
  | .one => A01
  | .three => A03

def turn (p : Peripheral) : Gram := mulᵣ (enter p) (leave p)

def bridge (p : Peripheral) : Bridge → Gram
  | .throughCenter => mulᵣ (enter p.other) (leave p)
  | .direct => match p with
    | .one => (1 / 181890640260 : ℚ) • !![138671571276, -1061370576, -3528047040, 1400378448, -10584141120;
       46508161581, 159264504504, 5823823460, -45664182032, 17471470380;
       26576455392, 2446257168, 77316665964, -8345375832, 7603738020;
       -4316411043, -3561905592, -4290099100, 73092330976, -12870297300;
       689586642, 20053700928, -18200877764, 26872737944, 169743626580]
    | .three => (1 / 181890640260 : ℚ) • !![138671571276, 3528047040, 1061370576, 10584141120, -1400378448;
       -26576455392, 77316665964, 2446257168, 7603738020, -8345375832;
       -46508161581, 5823823460, 159264504504, 17471470380, -45664182032;
       -689586642, -18200877764, 20053700928, 169743626580, 26872737944;
       4316411043, -4290099100, -3561905592, -12870297300, 73092330976]

theorem direct_eq (p : Peripheral) :
    bridge p .direct = transferMatrix (.outer p.other) (.outer p) := by
  cases p <;> decide +kernel

private def fixed : Peripheral → Gram
  | .one => (1 / 80256 : ℚ) • !![63232, 68096, 17024, 68096, 51072;
       15808, 17024, 4256, 17024, 12768;
       9651, -38604, 47274, -38604, -98946;
       0, 0, 0, 0, 0;
       -3217, 12868, -15758, 12868, 32982]
  | .three => (1 / 80256 : ℚ) • !![63232, -17024, -68096, -51072, -68096;
       -9651, 47274, -38604, -98946, -38604;
       -15808, 4256, 17024, 12768, 17024;
       3217, -15758, 12868, 32982, 12868;
       0, 0, 0, 0, 0]

private def middle : Peripheral → Gram
  | .one => (1 / 8 : ℚ) • !![0, 0, 0, 0, 0;
       -1, 4, 0, -4, 0;
       0, 0, 0, 0, 0;
       1, -4, 0, 4, 0;
       0, 0, 0, 0, 0]
  | .three => (1 / 8 : ℚ) • !![0, 0, 0, 0, 0;
       0, 0, 0, 0, 0;
       1, 0, 4, 0, -4;
       0, 0, 0, 0, 0;
       -1, 0, -4, 0, 4]

def anchor (deep : Bool) : ℕ := if deep then 14 else 0

private def powR (M : Gram) : ℕ → Gram
  | 0 => 1
  | n + 1 => mulᵣ (powR M n) M

theorem powR_eq (M : Gram) (n : ℕ) : powR M n = M ^ n := by
  induction n <;> simp [powR, pow_succ, *]

/-- The rays have rational coefficients on the two-dimensional moving algebra.
The actual anchor power is kept as a distinct vertex with positive self-weight. -/
def tailVertex (p : Peripheral) (deep : Bool) (j : Fin 5) : Gram :=
  let Q := fixed p
  let B := middle p
  let J := 1 - Q - B
  let V := mulᵣ (turn p) J - (535127 / 1148430 : ℚ) • J
  let u : ℚ := if deep then 10500250079 / 100000000000000 else 1 / 2
  let v : ℚ := if deep then 10500250079 / 8017368150595 else 10000000000000 / 1603473630119
  let ε : ℚ := if deep then 10500250079 / 500000000000000000000 else 1 / 10000000
  let b : ℚ := if deep then 19228365058287378546514118578383965366469473809 / 514039297653972117775157581315057452100000000000000 else 1
  ![Q, Q + u • J + (v - ε) • V, Q + u • J + (v + ε) • V,
    Q + u • J + v • V + b • B, powR (turn p) (anchor deep)] j

/-- Row j presents the next image of tail vertex j. -/
def weights : Bool → Gram
  | false => !![1, 0, 0, 0, 0;
      4799157945163604479069290980791 / 10574038424780843356615500000000, 5267003735341277364318467128752494960651957 / 11303461185334087616028373772468163000000000, 2718725926286579528305792004138102781955871 / 33910383556002262848085121317404489000000000, 0, 0;
      1599719305992133856478603006403 / 3524679474926947785538500000000, 302079406182235207112289777317988579782681 / 3767820395111362538676124590822721000000000, 5267007521286073547278087422660426439348043 / 11303461185334087616028373772468163000000000, 0, 0;
      95983158631400060485051 / 211480768495616867132310, 749745452214947365667614907164244146 / 23680751183274913555579443053320801485, 2249260059978533742802656743767732438 / 71042253549824740666738329159962404455, 2023 / 4190, 0;
      1303072847370320579 / 2871075000000000000, 40714116729809540302417311326827 / 1285964926024564947050000000000000, 122145027641328620907251933980481 / 3857894778073694841150000000000000, 1016346746879093 / 10475000000000000, 9644757167353 / 25000000000000]
  | true => !![1, 0, 0, 0, 0;
      4799157945163604479069290980791 / 10574038424780843356615500000000, 5267003735341277364318467128752494960651957 / 11303461185334087616028373772468163000000000, 2718725926286579528305792004138102781955871 / 33910383556002262848085121317404489000000000, 0, 0;
      1599719305992133856478603006403 / 3524679474926947785538500000000, 302079406182235207112289777317988579782681 / 3767820395111362538676124590822721000000000, 5267007521286073547278087422660426439348043 / 11303461185334087616028373772468163000000000, 0, 0;
      95983158631400060485051 / 211480768495616867132310, 749745452214947365667614907164244146 / 23680751183274913555579443053320801485, 2249260059978533742802656743767732438 / 71042253549824740666738329159962404455, 2023 / 4190, 0;
      86345370442773372174631168264883709226426164220774998577425594191253217515090596429458994854213553 / 190245721827625874689615596713678583701664919296936818496895803934642499438365230550575000000000000, 29676352217957722863482748367863648584424648330453431628685458996981414761301677127546895007736071149882025954179 / 937329251782723041587250761122029385980527163810819611193885920434346829336424391274553389707459780550000000000000, 89030002683327608025039309786615882949121691556816885060425887892483516721963625747194549763252133940961277862537 / 2811987755348169124761752283366088157941581491432458833581657761303040488009273173823660169122379341650000000000000, 1016346746879093 / 10475000000000000, 9644757167353 / 25000000000000]

theorem weights_ok (deep : Bool) :
    (∀ i j, 0 ≤ weights deep i j) ∧ (∀ i, ∑ j, weights deep i j = 1) ∧
      0 < weights deep 4 4 := by
  cases deep <;> decide +kernel

theorem anchor_eq (p : Peripheral) (deep : Bool) :
    tailVertex p deep 4 = turn p ^ anchor deep := powR_eq _ _

set_option maxRecDepth 8192 in
set_option maxHeartbeats 12000000 in
theorem step_eq (p : Peripheral) (deep : Bool) (j : Fin 5) :
    turn p * tailVertex p deep j = ∑ i, weights deep j i • tailVertex p deep i := by
  cases p <;> cases deep <;> revert j <;> simp only [← mulᵣ_eq] <;> decide +kernel

/-- The first run has a longer prefix precisely when the fan-3 vertex is fixed. -/
def deepAt (j : Fin 5) : Bool := decide (j = 0)

abbrev FirstIndex (j : Fin 5) := Fin (anchor (deepAt j) + 5)

def firstVertex (j : Fin 5) (i : FirstIndex j) : Gram :=
  Fin.addCases (fun k => powR (turn .one) k.val) (tailVertex .one (deepAt j)) i

/-- Chronological order is enforced for both initial peripherals. -/
def product (p : Peripheral) (b : Bridge) (V1 V3 : Gram) : Gram :=
  let B := bridge p b
  let (init, final) := match p with | .one => (V1, V3) | .three => (V3, V1)
  mulᵣ (leave p.other) (mulᵣ final (mulᵣ B (mulᵣ init (enter p))))

def leaf (p : Peripheral) (b : Bridge) (j : Fin 5) (i : FirstIndex j) : Gram :=
  product p b (firstVertex j i) (tailVertex .three false j)

/-- The exact numerical loss and read used in the local comparison. -/
def slackMatrix (W : Gram) : Gram :=
  let D := G0 - mulᵣ (mulᵣ Wᵀ G0) W
  let d := mulVecᵣ (W - 1)ᵀ f
  (sharpGain * (187 / 4788 : ℚ)) • D - vecMulVec d d

def strictLeaf (j : Fin 5) (i : FirstIndex j) : Bool :=
  !(j == 0 && i.val == 12)

/-- A factor check over unbounded rationals. Zero pivots are accepted only on a
declared non-strict leaf, and the full symmetric factorization is still required. -/
def factorCheck (H : Gram) (strict : Bool) : Bool :=
  let pair := ldlL 5 (rowsOf H)
  let L := ofL pair.1
  let d := vecL pair.2
  decide (H = mulᵣ (mulᵣ L (diagonal d)) Lᵀ ∧
    (∀ i j, j < i → L j i = 0) ∧ (∀ i, L i i = 1) ∧
    (∀ i, 0 ≤ d i) ∧ (strict = true → ∀ i, 0 < d i) ∧
    (strict = false → d 4 = 0 ∧ ∀ i : Fin 4, 0 < d i.castSucc))

end

end Max.WhitneyTwoRunRationalData

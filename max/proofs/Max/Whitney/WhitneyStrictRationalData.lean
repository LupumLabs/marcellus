import Max.Whitney.WhitneyReturnContinuation
import Max.Whitney.WhitneyTwoRunRationalData

/-! # Exact rational gate checks continuation forms

The 20 forms are the signed upper triangles of the four-vertex record.
Replacing its spectral vertices with the five-vertex invariant rational hull
permits exact LDL replay of all gates with the same forms and reserve.
-/

namespace Max.WhitneyStrictRationalData

open Matrix
open WhitneyReturnRuns (Peripheral Bridge continuationLabel)
open WhitneyReturnContinuation (Manifest)
open WhitneyTwoRunRationalData (enter leave bridge tailVertex)
open WhitneyFiniteReturnControls (G0 G1 G3 etaSq f)
open RemeshingWhitneyControls (Mat realMat pullback)
open scoped Matrix

set_option autoImplicit false

def coefficient : ℚ := (23 / 20 : ℚ) * (187 / 4788 : ℚ)
def reserve : ℚ := (187 / 4788 : ℚ) / 2048

private def upperTriangles : Manifest → List (List ℤ)
  | .oneThree => [
      [22758138, 13019478, 12932104, 23842666, 21679585, 235131718, 73381894,
       20423207, 30152421, 67914940, 343165518, 23192412, 20382931, 42078591,
       171908569, 73535224, 68009440, 343504075, 167518654, 516087046, 4408297805],
      [18815012, -9898506, -133571, 10928436, -7921495, 59212560, 26763364,
       3202473, 14508933, 3639561, 17655306, 52498114, 26328824, 21005986,
       25323767, 137456849, 25612640, 53438206, 51050690, 26148850, 1236247786]]
  | .oneLong => [
      [24878541, 10636399, 10281082, 22584479, 11468758, 249689082, 58718770,
       5945108, 11659753, 25437836, 266965483, 11673408, 5883880, 3579684,
       84079246, 59469072, 25869791, 269540807, 58615331, 255549186, 4396008074],
      [19829309, -18273637, 4399491, 21212041, -6349239, 30353074, 29975367,
       -4185898, -32327016, -3848108, 882038, 37010567, 18727873, -7893476,
       -8833806, 87906977, 17588823, 382750, 35350968, -5395492, 1308356122],
      [23827393, -23306401, 15507326, 17034777, -28018682, 28331328, 108909741,
       1344443, -54879503, 40609622, 9373928, 36958656, 1546866, -6139106,
       -2130210, 95411333, 21129879, 5142295, 150178224, -2894975, 1252976115],
      [57207945, -58834377, 20614996, 71704748, -24367989, 35765394, 101260262,
       -12644997, -89630269, -2753028, -936859, 141653567, 71230581, -25515870,
       -18252266, 305122865, 52832117, 2740634, 125485316, -14176261, 1208038863],
      [74711452, -69500679, 59891417, 64297701, -84331819, 33703728, 342738682,
       -13976836, -172645819, 111088884, 17521651, 118751191, 7813683, -45247726,
       112944, 308398786, 53197881, 12535861, 441047939, 2634016, 1172336162],
      [151407486, -159241058, 88304390, 219977766, -67287834, 37638648, 286232724,
       -56150589, -240747306, -11808661, -480484, 427266971, 198958446, -120027417,
       -16886408, 911261562, 122250596, 2772827, 371438722, -12324678, 1144377595],
      [194828481, -166589332, 167402802, 166809694, -227694435, 38240309, 847713116,
       -47207260, -403701970, 259053442, 18169653, 335386620, 18741103, -115877933,
       677259, 799473941, 153060763, 14486798, 1246515510, 4223723, 1123871809],
      [269716077, -252869768, 166570308, 368477089, -155145437, 39638461, 535879100,
       -54935820, -198474259, -7732326, 2345562, 981590864, 397246738, -236022725,
       -12634524, 2057115670, 294046623, 8639787, 889703416, -8613529, 1106531775],
      [208764018, -84037483, 169384716, 160001423, -199069857, 29638798, 845585199,
       4845973, -111706165, 313280766, 19142749, 392331761, 29178331, 57097629,
       8866435, 823404327, 282155625, 19535907, 1769497638, 26578967, 1089547644]]
  | .three => [
      [10007949, -5233856, 3122538, 3880578, -8802658, 1883509, 10349475,
       1583295, -522690, 1525041, 9661684, 35383157, 12424830, -12044871,
       23180716, 46130098, 12754351, 29447580, 35552377, 22836113, 1228204898],
      [20180795, -5622457, 17868959, 5301465, -24566855, 16742142, 49474426,
       -658392, 4831430, 29254150, 21136784, 34724537, -484671, -20842650,
       10049691, 47596845, 27200900, 21868625, 121250113, 29540556, 1195253083],
      [29002768, -18389113, 17502981, 18027658, -25883347, 15534022, 44971544,
       9029907, 19585845, 12247883, 11943283, 141462379, 59872625, -34956932,
       17573986, 220848429, 48030868, 39988162, 121791909, 17498406, 1150474626],
      [64963951, -16737245, 63316999, 26986012, -73530783, 26406225, 186022521,
       1840532, 27268987, 119783182, 25683725, 131177719, 9321493, -28847241,
       7491994, 177018773, 94860459, 29521371, 490665546, 25607461, 1140906970],
      [89018403, -59217240, 58463552, 72237371, -85117108, 26355370, 133559297,
       -1150420, 21155364, 22903461, 796083, 448285447, 144846778, -110140758,
       -4990773, 629066369, 94970798, 14080618, 384637468, 430807, 1119056668],
      [173496109, -63405907, 164601119, 81393788, -213138947, 31550356, 509687884,
       -18156455, 10524282, 280099119, 13932089, 353579827, 20653658, -56678014,
       1152006, 493916374, 213463204, 19364834, 1391518191, 9550696, 1110539267],
      [215386227, -148688980, 124269525, 199216798, -189376884, 36306913, 380265614,
       16680643, 131908797, 57909858, 853958, 1030186653, 401479852, -162525597,
       -9039323, 1879383502, 304111288, 13846120, 943773964, -4799019, 1099953385],
      [292964194, -84593954, 231340650, 186822106, -292181337, 39884746, 1115687755,
       44656871, 88712996, 561552203, 16639481, 573321438, 81053182, 167831471,
       4273300, 1098887382, 511957748, 20695566, 2749088933, 14721074, 1091728808],
      [213201933, -131689935, 62992911, 187660617, -147043505, 43039515, 405022976,
       104559454, 302545228, 120057988, 19469403, 965613980, 567108219, 175234796,
       20414348, 2267102801, 541812669, 62849426, 953130360, 20865509, 1081262098]]

/-- The symmetric matrix is stored on the common 2⁻³⁰ grid. -/
def form (m : Manifest) (layer : ℕ) : Mat 6 6 :=
  of fun i j =>
    let row := min i.val j.val
    let col := max i.val j.val
    let k := row * (11 - row) / 2 + col
    (((upperTriangles m).getD layer []).getD k 0 : ℚ) / 2^30

def enterMatrix (p : Peripheral) (v : Fin 5) : Mat 6 5 :=
  let A := mulᵣ (tailVertex p false v) (enter p)
  of fun i j => Fin.lastCases (f j) (A · j) i

/-- Extend a run transfer by an identity action on the signed read. -/
def lift (A : Mat 5 5) : Mat 6 6 :=
  of fun i j => Fin.lastCases (Fin.lastCases 1 (fun _ => 0) j)
    (fun i => Fin.lastCases 0 (A i) j) i

def through (p : Peripheral) (b : Bridge) (v : Fin 5) : Mat 5 5 :=
  mulᵣ (tailVertex p.other false v) (bridge p b)

def exitMatrix (p : Peripheral) (b : Bridge) (v : Fin 5) : Mat 5 5 :=
  mulᵣ (leave p.other) (through p b v)

def initial : Mat 5 5 := (coefficient - reserve) • G0

def terminalMatrix : Mat 6 6 :=
  let top := coefficient • G0 + vecMulVec f f
  of fun i j => Fin.lastCases (Fin.lastCases 1 (-f ·) j)
    (fun i => Fin.lastCases (-f i) (top i) j) i

def gram : Peripheral → Mat 5 5
  | .one => G1
  | .three => G3

def pull {m n : ℕ} (A : Mat m n) (H : Mat m m) : Mat n n :=
  mulᵣ (mulᵣ Aᵀ H) A

theorem pull_eq {m n : ℕ} (A : Mat m n) (H : Mat m m) : pull A H = pullback A H := by
  simp only [pull, pullback, mulᵣ_eq]

private def factorPositive {n : ℕ} (H : Mat n n) : Bool :=
  let rows := List.ofFn fun i => List.ofFn fun j => H i j
  let factors := FanBridgeGain.ldlL n rows
  let U : Mat n n := of fun i j => (factors.1.getD j []).getD i 0
  let d : Fin n → ℚ := fun i => factors.2.getD i 0
  decide (H = pull U (diagonal d) ∧ (∀ i j, j < i → U i j = 0) ∧
    (∀ i, U i i = 1) ∧ ∀ i, 0 < d i)

private theorem factorPositive_sound {n : ℕ} {H : Mat n n} (h : factorPositive H = true) :
    (realMat H).PosDef := by
  dsimp only [factorPositive] at h
  obtain ⟨factor, lower, diag, pos⟩ := of_decide_eq_true h
  rw [pull_eq] at factor
  exact WhitneyWriteHaloControlsMatrix.realPosDef_of_unit_upper_factor factor lower diag pos

set_option maxRecDepth 16384 in
set_option maxHeartbeats 24000000 in
theorem entry_pos (m : Manifest) (v : Fin 5) :
    (realMat (initial - pull (enterMatrix m.start v) (form m 0))).PosDef := by
  apply factorPositive_sound
  cases m <;> revert v <;> decide +kernel

private def advanceCheck (m : Manifest) : Prop :=
  ∀ (j : Fin (m.layers - 1)) (direct : Bool) (v : Fin 5),
    let b := if direct then Bridge.direct else .throughCenter
    let p := continuationLabel m.start j.val
    factorPositive (form m j - pull (lift (through p b v)) (form m (j.val + 1))) = true

set_option maxRecDepth 20000 in
set_option maxHeartbeats 40000000 in
private theorem advanceChecks (m : Manifest) : advanceCheck m := by
  cases m <;> unfold advanceCheck <;> decide +kernel

theorem advance_pos (m : Manifest) (j : ℕ) (fits : j + 1 < m.layers)
    (b : Bridge) (v : Fin 5) :
    (realMat (form m j - pull (lift (through (continuationLabel m.start j) b v))
      (form m (j + 1)))).PosDef := by
  apply factorPositive_sound
  cases b
  · exact advanceChecks m ⟨j, by omega⟩ true v
  · exact advanceChecks m ⟨j, by omega⟩ false v

private def closeCheck (m : Manifest) : Prop :=
  ∀ (j : Fin m.layers) (direct : Bool) (v : Fin 5), m.accepts (j.val + 2) →
    let b := if direct then Bridge.direct else .throughCenter
    let p := continuationLabel m.start j.val
    factorPositive (form m j - pull (lift (exitMatrix p b v)) terminalMatrix) = true

set_option maxRecDepth 20000 in
set_option maxHeartbeats 40000000 in
private theorem closeChecks (m : Manifest) : closeCheck m := by
  cases m <;> unfold closeCheck Manifest.accepts <;> decide +kernel

theorem close_pos (m : Manifest) (j : ℕ) (fits : j < m.layers) (stop : m.accepts (j + 2))
    (b : Bridge) (v : Fin 5) :
    (realMat (form m j - pull (lift (exitMatrix (continuationLabel m.start j) b v))
      terminalMatrix)).PosDef := by
  apply factorPositive_sound
  cases b
  · exact closeChecks m ⟨j, fits⟩ true v stop
  · exact closeChecks m ⟨j, fits⟩ false v stop

set_option maxRecDepth 16384 in
set_option maxHeartbeats 24000000 in
theorem final_norm_pos (p : Peripheral) (b : Bridge) (v : Fin 5) :
    (realMat ((73^2 / 100^2 : ℚ) • gram p - pull (exitMatrix p b v) G0)).PosDef := by
  apply factorPositive_sound
  cases p <;> cases b <;> revert v <;> decide +kernel

end Max.WhitneyStrictRationalData

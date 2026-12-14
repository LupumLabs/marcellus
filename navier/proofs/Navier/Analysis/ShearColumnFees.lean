import Navier.Analysis.ShearColumnProposal

/-!
# Bounded reduction of the four time sums

Charge one extra unit to each signed cell before truncating to a natural.
Subtract the same offset in the final comparison. A lower saturation
can only increase the upper bound.
-/

namespace Navier.Shear.Nonlinear.Column.Galerkin.Band.TwoRoll.Replay

set_option autoImplicit false

def charge (x : Ball) := x.pos + x.rad + scale - x.neg

def fee (c : Corner) (i : ℕ) := charge (width * cell c i (word i) (word (i+1)))

def sum (f : ℕ → ℕ) : ℕ → ℕ
  | 0 => 0
  | n+1 => sum f n + f n

def chunk (c : Corner) (k : ℕ) := sum (fun i => fee c (64*k+i)) 64

def cost (c : Corner) :=
  charge (terminal (word cells)) + sum (chunk c) 16

set_option maxRecDepth 4096
set_option maxHeartbeats 16000000

private def Valid (f : ℕ → ℕ) (v : List ℕ) : ℕ → Prop
  | 0 => True
  | n+1 => Valid f v n ∧ f n = v[n]?.getD 0

private theorem agree (f : ℕ → ℕ) (base : ℕ) (v : List ℕ) {z : ℕ}
    (h : Valid f v 16)
    (last : base + sum (fun i => v[i]?.getD 0) 16 = z) :
    base + sum f 16 = z := by
  have sums (n : ℕ) (ok : Valid f v n) :
      sum f n = sum (fun i => v[i]?.getD 0) n := by
    induction n with
    | zero => rfl
    | succ n ih =>
      rw [Valid] at ok
      rw [sum, sum, ih ok.1, ok.2]
  exact (congrArg (base + ·) (sums 16 h)).trans last

-- Unfold cost before specializing c. On a closed corner, definitional
-- equality can otherwise evaluate the entire mesh a second time.
private theorem check (c : Corner) (v : List ℕ) {z : ℕ}
    (h : Valid (chunk c) v 16)
    (last : charge (terminal (word cells)) + sum (fun i => v[i]?.getD 0) 16 = z) :
    cost c = z := by
  rw [cost, agree (chunk c) _ v h last]

-- The intermediate equalities keep the kernel's working set to 64 cells.
theorem cost_ll : cost (vertex false false) = 1027269037946015 := by
  refine check (vertex false false)
    [63994709348832, 64004308198263, 64013201800324, 64021393279698,
      64028887622957, 64035689479403, 64041801851706, 64047225450435,
      64051957542808, 64055997643185, 64059350894688, 64062024230153,
      64064025019727, 64065379327300, 64066139530550, 64066406958736] ?_ (by decide +kernel)
  iterate 16 refine And.intro ?_ (by decide +kernel)
  exact True.intro

theorem cost_hl : cost (vertex true false) = 1027445456582305 := by
  refine check (vertex true false)
    [64017348324194, 64025049734822, 64032091079426, 64038479069519,
      64044224711853, 64049340410390, 64053839986654, 64057735628486,
      64061041969770, 64063776370465, 64065964001940, 64067634654864,
      64068817781593, 64069561744632, 64069939483604, 64070071862843] ?_ (by decide +kernel)
  iterate 16 refine And.intro ?_ (by decide +kernel)
  exact True.intro

theorem cost_lh : cost (vertex false true) = 1027210336322548 := by
  refine check (vertex false true)
    [63992754759366, 64002063546526, 64010654297200, 64018533019140,
      64025709267327, 64032193859282, 64037999147494, 64043136729640,
      64047621186053, 64051470361878, 64054709096343, 64057365947466,
      64059467781951, 64061052384435, 64062169392073, 64062895779124] ?_ (by decide +kernel)
  iterate 16 refine And.intro ?_ (by decide +kernel)
  exact True.intro

theorem cost_hh : cost (vertex true true) = 1027373010276719 := by
  refine check (vertex true true)
    [64015368728034, 64022725274542, 64029402555657, 64035409322528,
      64040759987527, 64045472678459, 64049568394375, 64053069820777,
      64056001547370, 64058395198373, 64060291731275, 64061736625796,
      64062775397306, 64063467703462, 64063887969270, 64064137574718] ?_ (by decide +kernel)
  iterate 16 refine And.intro ?_ (by decide +kernel)
  exact True.intro

end Navier.Shear.Nonlinear.Column.Galerkin.Band.TwoRoll.Replay

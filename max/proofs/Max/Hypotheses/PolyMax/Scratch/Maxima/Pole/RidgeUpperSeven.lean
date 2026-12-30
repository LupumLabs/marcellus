import Max.Hypotheses.PolyMax.Offplane.Split.Triple
import Max.Hypotheses.PolyMax.Scratch.Maxima.Pole.RidgeFar
import Mathlib.Data.Nat.Sqrt

/-! # A one-near violation on seven sites with no axial positives

A finite realization of the sixth-order construction uses a single displaced
positive at each mark, one distant positive and two positives near the segment.
Only label 2 is above. Labels 3 to 6 are strictly below. The three upper disks
all use the same physical data, giving three maxima with one upper source.

The search chose a curved displacement with second, third and fourth order
terms. Six gradient equations at the three observations and four central jet
conditions guided a nonlinear solve. Only the finite rational checks below
are needed for the result. No violation of the global bound M ≤ 5 is claimed.
-/

namespace Max.Hypotheses.PolyMax.Scratch.Maxima.Pole.RidgeUpperSeven

open Offplane.Split Chart Derivatives DiskCheck Triple RidgeFar
open scoped RealInnerProductSpace

set_option autoImplicit false
set_option maxHeartbeats 20000000
set_option maxRecDepth 64000

def site : Fin 7 → Point :=
  ![(-1,0),
    (1,0),
    (-999703500098258230566536270750328587/10^36,43839565858697654215574758473413/10^36),
    (1001634466028944212001250113535616134/10^36,-33021683208333599990439596205355/10^36),
    (-415937666599325656770473390773732653625/10^36,-63352002735860861042947818371227906789/10^36),
    (659/10^3,-1/10^4),
    (8015/10^4,-1/10^4)]

def strength : Fin 7 → ℚ :=
  ![-100049018511939466650034389199012348527/10^30,
    -100734180884025529040026402622764/10^30,
    100000000,
    100,
    861414652842823693948498438673735546857/10^30,
    1252893166794372967996095889953/10^30,
    65221727238059775094668321747/10^30]

def centre : Fin 3 → Point :=
  ![(81875015127299904895909314352/10^29,96984141392631338126445137977/10^30),
    (8194954147311083/10^16,9768963015041056/10^17),
    (82024306797350599012419381593/10^29,98392586159451137673506865035/10^30)]

def radius : ℚ := 1/10^18

def certificate (j : Fin 3) : Data 7 where
  x := centre j
  r := radius
  m := 1/10^8
  d i :=
    let d := squared (centre j) (site i)
    let k : ℕ := 10^43
    (Nat.sqrt (d.num.natAbs*k^2/d.den) : ℚ)/k
  t _ := 1/10^43

theorem checked : ∀ j, valid site strength (certificate j) := by
  unfold valid distances
  decide +kernel

theorem incidence : labels site strength 0 1 2 ∧
    (∀ j, j ≠ 0 → j ≠ 1 → j ≠ 2 → (site j).2 < 0) := by
  unfold labels
  decide +kernel

theorem boxes : separated certificate radius := by
  unfold separated
  decide +kernel

noncomputable section

def p := sites site
def q := charges strength

theorem witness : Witness p q 0 1 2 normal e := soundness incidence.1 boxes checked

theorem single : Single p q 0 1 2 normal e 0 := by
  have w := witness
  exact ⟨⟨w.unit,w.level,w.inj.ne w.distinct,w.tangent,w.wall,w.nonzero⟩,
    w.inj,w.left,w.right,by decide,by decide,w.pos,(w.upper 2).mpr rfl,
    fun j _ _ ne => le_of_not_gt fun h => ne ((w.upper j).mp h)⟩

/-- The four remaining positive labels are all strictly below the line. -/
theorem strict (j : Fin 7) (hi : j ≠ 0) (hl : j ≠ 1) (hk : j ≠ 2) :
    ⟪e,p j - p 0⟫ < 0 := by
  unfold p
  rw [Triple.height (p := site) (i := 0) (by decide +kernel)]
  change ((site j).2 : ℝ) < 0
  exact_mod_cast incidence.2 j hi hl hk

/-- The upper count exceeds two, with exactly one upper positive label. -/
theorem count :
    {j | 0 < q j ∧ p j ∈ RidgeFar.side p 0 e} = {2} ∧
    3 ≤ {x ∈ RidgeFar.side p 0 e | Ridge.Maximum p q normal 0 x}.encard := by
  obtain ⟨X,inj,all⟩ := witness.peaks
  have sub : Set.range X ⊆ {x ∈ RidgeFar.side p 0 e | Ridge.Maximum p q normal 0 x} := by
    rintro _ ⟨j,rfl⟩
    exact ⟨(all j).1,(all j).2.crit,(all j).2.plane,(all j).2.down⟩
  refine ⟨sources single,?_⟩
  simpa using inj.encard_range.trans (Set.encard_mono sub)

end
end Max.Hypotheses.PolyMax.Scratch.Maxima.Pole.RidgeUpperSeven

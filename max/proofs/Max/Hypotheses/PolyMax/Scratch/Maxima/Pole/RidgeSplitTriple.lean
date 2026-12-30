import Max.Hypotheses.PolyMax.Offplane.Split.Check
import Max.Hypotheses.PolyMax.Scratch.Maxima.Pole.RidgeSplitBallCheck
import Max.Hypotheses.PolyMax.Scratch.Maxima.Pole.Ridge
import Mathlib.Data.Nat.Sqrt

/-! # Two maxima above the marked line and one below

Six ordinary rational charges give a split configuration with two positive
sites in each open half-plane. Three disjoint disks of radius 10⁻¹⁵ each
contain a strict regular maximum. The first two disks are above the line,
the third is below it.

A two-dipole model with a uniform gradient suggested the positions. A small
source below the line corrected the curvature at the lower observation.
The checks here concern finite sites and the original potential throughout.
They do not assume that any of the disk centres is exactly stationary.

Thus existence of an opposite maximum alone cannot force a side to have
at most one maximum, or strictly fewer maxima than its positive labels.
These data do not violate S2, the global bound, or the proposed bound of
one maximum on the side of a single positive site in a split configuration.
-/

namespace Max.Hypotheses.PolyMax.Scratch.Maxima.Pole.RidgeSplitTriple

open Offplane.Split Chart Derivatives RidgeSplitBallCheck
open scoped RealInnerProductSpace

set_option autoImplicit false
set_option maxHeartbeats 8000000
set_option maxRecDepth 24000

/-- Two negative sites at the ends of the unit half-segment. -/
def site : Fin 6 → Point :=
  ![(-1,0),(1,0),(-100052389061582022634977837312698/10^32,-899057/10^11),
    (999999858473190973452349917194237/10^33,1/10^6),
    (2068863792015881450160215374/10^21,35764294448318683018708829/10^21),
    (10077609136988/10^13,-68209/10^6)]

def strength : Fin 6 → ℚ :=
  ![-999820436495937309830827915093406/10^27,
    -999970513489141846168179729418545/10^27,10^6,10^6,
    8859115077422148453611692863340641069097694752/10^33,457263325/10^22]

def centre : Fin 3 → Point :=
  ![(3738316/10^6,58633/10^6),(3751161/10^6,79452/10^6),(1007761/10^6,-68210/10^6)]

def radius : ℚ := 1/10^15

/-- Integer square roots only generate candidate distances. Both bounds
are rechecked as rational inequalities in the disk test. -/
def reference (d : ℚ) : ℚ :=
  let k : ℕ := 10^48
  (Nat.sqrt (d.num.natAbs*k^2/d.den) : ℚ)/k

def certificate (j : Fin 3) : Data 6 where
  x := centre j
  r := radius
  m := 1/10^7
  d i := reference (squared (centre j) (site i))
  t _ := 1/10^48

theorem checked : ∀ j, valid site strength (certificate j) := by
  unfold valid distances
  decide +kernel

theorem incidence : (∀ i j, site i = site j → i = j) ∧ strength 0 < 0 ∧ strength 1 < 0 ∧
    (∀ i, i ≠ 0 → i ≠ 1 → 0 < strength i) ∧
    (∀ i, 0 < (site i).2 ↔ i = 3 ∨ i = 4) ∧
    (∀ i, (site i).2 < 0 ↔ i = 2 ∨ i = 5) := by decide +kernel

theorem boxes :
    (∀ i j, i ≠ j → (2*radius)^2 < squared (centre i) (centre j)) ∧
    (∀ i, i ≠ 2 → radius < (centre i).2) ∧ (centre 2).2 < -radius := by decide +kernel

noncomputable section

def p := sites site
def q := charges strength
def e := embed (0,1)

theorem height (X : Space) : ⟪e,X - p 0⟫ = X 1 := by
  rw [inner_sub_right]
  have up (u : Space) : ⟪e,u⟫ = u 1 := by
    simp [e,embed,PiLp.inner_apply,Fin.sum_univ_three]
  rw [up,up]
  norm_num [p,sites,site,embed]

/-- All four positive sites have strict side signatures. -/
theorem sources :
    {i | 0 < q i ∧ 0 < ⟪e,p i - p 0⟫} = {3,4} ∧
    {i | 0 < q i ∧ ⟪e,p i - p 0⟫ < 0} = {2,5} := by
  constructor <;> ext i <;> simp only [Set.mem_setOf_eq,Set.mem_insert_iff,
    Set.mem_singleton_iff,height]
  · change (0 < (strength i : ℝ) ∧ 0 < ((site i).2 : ℝ)) ↔ _
    norm_cast
    rw [incidence.2.2.2.2.1]
    refine and_iff_right_of_imp ?_
    rintro (rfl | rfl) <;> decide +kernel
  · change (0 < (strength i : ℝ) ∧ ((site i).2 : ℝ) < 0) ↔ _
    norm_cast
    rw [incidence.2.2.2.2.2]
    refine and_iff_right_of_imp ?_
    rintro (rfl | rfl) <;> decide +kernel

private theorem coordinate {X : Space} {i : Fin 3}
    (h : dist X (embed (centre i)) < radius) :
    |X 1 - ((centre i).2 : ℝ)| < radius := by
  refine lt_of_le_of_lt ?_ h
  rw [dist_eq_norm,← sq_le_sq₀ (abs_nonneg _) (norm_nonneg _),sq_abs,norm_sq]
  change (X 1 - ((centre i).2 : ℝ)) ^ 2 ≤ _ +
    (X 1 - ((centre i).2 : ℝ)) ^ 2 + _
  nlinarith [sq_nonneg ((X-embed (centre i)) 0),sq_nonneg ((X-embed (centre i)) 2)]

private theorem separated {i j : Fin 3} (ne : i ≠ j) :
    2*(radius : ℝ) < dist (embed (centre i)) (embed (centre j)) := by
  have gap : (2*(radius : ℝ))^2 < (squared (centre i) (centre j) : ℝ) := by
    exact_mod_cast boxes.1 i j ne
  have pos : (0 : ℝ) < radius := by exact_mod_cast (by decide +kernel : 0 < radius)
  rw [← sq_lt_sq₀ (by positivity) dist_nonneg,dist_eq_norm,norm_sq]
  simpa [embed,squared] using gap

/-- Three distinct strict regular planar maxima, with certified disks and sides. -/
theorem triple :
    ∃ X : Fin 3 → Space, Function.Injective X ∧
      (∀ i, dist (X i) (embed (centre i)) < radius ∧ Peak.Maximum p q normal 0 (X i)) ∧
      (∀ i, i ≠ 2 → 0 < ⟪e,X i - p 0⟫) ∧ ⟪e,X 2 - p 0⟫ < 0 := by
  choose X close mx using fun i => (sound (checked i)).1
  refine ⟨X,?_,fun i => ⟨close i,mx i⟩,?_,?_⟩
  · intro i j eq
    by_contra ne
    have hi : dist (X i) (embed (centre i)) < radius := close i
    have hj : dist (X j) (embed (centre j)) < radius := close j
    have h := dist_triangle (embed (centre i)) (X i) (embed (centre j))
    rw [dist_comm (embed (centre i)) (X i),eq] at h
    rw [eq] at hi
    linarith only [separated ne,h,hi,hj]
  · intro i hi
    rw [height]
    have pos : (radius : ℝ) < (centre i).2 := by exact_mod_cast boxes.2.1 i hi
    linarith only [pos,(abs_lt.mp (coordinate (i := i) (close i))).1]
  · rw [height]
    have neg : ((centre 2).2 : ℝ) < -radius := by exact_mod_cast boxes.2.2
    linarith only [neg,(abs_lt.mp (coordinate (i := 2) (close 2))).2]

/-- Library split pair with a second, distinct maximum on its upper side. -/
theorem split :
    ∃ X Y Z, Check.SplitPair p q 0 1 normal e X Y ∧
      Peak.Maximum p q normal 0 Z ∧ 0 < ⟪e,Z - p 0⟫ ∧ Z ≠ X := by
  obtain ⟨X,inj,h,up,dn⟩ := triple
  obtain ⟨mon,a,b,pos,_⟩ := incidence
  refine ⟨X 0,X 2,X 1,?_,(h 1).2,up 1 (by decide),inj.ne (by decide)⟩
  refine ⟨Chart.injective.comp (fun {_ _} => mon _ _),by decide,?_,?_,?_,unit,
    fun i => flat (site i),flat _,?_,?_,up 0 (by decide),dn,(h 0).2,(h 2).2⟩
  · unfold q charges
    exact_mod_cast a
  · unfold q charges
    exact_mod_cast b
  · intro i hi hl
    unfold q charges
    exact_mod_cast pos i hi hl
  · rw [height]
    norm_num [p,sites,site,embed]
  exact fun eq => by simp [eq] at dn

/-- The upper side attains at least its full positive count even with a lower maximum. -/
theorem counts :
    2 ≤ {X | 0 < ⟪e,X - p 0⟫ ∧ Ridge.Maximum p q normal 0 X}.encard ∧
    ∃ Y, ⟪e,Y - p 0⟫ < 0 ∧ Ridge.Maximum p q normal 0 Y := by
  obtain ⟨X,Y,Z,h,mz,up,ne⟩ := split
  refine ⟨?_,Y,h.below,h.right.crit,h.right.plane,h.right.down⟩
  have sub : {Z,X} ⊆ {W | 0 < ⟪e,W - p 0⟫ ∧ Ridge.Maximum p q normal 0 W} := by
    intro W hw
    rcases Set.mem_insert_iff.mp hw with rfl | h'
    · exact ⟨up,mz.crit,mz.plane,mz.down⟩
    rw [Set.mem_singleton_iff.mp h']
    exact ⟨h.above,h.left.crit,h.left.plane,h.left.down⟩
  exact (Set.encard_pair ne).symm.le.trans (Set.encard_mono sub)

end
end Max.Hypotheses.PolyMax.Scratch.Maxima.Pole.RidgeSplitTriple

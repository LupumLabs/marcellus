import Max.Hypotheses.PolyMax.Scratch.Resolution.BranchPairsCross

/-! # A sharp local count and the locations of all roots

The signed derivative bound applies to the whole interval and gives
an upper bound by Rolle's theorem. Each bracket supplies one physical
root. The distance estimates give disjoint neighborhoods in actual
space, including for perturbations that destroy every symmetry.
-/

namespace Max.Hypotheses.PolyMax.Scratch.Resolution.BranchPairsCount

open Electrostatics BranchArcSystem BranchPairsMoments BranchPairsData BranchPairsChart
open BranchCircleInverse BranchCirclePath BranchCircleMixed BranchCircleCone BranchPairsWindow
open BranchPairsLattice BranchPairsPattern Set Metric Filter Topology

set_option autoImplicit false
noncomputable section

variable {m L : ℕ} {u : Idx m → Space} {C : Model u L} (D : Chart C)
  {a : Data (N m)} {R δ h ε : ℝ}

def mark (h : ℝ) (i : Spot m) := (h*site i) • Z

def Exact (a : Data (N m)) (R h ε : ℝ) :=
  ∃ f : Spot m → Space, Function.Injective f ∧ range f = roots a 0 R ∧
    ∀ i, dist (f i) (mark h i) < h*ε

theorem upper (sub : closedBall (base u,0) R ⊆ D.P.source) (near : a ∈ ball (base u) R)
    (window : Window D a R δ) : (roots a 0 R).encard ≤ ↑(2*m+1) := by
  obtain ⟨maps,inj⟩ := transfer D sub near
  let g := fun j y => vertical (response D) j (a,y)
  have chain : BranchChartDiff.Chain g (Icc (-R) R) (2*m+1) :=
    fun j _ _ hy => line (regular (window _ hy).1.smooth j)
  exact (encard_le_encard_of_injOn maps inj).trans
    (BranchChartDiff.count ordConnected_Icc chain fun _ h => (window _ h).2.1.ne')

theorem separation (hp : 0 < h) {i j : Spot m} (ne : i ≠ j) :
    2*h ≤ dist (mark h i) (mark h j) := by
  rw [mark,mark,dist_eq_norm,← sub_smul,norm_smul,BranchSixData.norm_Z,
    Real.norm_eq_abs,mul_one,← mul_sub,abs_mul,abs_of_pos hp,mul_comm 2 h]
  exact mul_le_mul_of_nonneg_left (gap ne) hp.le

theorem radius (hp : 0 < h) (small : ε < 1) {i : Spot m} {y : Space}
    (near : dist y (mark h i) < h*ε) : dist 0 y < h*(2*(m:ℝ)+1) := by
  have d : dist 0 (mark h i) ≤ h*(2*(m:ℝ)) := by
    rw [mark,dist_zero_left,norm_smul,BranchSixData.norm_Z,Real.norm_eq_abs,mul_one,
      abs_mul,abs_of_pos hp]
    exact mul_le_mul_of_nonneg_left (bound i) hp.le
  linarith only [near,d,mul_lt_mul_of_pos_left small hp,dist_triangle_right 0 y (mark h i)]

theorem tight (hp : 0 < h) (ep : 0 < ε) (small : ε < 1) (fit : h*(2*(m:ℝ)+1) < R)
    (sub : closedBall (base u,0) R ⊆ D.P.source) (near : a ∈ ball (base u) R)
    (window : Window D a R (h*(ε/2)))
    (sign : Signs m h (ε/2) (fun z => response D (a,z))) : Exact a R h ε := by
  have half : ε/2 < 1 := by linarith
  choose z hz smallz eq using BranchPairsCross.cross D hp (half_pos ep) half fit window sign
  let f := fun i => path D (a,z i)
  have close (i) : dist (f i) (mark h i) < h*ε := by
    have d : dist (z i • Z) (mark h i) < h*(ε/2) := by
      rw [mark,dist_eq_norm,← sub_smul,norm_smul,BranchSixData.norm_Z,Real.norm_eq_abs,mul_one]
      exact smallz i
    have g : dist (f i) (z i • Z) < h*(ε/2) := (window _ (hz i)).2.2
    linarith only [d,g,dist_triangle (f i) (z i • Z) (mark h i)]
  have inj : Function.Injective f := by
    intro i j eq
    by_contra ne
    have hit := close i
    rw [eq] at hit
    linarith only [hit,close j,dist_triangle_left (mark h i) (mark h j) (f j),
      mul_lt_mul_of_pos_left small hp,separation hp ne]
  have subset : range f ⊆ roots a 0 R := by
    rintro _ ⟨i,rfl⟩
    exact ⟨((radius hp small (close i)).trans fit).le,(window _ (hz i)).1.physical (eq i)⟩
  refine ⟨f,inj,(finite_range _).eq_of_subset_of_encard_le subset ?_,close⟩
  have maps : MapsTo f univ (range f) := fun i _ => mem_range_self i
  have lower := encard_le_encard_of_injOn maps inj.injOn
  exact (upper D sub near window).trans (by simpa [two_mul] using lower)

end
end Max.Hypotheses.PolyMax.Scratch.Resolution.BranchPairsCount

import Max.Hypotheses.PolyMax.Scratch.Diagonal.JointBridgeEnd

/-! # Exact charge test for a second real donor

The peak is the largest absolute signed dose on the ordered arc.
If the new donor can supply the dose, the two roots are genuinely
paired and the dose is strictly less than the donor's charge.
Otherwise each end reaches a different root of the shortened array.
An exact hit at the maximum is impossible on a Ready transfer.
-/
namespace Max.Hypotheses.PolyMax.Scratch.Diagonal.JointBridgeSwitch

open Electrostatics SignSpread.EventModel Set JointWeakDeleteGeneric JointWeakDeleteTips
open JointWeakDeleteMerge JointWeakDeleteSpine JointMixedMate JointMixedComponent JointMixedLocus
open JointMixedSliceMap JointOrderStar JointOrderCharge JointBridgeSection JointBridgeEnd
set_option autoImplicit false
noncomputable section

variable {n m : ℕ} [NeZero n] {p : Fin n → Space} {q : Fin n → ℝ}
  {i l j : Fin n} {k : Axis} {x y : Space} {T : Finset Space} {h : ℝ → Point}

def dose (q : Fin n → ℝ) (i : Fin n) (h : ℝ → Point) (v : ℝ) := (h v).1 * q i

theorem charge (arc : Arc p q l j x y k m h) {u : ℝ} (hu : u ∈ Icc (0:ℝ) 1) :
    Equilibrium p (q + dose q l h u • unit l j) (h u).2 ∧
      |dose q l h u| = (h u).1 * |q l| := by
  have root := arc.zero u hu
  rw [line] at root
  exact ⟨root,by rw [dose,abs_mul,abs_of_nonneg (nonnegative arc hu)]⟩

theorem connected (r : Ready p q) (di : Directed q i j) (dl : Directed q l j)
    (old : Paired p q i j x y) (arc : Arc p q l j x y k m h)
    (low : ∀ u ∈ Icc (0:ℝ) 1, (h u).1 ≤ 1) :
    Paired p q l j x y ∧ ∀ u ∈ Icc (0:ℝ) 1, (h u).1 < 1 := by
  have go (u) (hu : u ∈ Icc (0:ℝ) 1) : h u ∈ component p q l j x :=
    JointBridgeEnd.along arc Subset.rfl isPreconnected_Icc low
      (left_mem_Icc.mpr zero_le_one) hu arc.first
  have hit := go 1 (right_mem_Icc.mpr zero_le_one)
  rw [arc.last] at hit
  have join : Paired p q l j x y := by
    rcases old with a|a
    · exact Or.inl ((link r dl).mpr ⟨a.1,a.2.2.1,a.2.2.2.1,hit⟩)
    have back : ((0:ℝ),x) ∈ component p q l j y := by
      rw [component,← connectedComponentIn_eq hit]
      exact seated a.2.1 l j
    exact Or.inr ((link r dl).mpr ⟨a.1,a.2.2.1,a.2.2.2.1,back⟩)
  have lt := (exhausted r dl (ends r di old).1 (other old) hit).2
  exact ⟨join,fun u hu => (lt _ (go u hu)).1⟩

def Decision (p : Fin n → Space) (q : Fin n → ℝ) (l j : Fin n)
    (x y : Space) (peak : ℝ) :=
  (peak < |q l| ∧ Paired p q l j x y) ∨
  (|q l| < peak ∧ ∃ z w, z ≠ w ∧ Through p q l j x z ∧ Through p q l j y w)

theorem threshold (r : Ready p q) (di : Directed q i j) (dl : Directed q l j)
    (old : Paired p q i j x y) (arc : Arc p q l j x y k m h) :
    ∃ c ∈ Ioo (0:ℝ) 1, 0 < |dose q l h c| ∧
      IsMaxOn (fun u => |dose q l h u|) (Icc (0:ℝ) 1) c ∧
      Decision p q l j x y |dose q l h c| := by
  obtain ⟨c,hc,top⟩ := isCompact_Icc.exists_isMaxOn
    (nonempty_Icc.mpr (zero_le_one : (0:ℝ) ≤ 1))
    (continuous_fst.comp_continuousOn arc.cont)
  have pos : 0 < (h c).1 := (arc.positive (1/2) (by constructor <;> norm_num)).trans_le
    (top (by constructor <;> norm_num : 1/2 ∈ Icc (0:ℝ) 1))
  have interior : c ∈ Ioo (0:ℝ) 1 := by
    refine ⟨hc.1.lt_of_ne ?_,hc.2.lt_of_ne ?_⟩
    · intro e; rw [← e,arc.first] at pos; exact lt_irrefl _ pos
    intro e; rw [e,arc.last] at pos; exact lt_irrefl _ pos
  have nz := abs_pos.mpr (r.prepared.active l)
  refine ⟨c,interior,by rw [(charge arc hc).2]; exact mul_pos pos nz,?_,?_⟩
  · intro u hu
    change |dose q l h u| ≤ |dose q l h c|
    rw [(charge arc hc).2,(charge arc hu).2]
    exact mul_le_mul_of_nonneg_right (top hu) nz.le
  rw [(charge arc hc).2]
  rcases le_or_gt (h c).1 1 with low|above
  · obtain ⟨pair,lt⟩ := connected r di dl old arc (fun _ hu => (top hu).trans low)
    exact Or.inl ⟨mul_lt_of_lt_one_left nz (lt c hc),pair⟩
  exact Or.inr ⟨lt_mul_of_one_lt_left nz above,cross arc (ends r di old).1
    (ends r di (JointMixedMate.reverse old)).1 hc above⟩

theorem switch (r : Ready p q) (di : Directed q i j) (dl : Directed q l j)
    (old : Paired p q i j x y) (tx : x ∈ T) (out : x ∉ bad p q j T m)
    (same : Agree p q i l j x k m) :
    ∃ h, Arc p q l j x y k m h ∧ ∃ c ∈ Ioo (0:ℝ) 1, 0 < |dose q l h c| ∧
      IsMaxOn (fun u => |dose q l h u|) (Icc (0:ℝ) 1) c ∧
      Decision p q l j x y |dose q l h c| := by
  obtain ⟨h,arc⟩ := build r di dl old tx out same
  exact ⟨h,arc,threshold r di dl old arc⟩

theorem alternative (r : Ready p q) (di : Directed q i j) (dl : Directed q l j)
    (old : Paired p q i j x y) (tx : x ∈ T) (out : x ∉ bad p q j T m)
    (same : Agree p q i l j x k m) (no : ¬Paired p q l j x y) :
    ∃ z w, z ≠ w ∧ Through p q l j x z ∧ Through p q l j y w := by
  obtain ⟨_,_,_,_,_,_,e⟩ := switch r di dl old tx out same
  exact (e.resolve_left (fun a => no a.2)).2

end
end Max.Hypotheses.PolyMax.Scratch.Diagonal.JointBridgeSwitch

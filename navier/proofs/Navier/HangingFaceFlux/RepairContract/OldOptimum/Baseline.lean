import Navier.HangingFaceFlux.RepairContract.OldOptimum.Control
import Navier.HangingFaceFlux.RepairContract.OldOptimum.RingEnergy
import Navier.HangingFaceFlux.RepairContract.PhysicalRT0.Scaling

/-! The sixteen-unit-square control with P = (1,2) × (1,2). The exterior Hilbert product
contains exactly the fifteen unchanged L² fields. All exterior leaf loads and matching
normal equations are imposed, with no physical boundary normal constraint. -/

open MeasureTheory Set InnerProductSpace
namespace Navier.HangingFaceFlux.RepairContract.OldOptimum.Baseline

open PhysicalRT0
open FrozenTrace (Square oldSquare childSquare)
noncomputable section

abbrev Cell := {c : FrozenTrace.OldLeaf // c ≠ FrozenTrace.parent}
abbrev Outside := PiLp 2 (fun c : Cell => Lp ℂ 2 (volume.restrict (oldSquare c.val).cell))

def west : Cell := ⟨(0,1),by decide⟩
def east : Cell := ⟨(2,1),by decide⟩
def south : Cell := ⟨(1,0),by decide⟩
def north : Cell := ⟨(1,2),by decide⟩

def trace (a : Cell → Faces) : Faces :=
  ⟨(a west).east,(a east).west,(a south).north,(a north).south⟩

set_option maxHeartbeats 1600000 in
/-- Every positive-length exterior-to-child adjacency, in both orientations. -/
theorem interfaces (c : Cell) (t : TargetGap.Child) :
    ((oldSquare c.val).verticalFace (childSquare t) ↔ c = west ∧ t.1 = 0) ∧
    ((childSquare t).verticalFace (oldSquare c.val) ↔ c = east ∧ t.1 = 1) ∧
    ((oldSquare c.val).horizontalFace (childSquare t) ↔ c = south ∧ t.2 = 0) ∧
    ((childSquare t).horizontalFace (oldSquare c.val) ↔ c = north ∧ t.2 = 1) := by
  rcases c with ⟨⟨a,b⟩, hab⟩
  rcases t with ⟨i,j⟩
  fin_cases a <;> fin_cases b <;> fin_cases i <;> fin_cases j <;>
    first | exact (hab rfl).elim | norm_num [oldSquare,childSquare,Square.verticalFace,Square.horizontalFace,
      Square.right,Square.top,west,east,south,north,Subtype.ext_iff,max_def,min_def]
  all_goals decide

structure Admitted (f : Cell → ℝ) (a : Cell → Faces) : Prop where
  source : ∀ c, (a c).net = f c
  vertical : ∀ c d, (oldSquare c.val).verticalFace (oldSquare d.val) → (a c).east = (a d).west
  horizontal : ∀ c d, (oldSquare c.val).horizontalFace (oldSquare d.val) → (a c).north = (a d).south

def Represents (e : Outside) (a : Cell → Faces) : Prop :=
  ∀ c, (e c : ℂ → ℂ) =ᵐ[volume.restrict (oldSquare c.val).cell] (a c).onSquare (oldSquare c.val)

private theorem avg_eval (a b : Faces) (K : Square) (z : ℂ) :
    (a.average b).onSquare K z = avg (a.onSquare K z) (b.onSquare K z) := by
  apply Complex.ext <;> simp only [avg,Complex.smul_re,Complex.smul_im,Complex.add_re,
    Complex.add_im,smul_eq_mul] <;> dsimp [Faces.onSquare,Faces.average,Faces.parent,ParentRT0.eval,avg] <;> ring

/-- Equality of measured RT₀ fields gives equality of all four physical face values. -/
private theorem represents_unique {e : Outside} {a b : Cell → Faces}
    (ha : Represents e a) (hb : Represents e b) : a = b := by
  funext c
  let K := oldSquare c.val
  let d := (a c).difference (b c)
  have he := (ha c).symm.trans (hb c)
  have hzero : (∫ z in K.cell, ‖(a c).onSquare K z-(b c).onSquare K z‖^2) = 0 := by
    calc
      _ = ∫ _ : ℂ in K.cell, (0 : ℝ) := integral_congr_ae (he.mono fun z hz => by
        change (a c).onSquare K z = (b c).onSquare K z at hz
        simp [hz])
      _ = 0 := by simp
  rw [Faces.difference_integral] at hzero
  have hmass : d.meanSq = 0 :=
    (mul_eq_zero.mp hzero).resolve_left (pow_ne_zero 2 K.side_pos.ne')
  have hsq : d.west^2 + d.east^2 + d.south^2 + d.north^2 ≤ 0 := by
    dsimp [Faces.meanSq] at hmass
    nlinarith only [hmass, sq_nonneg (d.west+d.east), sq_nonneg (d.south+d.north)]
  apply Faces.ext
  all_goals
    apply sub_eq_zero.mp
    apply sq_eq_zero_iff.mp
    dsimp [d, Faces.difference] at hsq
    nlinarith only [hsq, sq_nonneg ((a c).west-(b c).west), sq_nonneg ((a c).east-(b c).east),
      sq_nonneg ((a c).south-(b c).south), sq_nonneg ((a c).north-(b c).north)]

def exterior (f : Cell → ℝ) : Exterior Outside where
  admits e b := ∃ a, Admitted f a ∧ Represents e a ∧ b = trace a
  trace_unique := by
    rintro e b b' ⟨a, _, ha, rfl⟩ ⟨a', _, ha', rfl⟩
    rw [represents_unique ha ha']
  midpoint := by
    rintro e e' b b' ⟨a,ha,he,rfl⟩ ⟨a',ha',he',rfl⟩
    refine ⟨fun c => (a c).average (a' c),?_,?_,rfl⟩
    · constructor
      · intro c
        have h := ha.source c
        have h' := ha'.source c
        dsimp [Faces.net,Faces.average,avg,smul_eq_mul] at h h' ⊢
        linarith
      · intro c d h
        exact congrArg₂ avg (ha.vertical c d h) (ha'.vertical c d h)
      · intro c d h
        exact congrArg₂ avg (ha.horizontal c d h) (ha'.horizontal c d h)
    · intro c
      have hsm := Lp.coeFn_smul (1/2 : ℝ) (e c + e' c)
      filter_upwards [hsm,Lp.coeFn_add (e c) (e' c),he c,he' c] with z hs ha hx hy
      change ((1/2 : ℝ) • (e c + e' c) : Lp ℂ 2 _ ) z = _
      rw [hs,Pi.smul_apply,ha,Pi.add_apply,hx,hy,avg_eval]
      rfl

/-- The physical parent chart agrees with the baseline four half-squares. -/
def frame : Frame := ⟨⟨1,1⟩,1,by norm_num⟩

theorem worldBox_eq (c : TargetGap.Child) : frame.worldBox c = childSquare c := by
  simp [frame,Frame.worldBox,Frame.x,Frame.y,childSquare,TargetGap.lo]

theorem patch_distance (a b : TargetGap.Field) : ‖frame.push a-frame.push b‖ = ‖a-b‖ := by
  simpa [frame] using frame.push_distance a b

/-- For the fixed sixteen-cell load and common target, the supplied old optimum
itself attains both the fresh minimum and the exterior-frozen minimum. -/
theorem control (fD : Cell → ℝ) (fP : ℝ) {q tH : Exterior.State Outside}
    {v : TargetGap.Scalar} (hq : TargetGap.HasH1Gradient v q.1)
    (hH : Exterior.Best ((exterior fD).Old fP) 1 q tH) :
    Exterior.Best ((exterior fD).Fresh fP) 1 q tH ∧
      Exterior.Best ((exterior fD).Frozen fP tH) 1 q tH :=
  (exterior fD).equal_size_control (by norm_num) hq hH

/-- Every fresh optimizer on the baseline has the same measured field as the old optimum. -/
theorem control_unique (fD : Cell → ℝ) (fP : ℝ) {q tH tG : Exterior.State Outside}
    {v : TargetGap.Scalar} (hq : TargetGap.HasH1Gradient v q.1)
    (hH : Exterior.Best ((exterior fD).Old fP) 1 q tH)
    (hG : Exterior.Best ((exterior fD).Fresh fP) 1 q tG) : tH = tG :=
  (exterior fD).equal_size_unique (by norm_num) hq hH hG

end
end Navier.HangingFaceFlux.RepairContract.OldOptimum.Baseline

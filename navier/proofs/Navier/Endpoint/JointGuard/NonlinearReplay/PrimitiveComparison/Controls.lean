import Navier.Endpoint.JointGuard.NonlinearReplay.PrimitiveComparison.Transfer
import Navier.Endpoint.JointGuard.NonlinearReplay.SymmetricPhysical

/-! Exact adverse controls for overlap order and coarse shared rounding. -/

namespace Navier.Endpoint.JointGuard.NonlinearReplay.PrimitiveComparison

open Set DirectionalBenchmark.Replay

noncomputable section

def crossedMesh : VolumeMesh := ⟨2,fun _ => 1/3,fun _ => by norm_num⟩
def crossedDensity (i : Fin 3) : ℝ := if i.val=1 then 7/10 else 23/20

/-- A strictly positive conservative remap increases the nodal error from 1/20 to 3/40. -/
theorem crossed_expands_primitive :
    (∀ j i, 0 < crossedOverlap.intersection j i) ∧ ¬ OrderedSupport crossedOverlap ∧
    primitive crossedMesh crossedDensity (Fin.last 3) = 1 ∧
    (∀ j : Fin 4, |primitive crossedMesh crossedDensity j-primitive crossedMesh (fun _ => 1) j| ≤ 1/20) ∧
    |primitive crossedMesh (crossedOverlap.remap crossedDensity) (2:Fin 4)-
      primitive crossedMesh (crossedOverlap.remap (fun _ => 1)) (2:Fin 4)| = 3/40 := by
  have weights (j i : Fin 3) : crossedOverlap.weight j i =
      if j.val+i.val=0 ∨ j.val+i.val=3 then 5/6 else 1/12 := by
    change (if j.val+i.val=0 ∨ j.val+i.val=3 then 5/18 else 1/36)/(1/3) = _
    split <;> norm_num
  have p0 (v : Fin 3 → ℝ) : primitive crossedMesh v (0:Fin 4) = 0 := by simp [primitive]
  have p1 (v : Fin 3 → ℝ) : primitive crossedMesh v (1:Fin 4) = v 0/3 := by
    change (∑ j : Fin 1, (1:ℝ)/3*v ⟨j.val,by omega⟩) = _
    rw [Fin.sum_univ_one]
    change 1/3*v 0 = v 0/3
    ring
  have p2 (v : Fin 3 → ℝ) : primitive crossedMesh v (2:Fin 4) = (v 0+v 1)/3 := by
    change (∑ j : Fin 2, (1:ℝ)/3*v ⟨j.val,by omega⟩) = _
    rw [Fin.sum_univ_two]
    change 1/3*v 0+1/3*v 1 = (v 0+v 1)/3
    ring
  have p3 (v : Fin 3 → ℝ) : primitive crossedMesh v (3:Fin 4) = (v 0+v 1+v 2)/3 := by
    change (∑ j : Fin 3, (1:ℝ)/3*v j) = _
    rw [Fin.sum_univ_three]
    ring
  have whole : primitive crossedMesh crossedDensity (3:Fin 4) = 1 := by
    rw [p3]
    norm_num [crossedDensity]
  refine ⟨crossed_increases_variation.1,crossed_increases_variation.2.1,whole,?_,?_⟩
  · intro j
    fin_cases j
    · erw [p0]; norm_num
    · erw [p1,p1]; norm_num [crossedDensity]
    · erw [p2,p2]; norm_num [crossedDensity]
    · erw [p3,p3]; norm_num [crossedDensity]
  · have remapped (j : Fin 3) : crossedOverlap.remap crossedDensity j = if j.val=2 then 31/40 else 89/80 := by
      fin_cases j <;> norm_num [Overlap.remap,weights,crossedDensity,Fin.sum_univ_three,show (2:Fin 3) ≠ 0 by decide]
    erw [p2,p2]
    norm_num [remapped,Overlap.remap_const]

private theorem nearestEven_zero {x : ℝ} (h : x ∈ Icc 0 (1/2)) : nearestEven x = 0 := by
  have hf : ⌊x⌋ = 0 := Int.floor_eq_iff.mpr ⟨by simpa using h.1,by push_cast; linarith [h.2]⟩
  rw [nearestEven,hf]
  simp only [Int.cast_zero,sub_zero]
  exact if_pos (h.2.lt_or_eq.imp_right fun e => ⟨e,⟨0,by omega⟩⟩)

theorem two_bit_flat_flux {q : ℝ} (hq : q ∈ Icc 0 (1/8)) (lambda : ℝ) :
    roundedFlux 2 (q+laxFriedrichsAdditional lambda q 1 1) = 0 := by
  have h : (2:ℝ)^2*q ∈ Icc 0 (1/2) := ⟨by nlinarith [hq.1],by nlinarith [hq.2]⟩
  simp [roundedFlux,laxFriedrichsAdditional,nearestEven_zero h]

def roundedFaces (mesh : VolumeMesh) (bits : ℕ) (lambda : ℝ) (q : mesh.Face → ℝ)
    (v : mesh.Cell → ℝ) (i : mesh.Face) : ℝ :=
  if h : 0 < i.val ∧ i.val < mesh.interiorFaces+1 then
    roundedFlux bits (q i + laxFriedrichsAdditional lambda (q i)
      (v ⟨i.val-1,by omega⟩) (v ⟨i.val,h.2⟩))
  else 0

def roundedStep (mesh : VolumeMesh) (bits : ℕ) (lambda : ℝ) (q : mesh.Face → ℝ)
    (s : ℝ) (v : mesh.Cell → ℝ) := v+fluxIncrement mesh s (roundedFaces mesh bits lambda q v)

/-- At two bits even the maximal flat-state flux ties at the zero word. -/
theorem two_bit_flat_step (mesh : VolumeMesh) (lambda s : ℝ) (q : mesh.Face → ℝ)
    (hq : ∀ i, q i ∈ Icc 0 (1/8)) :
    roundedStep mesh 2 lambda q s (fun _ => 1) = fun _ => 1 := by
  have hg : roundedFaces mesh 2 lambda q (fun _ => 1) = 0 := by
    funext i
    unfold roundedFaces
    split
    · exact two_bit_flat_flux (hq i) lambda
    · rfl
  funext i
  simp [roundedStep,hg,fluxIncrement]

theorem two_bit_flat_stays (mesh : VolumeMesh) (lambda s : ℝ) (q : mesh.Face → ℝ)
    (hq : ∀ i, q i ∈ Icc 0 (1/8)) (steps : ℕ) :
    (roundedStep mesh 2 lambda q s)^[steps] (fun _ => 1) = fun _ => 1 :=
  Function.iterate_fixed (two_bit_flat_step mesh lambda s q hq) steps

theorem source_mem {x : ℝ} (hx : x ∈ Icc 0 1) : SymmetricPhysical.source x ∈ Icc 0 (1/8) := by
  unfold SymmetricPhysical.source
  exact ⟨div_nonneg (mul_nonneg hx.1 (sub_nonneg.mpr hx.2)) (by norm_num),
    by nlinarith only [sq_nonneg (x-1/2)]⟩

/-- One deterministic two-bit step uses the registered source and the selected old-to-new switch. -/
def twoBitAction (n : ℕ) (lambda : ℝ) (state : Bool × (Fin (n+1) → ℝ)) (action : ℝ × Bool) :
    Bool × (Fin (n+1) → ℝ) :=
  let A := registeredPartition (n+1) (Nat.succ_pos n) state.1
  let next := roundedStep (registeredVolumeMesh n state.1) 2 lambda (fun i => SymmetricPhysical.source
    (A.face i)) action.1 state.2
  if action.2 then (!state.1,(registeredSwitch n state.1).overlap.remap next) else (state.1,next)

theorem two_bit_flat_action (n : ℕ) (lambda : ℝ) (shifted : Bool) (action : ℝ × Bool) :
    (twoBitAction n lambda (shifted,fun _ => 1) action).2 = fun _ => 1 := by
  let A := registeredPartition (n+1) (Nat.succ_pos n) shifted
  have src (i : Fin (n+2)) : SymmetricPhysical.source (A.face i) ∈ Icc 0 (1/8) :=
    source_mem ⟨A.first ▸ A.increasing.monotone (Fin.zero_le i),A.last ▸ A.increasing.monotone (Fin.le_last i)⟩
  have step := two_bit_flat_step (registeredVolumeMesh n shifted) lambda action.1 _ src
  unfold twoBitAction
  dsimp only
  erw [step]
  split
  · exact funext ((registeredSwitch n shifted).overlap.remap_const 1)
  · rfl

theorem two_bit_flat_route (n : ℕ) (lambda : ℝ) (shifted : Bool) (actions : List (ℝ × Bool)) :
    (actions.foldl (twoBitAction n lambda) (shifted,fun _ => 1)).2 = fun _ => 1 := by
  induction actions generalizing shifted with
  | nil => rfl
  | cons a rest ih =>
    simp only [List.foldl_cons]
    generalize he : twoBitAction n lambda (shifted,fun _ => 1) a = state
    have flat := two_bit_flat_action n lambda shifted a
    rw [he] at flat
    rcases state with ⟨next,v⟩
    dsimp only at flat
    subst v
    exact ih next

open MeasureTheory

theorem registered_flat_leading (n : ℕ) (shifted : Bool) :
    registeredLeadingGuard n shifted (fun _ => 1) = -(1/24) := by
  let A := registeredPartition (n+1) (Nat.succ_pos n) shifted
  let F (i : Fin (n+2)) := A.face i+(A.face i)^2/2
  have integ (l r : ℝ) : (∫ x in l..r, 1+x) = r+r^2/2-(l+l^2/2) := by
    rw [intervalIntegral.integral_add (f := fun _ : ℝ => (1:ℝ)) (g := fun x : ℝ => x)
      (continuous_const.intervalIntegrable ..) (continuous_id.intervalIntegrable ..),
      intervalIntegral.integral_const,integral_id]
    simp only [smul_eq_mul,mul_one]
    ring
  have cell (i : Fin (n+1)) : (∫ x in physicalCellLeft (n+1) (Nat.succ_pos n) shifted i..
      physicalCellRight (n+1) (Nat.succ_pos n) shifted i, 1+x) = F i.succ-F i.castSucc := by
    rw [integ,← registeredPartition_left,← registeredPartition_right]
    rfl
  have telesc : (∑ i : Fin (n+1), (F i.succ-F i.castSucc)) = F (Fin.last (n+1))-F 0 := by
    rw [Finset.sum_sub_distrib]
    linarith only [Fin.sum_univ_succ F,Fin.sum_univ_castSucc F]
  simp only [registeredLeadingGuard,cellGuardReading,mul_one,cell,telesc,F,A.first,A.last]
  norm_num

/-- Every sampled two-bit route from flat data underestimates the physical leading guard. -/
theorem registered_two_bit_leading_underestimate (n : ℕ) (actions : List (ℝ × Bool))
    (h : SymmetricPhysical.History) (ht : (actions.map Prod.fst).sum ∈ Icc 0 1) :
    let t := (actions.map Prod.fst).sum
    let state := actions.foldl (twoBitAction n (1/20)) (false,fun _ => 1)
    registeredLeadingGuard n state.1 state.2 - SymmetricPhysical.leading h t ≤ -t/12 := by
  dsimp only
  rw [two_bit_flat_route]
  erw [registered_flat_leading n _]
  have hlow := (SymmetricPhysical.leading_bounds h ht).1
  rw [DirectionalBenchmark.physical_guard_one] at hlow
  linarith only [hlow]

end
end Navier.Endpoint.JointGuard.NonlinearReplay.PrimitiveComparison

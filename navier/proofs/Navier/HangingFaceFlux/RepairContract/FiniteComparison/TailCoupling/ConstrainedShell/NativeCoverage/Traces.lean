import Navier.HangingFaceFlux.RepairContract.FiniteComparison.TailCoupling.ConstrainedShell.NativeCoverage.Coordinates

/-! The fifteen actual physical trace equations, expressed in packet reference coordinates. -/

noncomputable section

namespace Navier.HangingFaceFlux.RepairContract.FiniteComparison.TailCoupling.ConstrainedShell.NativeCoverage

open Polynomial RectangularSweep RangeCertificate PhysicalStreamEdges PhysicalMovingQuotient
open RectangularSweep.Reflection (State square)
open Set

abbrev unit := Icc (0:ℝ) 1

structure Traces (u : State) (t : ℝ) : Prop where
  coarseWest : view u 0 0 t=0
  coarseSouth : view u 0 t 0=0
  coarseNorth : view u 0 t 1=0
  lowLeftSouth : view u 1 t 0=0
  lowRightSouth : view u 2 t 0=0
  lowRightEast : view u 2 1 t=0
  highRightEast : view u 4 1 t=0
  highRightNorth : view u 4 t 1=0
  highLeftNorth : view u 3 t 1=0
  hangLow : view u 0 1 (t/2)=view u 1 0 t
  hangHigh : view u 0 1 ((1+t)/2)=view u 3 0 t
  verticalLow : view u 1 1 t=view u 2 0 t
  horizontalRight : view u 2 t 1=view u 4 t 0
  verticalHigh : view u 4 0 t=view u 3 1 t
  horizontalLeft : view u 1 t 1=view u 3 t 0

def residuals (u : State) (t : ℝ) : Fin 15 → ℝ := ![
  view u 0 0 t,view u 0 t 0,view u 0 t 1,view u 1 t 0,view u 2 t 0,view u 2 1 t,
  view u 4 1 t,view u 4 t 1,view u 3 t 1,view u 0 1 (t/2)-view u 1 0 t,
  view u 0 1 ((1+t)/2)-view u 3 0 t,view u 1 1 t-view u 2 0 t,
  view u 2 t 1-view u 4 t 0,view u 4 0 t-view u 3 1 t,view u 1 t 1-view u 3 t 0]

theorem residuals_actual (u : State) (t : ℝ) :
    (fun j => Reflection.edges t j u) = residuals u t := by
  have ht : (1+t)/2=1/2+t/2 := by ring
  have sweep : packetCellToSweep 0=0 ∧ packetCellToSweep 1=1 ∧ packetCellToSweep 2=2 ∧
      packetCellToSweep 3=4 ∧ packetCellToSweep 4=3 := by decide
  obtain ⟨hc,hl,hr,hv,hu⟩ := sweep
  have kc : square (0 : Cell) = ⟨0,0,1,by norm_num⟩ := rfl
  have kl : square (1 : Cell) = ⟨1,0,1/2,by norm_num⟩ := rfl
  have kr : square (2 : Cell) = ⟨3/2,0,1/2,by norm_num⟩ := rfl
  have ku : square (3 : Cell) = ⟨3/2,1/2,1/2,by norm_num⟩ := rfl
  have kv : square (4 : Cell) = ⟨1,1/2,1/2,by norm_num⟩ := rfl
  funext j
  fin_cases j <;> norm_num [Reflection.edges,residuals,view,hc,hl,hr,hv,hu,kc,kl,kr,ku,kv,
    ht,div_eq_mul_inv,mul_comm] <;> rfl

theorem glued_iff (u : State) : u ∈ Reflection.Glued ↔ ∀ t ∈ unit, Traces u t := by
  change (∀ t ∈ unit, ∀ j, Reflection.edges t j u=0) ↔ _
  constructor
  · intro h t ht
    have hz (j : Fin 15) : residuals u t j = 0 := congrFun (residuals_actual u t) j ▸ h t ht j
    exact ⟨hz 0,hz 1,hz 2,hz 3,hz 4,hz 5,hz 6,hz 7,hz 8,
      sub_eq_zero.mp (hz 9),sub_eq_zero.mp (hz 10),sub_eq_zero.mp (hz 11),
      sub_eq_zero.mp (hz 12),sub_eq_zero.mp (hz 13),sub_eq_zero.mp (hz 14)⟩
  · intro h t ht j
    have R := h t ht
    change (fun j => Reflection.edges t j u) j=0
    rw [residuals_actual]
    fin_cases j <;> simp [residuals,R.coarseWest,R.coarseSouth,R.coarseNorth,R.lowLeftSouth,
      R.lowRightSouth,R.lowRightEast,R.highRightEast,R.highRightNorth,R.highLeftNorth,R.hangLow,
      R.hangHigh,R.verticalLow,R.horizontalRight,R.verticalHigh,R.horizontalLeft]

theorem midpoint_forced {u : State} (h : u ∈ Reflection.Glued) :
    view u 1 0 1 = view u 0 1 (1/2) ∧ view u 3 0 0 = view u 0 1 (1/2) := by
  have hi := (glued_iff u).mp h 1 (by constructor <;> norm_num)
  have lo := (glued_iff u).mp h 0 (by constructor <;> norm_num)
  exact ⟨hi.hangLow.symm,by simpa only [add_zero] using lo.hangHigh.symm⟩

theorem slices {p : ℕ} {u : State} (hu : u ∈ capped p) (c : Fin 5) (a : ℝ) :
    (∃ q ∈ degreeLE ℝ p, ∀ t, q.eval t=view u c a t) ∧
    (∃ q ∈ degreeLE ℝ p, ∀ s, q.eval s=view u c s a) := by
  induction hu using Submodule.span_induction with
  | mem u hu =>
    obtain ⟨d,f,g,hf,hg,rfl⟩ := hu
    by_cases hd : c=d
    · subst d
      exact ⟨⟨_,(degreeLE ℝ p).smul_mem (f.eval a) hg,by simp [view_singleTensor,eval_smul,smul_eq_mul]⟩,
        ⟨_,(degreeLE ℝ p).smul_mem (g.eval a) hf,by simp [view_singleTensor,eval_smul,smul_eq_mul,mul_comm]⟩⟩
    · exact ⟨⟨0,(degreeLE ℝ p).zero_mem,by simp [view_singleTensor,hd]⟩,
        ⟨0,(degreeLE ℝ p).zero_mem,by simp [view_singleTensor,hd]⟩⟩
  | zero => exact ⟨⟨0,zero_mem _,by simp⟩,⟨0,zero_mem _,by simp⟩⟩
  | add u v _ _ hu hv =>
    obtain ⟨⟨l,hl,el⟩,⟨b,hb,eb⟩⟩ := hu
    obtain ⟨⟨r,hr,er⟩,⟨d,hd,ed⟩⟩ := hv
    exact ⟨⟨l+r,add_mem hl hr,by simp [el,er]⟩,⟨b+d,add_mem hb hd,by simp [eb,ed]⟩⟩
  | smul a u _ hu =>
    obtain ⟨⟨l,hl,el⟩,⟨b,hb,eb⟩⟩ := hu
    exact ⟨⟨a • l,Submodule.smul_mem _ _ hl,by simp [el,eval_smul]⟩,
      ⟨a • b,Submodule.smul_mem _ _ hb,by simp [eb,eval_smul]⟩⟩

theorem zero_faces_of_unit {n : ℕ} {u : State} (hu : u ∈ capped n)
    (hz : ∀ c t, t ∈ unit → view u c 0 t=0 ∧ view u c 1 t=0 ∧ view u c t 0=0 ∧ view u c t 1=0) :
    ZeroFaces u := by
  have extend {f : ℝ → ℝ} (q : ℝ[X]) (hq : ∀ t, q.eval t=f t) (hs : ∀ t ∈ unit, f t=0) :
      ∀ t, f t=0 := by
    have eqn := Polynomial.eq_of_infinite_eval_eq q 0 ((Set.Icc_infinite (show (0:ℝ)<1 by norm_num)).mono
      (fun t ht => by simp [hq,hs t ht]))
    intro t
    rw [← hq,eqn,eval_zero]
  intro c t
  obtain ⟨⟨l,_,el⟩,⟨b,_,eb⟩⟩ := slices hu c 0
  obtain ⟨⟨r,_,er⟩,⟨a,_,ea⟩⟩ := slices hu c 1
  exact ⟨extend l el (fun _ ht => (hz c _ ht).1) t,
    extend r er (fun _ ht => (hz c _ ht).2.1) t,
    extend b eb (fun _ ht => (hz c _ ht).2.2.1) t,
    extend a ea (fun _ ht => (hz c _ ht).2.2.2) t⟩

end Navier.HangingFaceFlux.RepairContract.FiniteComparison.TailCoupling.ConstrainedShell.NativeCoverage

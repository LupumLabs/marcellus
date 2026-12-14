import Navier.FreeSurfaceResponseResidualSource.ReconstructionPrefix
import Navier.FreeSurfaceResponseResidualSource.PoloidalAssembly
import Navier.FreeSurfaceResponseResidualSource.TransverseAssembly
import Navier.FreeSurfaceResponseResidualSource.KinematicAssembly
import Navier.FreeSurfaceResponseResidualSource.MomentTraversal

/-! Residual targets are the accepted arithmetic formulas on a fixed, original
receipt-derived reconstructed workspace. The residual columns themselves are
never arguments. Unwritten suffixes may contain an earlier visit's values. -/

open Aeneas Aeneas.Std NavierFreeSurfaceResponseResidualSource

namespace Navier.FreeSurfaceResponseResidualSource.ResidualPrefix

set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 4000000
set_option maxRecDepth 8192

open free_surface.response.residual ResidualAssemblyCore TraversalContext

noncomputable section

def catalogueWord (visit : Fin 6) : U64 :=
  if (ReconstructionPrefix.mode visit).val = 0 then 1#u64
  else if (ReconstructionPrefix.mode visit).val = 1 then 4#u64 else 5#u64

structure Context (receipt : Receipt) (inputs : assembly.Inputs) (visit : Fin 6) (base : Workspace) : Prop where
  setup : SetupContext receipt inputs
  installed_inputs : base.inputs = inputs
  reconstructed : ReconstructionPrefix.Completed receipt inputs visit base
  factors : FactorAssembly.FactorsMeaning inputs (catalogueWord visit) base.factors

structure SameData (base current : Workspace) : Prop where
  inputs : current.inputs = base.inputs
  factors : current.factors = base.factors
  w : current.w = base.w
  chi : current.chi = base.chi
  eta : current.eta = base.eta

theorem SameData.refl (base : Workspace) : SameData base base := ⟨rfl, rfl, rfl, rfl, rfl⟩

theorem SameData.trans {base current after : Workspace} (first : SameData base current)
    (second : SameData current after) : SameData base after :=
  ⟨second.inputs.trans first.inputs, second.factors.trans first.factors,
    second.w.trans first.w, second.chi.trans first.chi, second.eta.trans first.eta⟩

def count (kind : Fin 3) : Nat := if kind.val = 0 then 36 else if kind.val = 1 then 30 else 3

theorem count_bounds (kind : Fin 3) : 0 < count kind ∧ count kind ≤ 36 := by
  unfold count
  split_ifs <;> decide

def stage (kind : Fin 3) : ResidualStage :=
  if kind.val = 0 then .Poloidal else if kind.val = 1 then .Transverse else .Kinematic

def nextStage (kind : Fin 3) : ResidualStage :=
  if kind.val = 0 then .Transverse else if kind.val = 1 then .Kinematic else .Moments

def target (receipt : Receipt) (inputs : assembly.Inputs) (visit : Fin 6) (base : Workspace)
    (kind : Fin 3) (index : Nat) : ℚ :=
  if kind.val = 0 then PoloidalAssembly.poloidalValue receipt inputs base
    (ReconstructionPrefix.mode visit) (ReconstructionPrefix.phase visit) (index / 12) (index % 12)
  else if kind.val = 1 then TransverseAssembly.transverseValue receipt inputs base
    (ReconstructionPrefix.mode visit) (ReconstructionPrefix.phase visit) (index / 10) (index % 10)
  else (KinematicAssembly.kinematicValue inputs base index : ℚ)

def stored (workspace : Workspace) (kind : Fin 3) (index : Fin (count kind)) : Integer64 :=
  if poloidal : kind.val = 0 then
    readAt (readAt workspace.fp ⟨index.val / 12, by have := index.isLt; simp only [count, if_pos poloidal] at this; scalar_tac⟩)
      ⟨index.val % 12, by scalar_tac⟩
  else if transverse : kind.val = 1 then
    readAt (readAt workspace.ft ⟨index.val / 10, by have := index.isLt; simp only [count, if_neg poloidal, if_pos transverse] at this; scalar_tac⟩)
      ⟨index.val % 10, by scalar_tac⟩
  else readAt workspace.kappa ⟨index.val, by
    change index.val < 3
    have := index.isLt
    simpa only [count, if_neg poloidal, if_neg transverse] using this⟩

structure Prefix (receipt : Receipt) (inputs : assembly.Inputs) (visit : Fin 6) (base current : Workspace)
    (kind : Fin 3) (written : Nat) : Prop where
  bound : written ≤ count kind
  values : ∀ index : Fin (count kind), index.val < written →
    rational (stored current kind index) = target receipt inputs visit base kind index.val

abbrev Completed (receipt : Receipt) (inputs : assembly.Inputs) (visit : Fin 6) (base current : Workspace)
    (kind : Fin 3) := Prefix receipt inputs visit base current kind (count kind)

theorem initial (receipt : Receipt) (inputs : assembly.Inputs) (visit : Fin 6) (base current : Workspace)
    (kind : Fin 3) : Prefix receipt inputs visit base current kind 0 :=
  ⟨Nat.zero_le _, by intro index impossible; omega⟩

def setStored (workspace : Workspace) (kind : Fin 3) (index : Fin (count kind)) (value : Integer64) : Workspace :=
  if poloidal : kind.val = 0 then
    {workspace with fp := (setRows workspace.fp
      (word (index.val / 12) (by have := index.isLt; simp only [count, if_pos poloidal] at this; omega))
      (word (index.val % 12) (by omega)) (by
        simp only [word_val]
        have := index.isLt
        simp only [count, if_pos poloidal] at this
        omega) value)}
  else if transverse : kind.val = 1 then
    {workspace with ft := (setRows workspace.ft
      (word (index.val / 10) (by have := index.isLt; simp only [count, if_neg poloidal, if_pos transverse] at this; omega))
      (word (index.val % 10) (by omega)) (by
        simp only [word_val]
        have := index.isLt
        simp only [count, if_neg poloidal, if_pos transverse] at this
        omega) value)}
  else {workspace with kappa := (workspace.kappa.set
    (word index.val (by have := index.isLt; simp only [count, if_neg poloidal, if_neg transverse] at this; omega)) value)}

set_option backward.isDefEq.respectTransparency false in
theorem stored_set (workspace : Workspace) (kind : Fin 3) (index other : Fin (count kind)) (value : Integer64) :
    stored (setStored workspace kind index value) kind other =
      if index.val = other.val then value else stored workspace kind other := by
  have index_bound := index.isLt
  have other_bound := other.isLt
  fin_cases kind <;> norm_num [count] at index_bound other_bound
  all_goals unfold stored setStored
  all_goals split_ifs
  all_goals simp only [readAt_setRows, readAt_set, word_val]
  all_goals try split_ifs
  all_goals first | rfl | omega

theorem setStored_sameData (workspace : Workspace) (kind : Fin 3) (index : Fin (count kind)) (value : Integer64) :
    SameData workspace (setStored workspace kind index value) := by
  unfold setStored
  split_ifs <;> exact ⟨rfl, rfl, rfl, rfl, rfl⟩

theorem stored_other (workspace : Workspace) (kind otherKind : Fin 3)
    (index : Fin (count kind)) (other : Fin (count otherKind)) (value : Integer64)
    (different : kind.val ≠ otherKind.val) :
    stored (setStored workspace kind index value) otherKind other = stored workspace otherKind other := by
  fin_cases kind <;> fin_cases otherKind <;> simp_all [stored, setStored]

theorem preserves_other {receipt : Receipt} {inputs : assembly.Inputs} {visit : Fin 6}
    {base current : Workspace} {kind otherKind : Fin 3} {index : Fin (count kind)} {value : Integer64} {written : Nat}
    (invariant : Prefix receipt inputs visit base current otherKind written)
    (different : kind.val ≠ otherKind.val) :
    Prefix receipt inputs visit base (setStored current kind index value) otherKind written := by
  refine ⟨invariant.bound, ?_⟩
  intro other inside
  rw [stored_other current kind otherKind index other value different]
  exact invariant.values other inside

theorem setStored_frame (workspace : Workspace) (kind : Fin 3) (index : Fin (count kind)) (value : Integer64) :
    {workspace with
      fp := (setStored workspace kind index value).fp
      ft := (setStored workspace kind index value).ft
      kappa := (setStored workspace kind index value).kappa} = setStored workspace kind index value := by
  unfold setStored
  split_ifs <;> rfl

theorem advance {receipt : Receipt} {inputs : assembly.Inputs} {visit : Fin 6}
    {base current : Workspace} {kind : Fin 3} {index : Fin (count kind)} {value : Integer64}
    (invariant : Prefix receipt inputs visit base current kind index.val)
    (exact_value : rational value = target receipt inputs visit base kind index.val) :
    Prefix receipt inputs visit base (setStored current kind index value) kind (index.val+1) := by
  refine ⟨by have := index.isLt; omega, ?_⟩
  intro other written
  rw [stored_set]
  by_cases same : index.val = other.val
  · have equal : index = other := Fin.ext same
    subst other
    simpa using exact_value
  · rw [if_neg same]
    exact invariant.values other (by omega)

theorem target_sameData (receipt : Receipt) (inputs : assembly.Inputs) (visit : Fin 6)
    (base current : Workspace) (same : SameData base current) (kind : Fin 3) (index : Nat) :
    target receipt inputs visit current kind index = target receipt inputs visit base kind index := by
  simp only [target, PoloidalAssembly.poloidalValue, PoloidalInteriorAssembly.interiorValue,
    PoloidalAssembly.normalValue, PoloidalAssembly.heightValue, PoloidalAssembly.shearCorrection,
    TransverseAssembly.transverseValue, TransverseAssembly.interiorValue,
    KinematicAssembly.kinematicValue, KinematicAssembly.rateValue,
    same.w, same.chi, same.eta, same.factors]

end
end Navier.FreeSurfaceResponseResidualSource.ResidualPrefix

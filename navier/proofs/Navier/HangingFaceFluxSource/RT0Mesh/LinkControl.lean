import Navier.HangingFaceFluxSource.RT0Mesh.Link

/-! Control for the strong hypothesis of `accepted_gap_bound`: on seven leaves at depth two the
kernel accepts a zero candidate against the split of a hanging face, with energy `1/12` and
energy minus gap `1/36` at word scale `2^16`. The split itself has the candidate's data and zero
mismatch, but is tied only weakly across the hanging face, so it lies below the bound. -/

open Aeneas Aeneas.Std Result WP

set_option autoImplicit false
set_option maxHeartbeats 4000000

namespace Navier.HangingFaceFluxSource.RT0Mesh

open NavierRt0RepairSource

deriving instance DecidableEq for rt0_mesh.Rt0Side

instance optionExists (o : Option QCell) (P : QCell → Prop) [DecidablePred P] :
    Decidable (∃ B, o = some B ∧ P B) :=
  match o with
  | none => isFalse (by simp)
  | some B => decidable_of_iff (P B) (by simp)

instance optionForall (o : Option QCell) (P : QCell → Prop) [DecidablePred P] :
    Decidable (∀ B, o = some B → P B) :=
  match o with
  | none => isTrue (by simp)
  | some B => decidable_of_iff (P B) (by simp)

instance (input : Input) (m : ℕ) (c : QCell) : Decidable (LeafHas input m c) :=
  inferInstanceAs (Decidable (_ ∧ _))

instance (input : Input) (K : QCell) (s : QSide) (c : Claim) :
    Decidable (ClaimHolds input K s c) :=
  match c with
  | .Exterior => inferInstanceAs (Decidable (K.across s = none))
  | .Equal m => inferInstanceAs (Decidable (∃ B, K.across s = some B ∧ LeafHas input m.val B))
  | .Coarser m => inferInstanceAs (Decidable (∃ B, K.across s = some B ∧ 0 < B.l ∧
      LeafHas input m.val ⟨B.l - 1, B.i / 2, B.j / 2⟩))
  | .Finer f g => inferInstanceAs (Decidable (∃ B, K.across s = some B ∧
      LeafHas input f.val (B.child (facing s).1.1 (facing s).1.2) ∧
      LeafHas input g.val (B.child (facing s).2.1 (facing s).2.2)))

instance (input : Input) (k : ℕ) (s : Side) : Decidable (SideValid input k s) :=
  inferInstanceAs (Decidable (ClaimHolds _ _ _ _))

instance (input : Input) (r : Request) (k : ℕ) (s : Side) :
    Decidable (SideExteriorCanonical input r k s) :=
  match h : claimOf (leafAt input k).sides s with
  | .Exterior => isTrue (by rw [SideExteriorCanonical, h]; trivial)
  | .Equal _ => decidable_of_iff (faceOf (problemAt r k).exterior s = 0)
      (by rw [SideExteriorCanonical, h])
  | .Coarser _ => decidable_of_iff (faceOf (problemAt r k).exterior s = 0)
      (by rw [SideExteriorCanonical, h])
  | .Finer _ _ => decidable_of_iff (faceOf (problemAt r k).exterior s = 0)
      (by rw [SideExteriorCanonical, h])

instance (input : Input) (r : Request) (k : ℕ) (s : Side) :
    Decidable (SideAdmitted input r k s) :=
  match h : claimOf (leafAt input k).sides s with
  | .Exterior => decidable_of_iff
      (faceOf (candidateAt r k) s = faceOf (problemAt r k).exterior s) (by rw [SideAdmitted, h])
  | .Equal m => decidable_of_iff
      (faceOf (candidateAt r k) s = faceOf (candidateAt r m.val) (opp s)) (by rw [SideAdmitted, h])
  | .Coarser m => decidable_of_iff
      (faceOf (candidateAt r k) s = faceOf (candidateAt r m.val) (opp s)) (by rw [SideAdmitted, h])
  | .Finer f g => decidable_of_iff
      (faceOf (candidateAt r k) s = faceOf (candidateAt r f.val) (opp s) ∧
        faceOf (candidateAt r k) s = faceOf (candidateAt r g.val) (opp s))
      (by rw [SideAdmitted, h])

instance (input : Input) (r : Request) (k : ℕ) (s : Side) :
    Decidable (SideDualCanonical input r k s) :=
  match h : claimOf (leafAt input k).sides s with
  | .Exterior => isTrue (by rw [SideDualCanonical, h]; trivial)
  | .Equal m => decidable_of_iff
      (traceOf (dualAt r k).trace s = traceOf (dualAt r m.val).trace (opp s))
      (by rw [SideDualCanonical, h])
  | .Coarser _ => isTrue (by rw [SideDualCanonical, h]; trivial)
  | .Finer _ _ => decidable_of_iff (traceOf (dualAt r k).trace s = 0)
      (by rw [SideDualCanonical, h])

instance : Fintype Side where
  elems := {.West, .East, .South, .North}
  complete := by intro s; cases s <;> decide

/-- `seven` of the native tests: three quarters and the four children of the south-east one. -/
def sevenLeaves : List Leaf :=
  [⟨⟨1#u8, 0#u16, 0#u16⟩, ⟨.Exterior, .Finer 3#u16 6#u16, .Exterior, .Equal 1#u16⟩⟩,
   ⟨⟨1#u8, 0#u16, 1#u16⟩, ⟨.Exterior, .Equal 2#u16, .Equal 0#u16, .Exterior⟩⟩,
   ⟨⟨1#u8, 1#u16, 1#u16⟩, ⟨.Equal 1#u16, .Exterior, .Finer 6#u16 5#u16, .Exterior⟩⟩,
   ⟨⟨2#u8, 2#u16, 0#u16⟩, ⟨.Coarser 0#u16, .Equal 4#u16, .Exterior, .Equal 6#u16⟩⟩,
   ⟨⟨2#u8, 3#u16, 0#u16⟩, ⟨.Equal 3#u16, .Exterior, .Exterior, .Equal 5#u16⟩⟩,
   ⟨⟨2#u8, 3#u16, 1#u16⟩, ⟨.Equal 6#u16, .Exterior, .Equal 4#u16, .Coarser 2#u16⟩⟩,
   ⟨⟨2#u8, 2#u16, 1#u16⟩, ⟨.Coarser 0#u16, .Equal 5#u16, .Equal 3#u16, .Coarser 2#u16⟩⟩]

def sevenInput : Input :=
  ⟨2#u8, 7#u16, ⟨sevenLeaves ++ List.replicate 57 default, by simp [sevenLeaves]⟩⟩

def zeroFaces : leaf.Rt0Faces := ⟨0#i32, 0#i32, 0#i32, 0#i32⟩

/-- The split targets: `(S, 0, 0, S)` on leaf 3 and `(−S, 0, S, 0)` on leaf 6, `S = 2^16`. -/
def splitTargets : List leaf.Rt0Faces :=
  [zeroFaces, zeroFaces, zeroFaces, ⟨65536#i32, 0#i32, 0#i32, 65536#i32⟩, zeroFaces, zeroFaces,
   ⟨(-65536)#i32, 0#i32, 65536#i32, 0#i32⟩]

def zeroDual : rt0_mesh.Rt0LeafDual := ⟨0#i64, ⟨0#i64, 0#i64, 0#i64, 0#i64⟩⟩

/-- Zero potentials, west traces `4S` on leaf 3 and `−4S` on leaf 6. -/
def sevenDuals : List rt0_mesh.Rt0LeafDual :=
  [zeroDual, zeroDual, zeroDual, ⟨0#i64, ⟨262144#i64, 0#i64, 0#i64, 0#i64⟩⟩, zeroDual, zeroDual,
   ⟨0#i64, ⟨(-262144)#i64, 0#i64, 0#i64, 0#i64⟩⟩]

/-- The zero candidate against the split, with factor two (`512 / 256`). -/
def sevenRequest : Request :=
  ⟨⟨splitTargets.map (fun t => ⟨0#i32, zeroFaces, t⟩) ++ List.replicate 57 default,
      by simp [splitTargets]⟩,
    ⟨List.replicate 64 zeroFaces, by simp⟩,
    ⟨sevenDuals ++ List.replicate 57 default, by simp [sevenDuals]⟩,
    .Relative 512#u16⟩

theorem seven_certified : Certified sevenInput := by
  refine ⟨by decide, by decide, by unfold RangeOK; decide +kernel,
    by unfold ClaimsOK; decide +kernel, by decide +kernel⟩

theorem seven_certify : rt0_mesh.certify_rt0_quadtree sevenInput = ok (.Ok ⟨sevenInput⟩) :=
  (certify_accepts_iff _ _).2 ⟨rfl, seven_certified⟩

theorem seven_sums : energySum sevenInput sevenRequest 7 = 192 * 65536 ^ 2 ∧
    gapSum sevenInput sevenRequest 7 = 128 * 65536 ^ 2 := by
  constructor <;> decide +kernel

theorem seven_accepts : GapAccepts sevenInput sevenRequest := by
  refine ⟨by unfold ExtOK ExteriorCanonical; decide +kernel,
    by unfold AdmOK Admitted; decide +kernel, by unfold DualOK DualCanonical; decide +kernel,
    by unfold GuardOK InGuard; decide +kernel, ?_⟩
  have h7 : sevenInput.len.val = 7 := by decide
  have hb : sevenRequest.budget = .Relative 512#u16 := rfl
  simp only [BudgetOK, lowerOf, hb, h7, seven_sums.1, seven_sums.2]
  norm_num

theorem seven_geometric : ClaimsGeometric sevenInput ∧ (cells sevenInput).Nodup := by
  constructor
  · unfold ClaimsGeometric; decide +kernel
  · decide +kernel

/-- Control: the kernel accepts the zero candidate against the split with energy `1/12` and
energy minus gap `1/36` over `144 · 4^2 · S²`. The decoded split has the candidate's data and
zero mismatch, and it is weakly tied (`Weak`) but not strongly tied: it lies below the bound of
`accepted_gap_bound`, which therefore needs `Strong`. -/
theorem weak_competitor_control :
    ∃ cert, rt0_mesh.verify_rt0_gap ⟨sevenInput⟩ sevenRequest = ok (.Ok cert) ∧
      (cert.energy_numerator.val : ℚ) / denominator sevenInput 65536 = 1 / 12 ∧
      ((cert.energy_numerator.val : ℚ) - cert.gap_numerator.val) / denominator sevenInput 65536 =
        1 / 36 ∧
      Navier.HangingFaceFlux.Quadtree.SameData 2 (cells sevenInput)
        (candidateField sevenInput sevenRequest 65536) (targetField sevenInput sevenRequest 65536) ∧
      Navier.HangingFaceFlux.Quadtree.Weak 2 (cells sevenInput)
        (targetField sevenInput sevenRequest 65536) ∧
      ¬ Navier.HangingFaceFlux.Quadtree.Strong 2 (cells sevenInput)
        (targetField sevenInput sevenRequest 65536) ∧
      Navier.HangingFaceFlux.Quadtree.energy (cells sevenInput)
        (targetField sevenInput sevenRequest 65536) (targetField sevenInput sevenRequest 65536) = 0 := by
  obtain ⟨cert, hv⟩ := (verify_accepts_iff seven_certify sevenRequest).2 seven_accepts
  obtain ⟨-, -, he, hg⟩ := verify_numerators seven_certify hv
  have h7 : (⟨sevenInput⟩ : rt0_mesh.Rt0Quadtree).input.len.val = 7 := by decide
  rw [h7, seven_sums.1] at he
  rw [h7, seven_sums.2] at hg
  have he' : (cert.energy_numerator.val : ℚ) = 192 * 65536 ^ 2 := by exact_mod_cast he
  have hg' : (cert.gap_numerator.val : ℚ) = 128 * 65536 ^ 2 := by exact_mod_cast hg
  have hd : denominator sevenInput 65536 = 144 * 4 ^ 2 * 65536 ^ 2 := by
    simp [denominator, sevenInput]
  refine ⟨cert, hv, by rw [he', hd]; norm_num, by rw [he', hg', hd]; norm_num, ?_, ?_, ?_, ?_⟩
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel

end Navier.HangingFaceFluxSource.RT0Mesh

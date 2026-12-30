import Max.Hypotheses.PolyMax.Scratch.Diagonal.RayFinite
import Max.Hypotheses.PolyMax.Scratch.Diagonal.LevelRate

/-! # Reachable angular area and the subexponential target

For necessity, every regular sample has at most the worst zero count
and bounds its own reached area. For sufficiency it is enough to pay
one integral on each integer witness with all bounded signed relations
excluded. A probability density on directions may be chosen after fixing
the array. The existence of a uniform subexponential estimate is open.
-/

namespace Max.Hypotheses.PolyMax.Scratch.Diagonal.RayRate

open Electrostatics Level LevelRecord Challenge RaySurface RayAtlas RayIntegral RayReached
open Set Filter Topology MeasureTheory
open scoped ENNReal
set_option autoImplicit false
noncomputable section

variable {n m k h : ℕ} {p : Fin n → Space} {q : Fin n → ℝ} {z : Fin m → Space}

def Uniform (n k : ℕ) : Prop :=
  ∀ {m : ℕ} {p : Fin n → Space} {q : Fin n → ℝ} {z : Fin m → Space},
    Function.Injective p → (∀ i, q i ≠ 0) → ∀ s : Sample p q 0 z, ∀ A : Atlas (ends s),
      ∀ w : Plane → ℝ≥0∞, Measurable w → (∫⁻ a, w a = 1) → area A (bearing p q) w ≤ k

def Integer (n h k : ℕ) : Prop :=
  ∀ {m : ℕ} (C : Certificate n m), C.Valid → RegularPosition (sites C) (charges C) →
    DistinctSums h (charges C) → (∑ j, charges C j) ≠ 0 →
      ∀ {z : Fin m → Space} (s : Sample (sites C) (charges C) 0 z),
        ∃ (A : Atlas (ends s)) (w : Plane → ℝ≥0∞), Measurable w ∧ (∫⁻ a, w a = 1) ∧
          area A (bearing (sites C) (charges C)) w ≤ k

theorem necessity (hn : 0 < n) (cap : maxCount n ≤ k) : Uniform n k := by
  intro m p q z hp hq s A w hw unit
  letI : Nonempty (Fin n) := ⟨⟨0,hn⟩⟩
  have reg : RegularBound maxCount :=
    (bound_iff_regular _).mp ((bound_iff_maxCount _).mpr fun _ _ => le_rfl)
  have size := reg p q z hp hq s.inj (fun j => Level.zero_iff.mp (s.reg j))
  rw [Fintype.card_fin,Fintype.card_fin] at size
  obtain ⟨B⟩ := exists_atlas hp hq ⟨0,hn⟩
  exact (RayFinite.charge s A B hw unit).trans (Nat.cast_le.mpr (size.trans cap))

theorem specialize (hn : 0 < n) (cost : Uniform n k) : Integer n h k := by
  intro m C _ pos _ _ z s
  obtain ⟨A⟩ := charts pos.injective pos.active ⟨0,hn⟩ s
  exact ⟨A,RayBudget.window,RayBudget.measurable,RayBudget.unit,
    cost pos.injective pos.active s A _ RayBudget.measurable RayBudget.unit⟩

theorem sufficient (hn : 0 < n) (cost : Integer n h k) : maxCount n ≤ 2*k+n := by
  obtain ⟨C,valid,pos,sums,net,size⟩ := maxCount_certified h hn
  let E := equilibria (charges C) (sites C)
  letI : Fintype E := (Set.encard_ne_top_iff.mp (size.trans_ne (ENat.coe_ne_top _))).fintype
  have card : Fintype.card E = maxCount n := by
    rw [Set.fintypeCard_eq_ncard,Set.ncard,size,ENat.toNat_coe]
  let e := (Fintype.equivFinOfCardEq card).symm
  have s : Sample (sites C) (charges C) 0 (Subtype.val ∘ e) :=
    ⟨Subtype.val_injective.comp e.injective,fun j => Level.zero_iff.mpr
      (pos.nondegenerate _ (mem_iff.mp (e j).property))⟩
  obtain ⟨A,w,hw,unit,paid⟩ := cost C valid pos sums net s
  have pay := RayReached.charge pos.injective pos.active ⟨0,hn⟩ s A hw unit
  have bd := pay.trans (add_le_add le_rfl (mul_le_mul_right paid 2))
  rw [add_comm] at bd
  exact_mod_cast bd

def Small (B : ℕ → ℕ → Prop) :=
  ∀ d : ℕ, 0 < d → ∀ᶠ n : ℕ in atTop, B n (2^(n/d))

theorem integer_iff (h : ℕ → ℕ) :
    Subexp maxCount ↔ Small (fun n => Integer n (h n)) := by
  constructor
  · intro bound d hd
    filter_upwards [bound d hd,eventually_gt_atTop 0] with n cap hn
    exact specialize hn (necessity hn cap)
  intro bound d hd
  filter_upwards [bound (2*d) (by omega),LevelRate.absorb hd,eventually_gt_atTop 0]
    with n cost bd hn
  exact (sufficient hn cost).trans bd

theorem equivalent : Subexp maxCount ↔ Small Uniform := by
  constructor
  · intro bound d hd
    filter_upwards [bound d hd,eventually_gt_atTop 0] with n cap hn
    exact necessity hn cap
  intro bound
  refine (integer_iff (fun _ => 0)).mpr ?_
  intro d hd
  filter_upwards [bound d hd,eventually_gt_atTop 0] with n cost hn
  exact specialize hn cost

end
end Max.Hypotheses.PolyMax.Scratch.Diagonal.RayRate

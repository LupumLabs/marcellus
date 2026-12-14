import Max.Contact.ContactHeatReset

/-! # Batching ideal capacitor averaging resets

Two partitions act on the same positive-capacitance register. Joint equilibration
means one weighted mean over the declared region. The overlap masses decide whether
it has the same endpoint as taking the two averages in order.
-/

namespace Max.ContactHeatBatchReset

open ContactHeatReset
open scoped BigOperators

set_option autoImplicit false

noncomputable section

/-- Every group labels at least one physical capacitor. -/
structure Partition (N G : Type*) where
  group : N → G
  onto : Function.Surjective group

variable {N A B : Type*} [Fintype N]

namespace Partition

variable [DecidableEq A] (p : Partition N A)

def groupSum (x : N → ℝ) (a : A) : ℝ :=
  ∑ i ∈ Finset.univ.filter (fun i => p.group i = a), x i

def groupMean (c v : N → ℝ) (a : A) : ℝ :=
  p.groupSum (fun i => c i * v i) a / p.groupSum c a

def reset (c v : N → ℝ) : N → ℝ := fun i => p.groupMean c v (p.group i)

theorem reset_sub (c v u : N → ℝ) : p.reset c (v - u) = p.reset c v - p.reset c u := by
  funext i
  simp only [reset, groupMean, groupSum, Pi.sub_apply, mul_sub, Finset.sum_sub_distrib, sub_div]

theorem groupMass_pos (c : N → ℝ) (hc : ∀ i, 0 < c i) (a : A) : 0 < p.groupSum c a := by
  obtain ⟨i, hi⟩ := p.onto a
  exact Finset.sum_pos (fun j _ => hc j) ⟨i, by simp [hi]⟩

private theorem groupSum_mul (x : N → ℝ) (z : A → ℝ) (a : A) :
    p.groupSum (fun i => x i * z (p.group i)) a = p.groupSum x a * z a := by
  unfold groupSum
  rw [Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro i hi
  change x i * z (p.group i) = x i * z a
  rw [(Finset.mem_filter.mp hi).2]

private theorem groupSum_reset (c v : N → ℝ) (hc : ∀ i, 0 < c i) (a : A) :
    p.groupSum (fun i => c i * p.reset c v i) a = p.groupSum (fun i => c i * v i) a := by
  change p.groupSum (fun i => c i * p.groupMean c v (p.group i)) a = _
  rw [p.groupSum_mul, groupMean, mul_comm, div_mul_cancel₀ _ (p.groupMass_pos c hc a).ne']

private theorem reset_groupValues (c : N → ℝ) (hc : ∀ i, 0 < c i) (z : A → ℝ) :
    p.reset c (z ∘ p.group) = z ∘ p.group := by
  funext i
  change p.groupSum (fun j => c j * z (p.group j)) (p.group i) / p.groupSum c (p.group i) =
    z (p.group i)
  rw [p.groupSum_mul, mul_comm, mul_div_cancel_right₀ _ (p.groupMass_pos c hc _).ne']

variable [Fintype A]

private theorem sum_groupSum (x : N → ℝ) : ∑ a, p.groupSum x a = ∑ i, x i :=
  Finset.sum_fiberwise Finset.univ p.group x

theorem charge_conserved (c v : N → ℝ) (hc : ∀ i, 0 < c i) :
    totalCharge c (p.reset c v) = totalCharge c v := by
  unfold totalCharge
  rw [← p.sum_groupSum (fun i => c i * p.reset c v i),
    ← p.sum_groupSum (fun i => c i * v i)]
  exact Finset.sum_congr rfl fun a _ => p.groupSum_reset c v hc a

/-- Electrical loss is the stored energy of the discarded voltage deviations. -/
theorem energyDrop_eq (c v : N → ℝ) (hc : ∀ i, 0 < c i) :
    energyDrop c v (p.reset c v) = storedEnergy c (fun i => v i - p.reset c v i) := by
  let r := p.reset c v
  have hResidual (a : A) : p.groupSum (fun i => c i * (v i - r i)) a = 0 := by
    change p.groupSum (fun i => c i * (v i - p.reset c v i)) a = 0
    simp only [groupSum, mul_sub, Finset.sum_sub_distrib]
    exact sub_eq_zero.mpr (p.groupSum_reset c v hc a).symm
  have hOrth : ∑ i, (c i * (v i - r i)) * r i = 0 := by
    rw [← p.sum_groupSum]
    have hTerm (a : A) :
        p.groupSum (fun i => (c i * (v i - r i)) * r i) a = 0 := by
      change p.groupSum (fun i => (c i * (v i - r i)) * p.groupMean c v (p.group i)) a = 0
      rw [p.groupSum_mul, hResidual, zero_mul]
    simp [hTerm]
  have hSquares : (∑ i, c i * (v i) ^ 2) =
      (∑ i, c i * (r i) ^ 2) + ∑ i, c i * (v i - r i) ^ 2 := by
    calc
      _ = ∑ i, (c i * (r i) ^ 2 + c i * (v i - r i) ^ 2 + 2 * (c i * (v i - r i) * r i)) := by
        apply Finset.sum_congr rfl
        intro i _
        ring
      _ = _ := by rw [Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.mul_sum,
        hOrth, mul_zero, add_zero]
  change (∑ i, c i * (v i) ^ 2) / 2 - (∑ i, c i * (r i) ^ 2) / 2 =
    (∑ i, c i * (v i - r i) ^ 2) / 2
  rw [hSquares]
  ring

theorem passive (c v : N → ℝ) (hc : ∀ i, 0 < c i) : PassiveReset c v (p.reset c v) := by
  refine ⟨p.charge_conserved c v hc, sub_nonneg.mp ?_⟩
  change 0 ≤ energyDrop c v (p.reset c v)
  rw [p.energyDrop_eq c v hc]
  exact div_nonneg (Finset.sum_nonneg fun i _ => mul_nonneg (hc i).le (sq_nonneg _)) (by norm_num)

end Partition

variable [DecidableEq A] [DecidableEq B] (rows : Partition N A) (cols : Partition N B)

/-- The capacity in one intersection of the two physical partitions. -/
def overlapMass (c : N → ℝ) (a : A) (b : B) : ℝ :=
  ∑ i ∈ Finset.univ.filter (fun i => rows.group i = a ∧ cols.group i = b), c i

/-- Cross-products for one declared joint region with positive capacitances. -/
def Compatible (c : N → ℝ) : Prop :=
  ∀ a b, overlapMass rows cols c a b * (∑ i, c i) = rows.groupSum c a * cols.groupSum c b

theorem compatible_swap (c : N → ℝ) (h : Compatible rows cols c) : Compatible cols rows c := by
  intro b a
  simpa only [overlapMass, and_comm, mul_comm (cols.groupSum c b)] using h a b

variable [Fintype B]

private theorem reset_groupValues_apply (c : N → ℝ) (z : B → ℝ) (i : N) :
    rows.reset c (z ∘ cols.group) i =
      (∑ b, overlapMass rows cols c (rows.group i) b * z b) / rows.groupSum c (rows.group i) := by
  unfold Partition.reset Partition.groupMean Partition.groupSum overlapMass
  congr 1
  rw [← Finset.sum_fiberwise (Finset.univ.filter (fun j => rows.group j = rows.group i)) cols.group
    (fun j => c j * (z ∘ cols.group) j)]
  apply Finset.sum_congr rfl
  intro b _
  rw [Finset.sum_mul, Finset.filter_filter]
  apply Finset.sum_congr rfl
  intro j hj
  rw [Function.comp_apply, (Finset.mem_filter.mp hj).2.2]

private theorem mean_groupValues (c : N → ℝ) (z : B → ℝ) :
    ContactHeatRC.mean c (z ∘ cols.group) = (∑ b, cols.groupSum c b * z b) / ∑ i, c i := by
  unfold ContactHeatRC.mean
  rw [← cols.sum_groupSum (fun i => c i * (z ∘ cols.group) i)]
  congr 1
  exact Finset.sum_congr rfl fun b _ => cols.groupSum_mul c z b

private theorem reset_groupValues_eq_mean_iff [Nonempty N] (c : N → ℝ) (hc : ∀ i, 0 < c i) :
    (∀ z i, rows.reset c (z ∘ cols.group) i = ContactHeatRC.mean c (z ∘ cols.group)) ↔
      Compatible rows cols c := by
  have ht : 0 < ∑ i, c i := Finset.sum_pos (fun j _ => hc j) Finset.univ_nonempty
  constructor
  · intro same a b
    obtain ⟨i, hi⟩ := rows.onto a
    have h := same (fun k => if k = b then 1 else 0) i
    rw [reset_groupValues_apply, mean_groupValues, hi] at h
    have hDiv : overlapMass rows cols c a b / rows.groupSum c a =
        cols.groupSum c b / (∑ j, c j) := by
      simpa [mul_ite] using h
    simpa only [mul_comm (cols.groupSum c b)] using
      (div_eq_div_iff (rows.groupMass_pos c hc a).ne' ht.ne').mp hDiv
  · intro h z i
    rw [reset_groupValues_apply, mean_groupValues, Finset.sum_div, Finset.sum_div]
    apply Finset.sum_congr rfl
    intro b _
    have hDiv : overlapMass rows cols c (rows.group i) b / rows.groupSum c (rows.group i) =
        cols.groupSum c b / (∑ j, c j) :=
      (div_eq_div_iff (rows.groupMass_pos c hc _).ne' ht.ne').mpr (by
        simpa only [mul_comm (rows.groupSum c (rows.group i))] using h (rows.group i) b)
    rw [mul_div_right_comm, hDiv, mul_div_right_comm]

/-- The two-stage endpoint equals joint equilibration for every voltage exactly when the
intersection masses factor against the two group masses. -/
theorem sequential_eq_joint_iff [Nonempty N] (c : N → ℝ) (hc : ∀ i, 0 < c i) :
    (∀ v i, rows.reset c (cols.reset c v) i = ContactHeatRC.mean c v) ↔
      Compatible rows cols c := by
  rw [← reset_groupValues_eq_mean_iff rows cols c hc]
  constructor
  · intro h z i
    simpa only [cols.reset_groupValues c hc z] using h (z ∘ cols.group) i
  · intro h v i
    calc
      _ = ContactHeatRC.mean c (cols.reset c v) := h (cols.groupMean c v) i
      _ = ContactHeatRC.mean c v := by
        unfold ContactHeatRC.mean
        change totalCharge c (cols.reset c v) / (∑ j, c j) = totalCharge c v / (∑ j, c j)
        rw [cols.charge_conserved c v hc]

variable [Fintype A]

theorem both_orders_eq_joint_iff [Nonempty N] (c : N → ℝ) (hc : ∀ i, 0 < c i) :
    (∀ v, rows.reset c (cols.reset c v) = (fun _ => ContactHeatRC.mean c v) ∧
      cols.reset c (rows.reset c v) = (fun _ => ContactHeatRC.mean c v)) ↔
      Compatible rows cols c := by
  rw [← sequential_eq_joint_iff rows cols c hc]
  constructor
  · intro h v i
    exact congrFun (h v).1 i
  · intro h v
    have hCompat := (sequential_eq_joint_iff rows cols c hc).mp h
    have hReverse := (sequential_eq_joint_iff cols rows c hc).mpr
      (compatible_swap rows cols c hCompat)
    exact ⟨funext (h v), funext (hReverse v)⟩

/-- Total reset loss telescopes when the batch preserves the endpoint. -/
theorem sequential_loss_eq_joint [Nonempty N] (c v : N → ℝ) (hc : ∀ i, 0 < c i)
    (h : Compatible rows cols c) :
    energyDrop c v (cols.reset c v) + energyDrop c (cols.reset c v) (rows.reset c (cols.reset c v)) =
      energyDrop c v (fun _ => ContactHeatRC.mean c v) := by
  rw [((both_orders_eq_joint_iff rows cols c hc).mpr h v).1]
  unfold energyDrop
  ring

/-- With a common endpoint, taking the row reset first adds exactly the energy
of the residual discarded by both resets to the loss attributed to rows. -/
theorem row_loss_order_gap (c v : N → ℝ) (hc : ∀ i, 0 < c i)
    (same : rows.reset c (cols.reset c v) = cols.reset c (rows.reset c v)) :
    energyDrop c v (rows.reset c v) -
      energyDrop c (cols.reset c v) (rows.reset c (cols.reset c v)) =
    storedEnergy c ((v - cols.reset c v) - rows.reset c (v - cols.reset c v)) := by
  have mixed :
      rows.reset c (v - cols.reset c v) = rows.reset c v - cols.reset c (rows.reset c v) := by
    rw [rows.reset_sub, same]
  calc
    _ = energyDrop c v (cols.reset c v) -
        energyDrop c (rows.reset c v) (cols.reset c (rows.reset c v)) := by
      rw [same]
      unfold energyDrop
      ring
    _ = energyDrop c (v - cols.reset c v) (rows.reset c (v - cols.reset c v)) := by
      rw [cols.energyDrop_eq c v hc, cols.energyDrop_eq c (rows.reset c v) hc, mixed]
      rfl
    _ = _ := rows.energyDrop_eq c (v - cols.reset c v) hc

theorem row_loss_order_independent_iff (c v : N → ℝ) (hc : ∀ i, 0 < c i)
    (same : rows.reset c (cols.reset c v) = cols.reset c (rows.reset c v)) :
    energyDrop c v (rows.reset c v) =
      energyDrop c (cols.reset c v) (rows.reset c (cols.reset c v)) ↔
    rows.reset c (v - cols.reset c v) = v - cols.reset c v := by
  rw [← sub_eq_zero, row_loss_order_gap rows cols c v hc same]
  let u := (v - cols.reset c v) - rows.reset c (v - cols.reset c v)
  change storedEnergy c u = 0 ↔ _
  constructor
  · intro zero
    have hSum : ∑ i, c i * (u i) ^ 2 = 0 := by
      simpa [storedEnergy] using zero
    have hTerms := (Finset.sum_eq_zero_iff_of_nonneg
      (fun i _ => mul_nonneg (hc i).le (sq_nonneg (u i)))).mp hSum
    funext i
    have h := (mul_eq_zero.mp (hTerms i (Finset.mem_univ i))).resolve_left (hc i).ne'
    have hu : u i = 0 := sq_eq_zero_iff.mp h
    exact (sub_eq_zero.mp hu).symm
  · intro fixed
    simp [u, fixed, storedEnergy]

end

end Max.ContactHeatBatchReset

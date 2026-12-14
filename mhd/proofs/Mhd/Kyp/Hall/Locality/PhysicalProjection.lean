import Mhd.Kyp.Hall.Locality.PhysicalKernel

/-!
# Reflection and parity projection

The two averages commute. A projected kernel couples like channel types
at even displacements and unlike types at odd displacements. Its reversal
is respectively symmetric or antisymmetric.
-/

namespace Mhd.Kyp.Hall.Model.Cycle.Physical
noncomputable section

open Mhd.HallCycle Matrix

variable {m R : ℕ} [NeZero (2*m)] {K D : Kernel m} {l : ℝ}

structure Matched (K : Kernel m) : Prop where
  support : ∀ a b t, sign a * sign b ≠ alt t → K a b t = 0
  reverse : ∀ a b t, K a b (-t) = sign a * sign b * K a b t

private def avg (K D : Kernel m) : Kernel m := fun a b t => (K a b t + D a b t)/2

private theorem Feasible.avg (h : Feasible K l) (g : Feasible D l) :
    Feasible (Physical.avg K D) l := by
  intro w i hi
  obtain ⟨hs,hp⟩ := h w i hi
  obtain ⟨ht,hq⟩ := g w i hi
  have e : symbol (Physical.avg K D) w i =
      (1/2 : ℝ) • (symbol K w i + symbol D w i) := by
    ext a b
    simp only [symbol,Physical.avg,Matrix.of_apply,Matrix.smul_apply,Matrix.add_apply,
      smul_eq_mul,← Finset.sum_add_distrib,Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ => by ring
  rw [e]
  refine ⟨(hs.add ht).smul _,?_⟩
  intro x
  have p := hp x
  have q := hq x
  simp only [modePerformance,smul_mulVec,add_mulVec,smul_dotProduct,add_dotProduct,
    Pi.smul_apply,Pi.add_apply,smul_eq_mul] at p q ⊢
  linarith only [p,q,sq_nonneg ((symbol K w i *ᵥ x) 2-(symbol D w i *ᵥ x) 2),
    sq_nonneg ((symbol K w i *ᵥ x) 3-(symbol D w i *ᵥ x) 3)]

theorem dist_diff (a b : Fin 4) (i j : Site m) :
    distance (m := m) (a,i) (b,j) = distance (m := m) (a,0) (b,j-i) := by
  simp only [distance,Fin.val_zero,Fin.val_sub]
  by_cases h : j.val < i.val
  · rw [Nat.mod_eq_of_lt (by omega)]
    omega
  rw [Nat.mod_eq_sub_mod (by omega),Nat.mod_eq_of_lt (by omega)]
  omega

private theorem Local.avg (h : Local R K) (g : Local R D) : Local R (Physical.avg K D) := by
  intro a b t ht
  simp [Physical.avg,h _ _ _ ht,g _ _ _ ht]

private theorem Local.parity (h : Local R K) : Local R (Physical.parity K) := by
  intro a b t ht
  simp [Physical.parity,h _ _ _ ht]

private theorem Local.reflection (h : Local R K) : Local R (Physical.reflection K) := by
  intro a b t ht
  have e : R < distance (m := m) (a,0) (b,-t) := by
    rw [← zero_sub,← dist_diff]
    simpa only [distance,add_comm] using ht
  simp [Physical.reflection,h _ _ _ e]

private theorem matched (K : Kernel m) :
    Matched (avg (avg K (reflection K)) (parity (avg K (reflection K)))) := by
  have sq (a b) : (sign a * sign b)^2 = 1 := by
    unfold sign
    split_ifs <;> norm_num
  constructor
  · intro a b t ht
    have e : sign a * sign b * alt t = -1 := by
      unfold sign alt at ht ⊢
      split_ifs at ht ⊢ <;> norm_num at *
    simp only [avg,parity,e]
    ring
  intro a b t
  have rev : avg K (reflection K) a b (-t) = sign a * sign b * avg K (reflection K) a b t := by
    simp only [avg,reflection,neg_neg]
    linear_combination -K a b (-t)/2 * sq a b
  rw [avg,parity,rev,alt_neg]
  conv_rhs => rw [avg,parity]
  ring

theorem projected (hm : 3 ≤ m) {B : Storage m} (hr : Radius R B) (hs : LiveSymm B)
    (hw : Weak 0 l B) : ∃ K : Kernel m, Local R K ∧ Matched K ∧ Feasible K l := by
  obtain ⟨A,hA,h⟩ := kernel_of_weak hm hr hs hw
  have r := hA.avg hA.reflection
  have f := h.avg h.reflection
  exact ⟨_,r.avg r.parity,matched A,f.avg f.parity⟩

end
end Mhd.Kyp.Hall.Model.Cycle.Physical

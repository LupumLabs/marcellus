import Max.Hypotheses.PolyMax.Challenge.Record.Adaptive.Persist
import Max.Hypotheses.PolyMax.Challenge.Record.Entire

/-! # One adaptive root and a maximizer's worth of failures

The newborn gains at one bit. At every other equilibrium even the
operator norm is too small for the prescribed gap exponent, simultaneously
for every possible center.
-/

namespace Max.Hypotheses.PolyMax.Challenge.Record

open Electrostatics Conditioned Set

set_option autoImplicit false
noncomputable section

variable {n m L : ℕ} {p : Fin n → Space} {q : Fin n → ℝ} {x : Space}
    {i j : Fin n} {δ ε τ : ℝ}

def FlatOp (p : Fin n → Space) (q : Fin n → ℝ) (L : ℕ) (x : Space) : Prop :=
  Equilibrium p q x ∧ ∀ j, ‖fderiv ℝ (field p q) x‖ <
    (theta p x j / 2)^L * Conditioned.slope p q x

theorem Pair.flatOp (h : Pair ε p q x i j) (hit : Equilibrium p q x)
    (pos : 0 < ε) (gap : GapFloor p x L ε) : FlatOp p q L x := by
  refine ⟨hit,fun l => ?_⟩
  have le : mass p q x i ≤ Conditioned.slope p q x := by
    simp only [Conditioned.slope,dist_eq_norm,mass]
    exact Finset.single_le_sum (f := fun k => |q k| / ‖x-p k‖^3)
      (fun k _ => by positivity) (Finset.mem_univ i)
  obtain ⟨k,ne,high⟩ := gap l
  have h₁ := dist_pos.mpr ne
  have h₂ := dist_pos.mpr (hit.1 l)
  have upper := pow_le_pow_left₀ (by positivity)
    (div_le_div_of_nonneg_right (ratio_le_theta p x l k) (by norm_num : (0:ℝ) ≤ 2)) L
  rw [fderiv_field hit.1]
  exact h.left.weak.trans_le (mul_le_mul (high.le.trans upper) le
    (by unfold mass; positivity) (pos.le.trans (high.le.trans upper)))

theorem FlatOp.ultraFlat (h : FlatOp p q L x) : UltraFlat p q L x := by
  let e : Space := EuclideanSpace.single 0 (1:ℝ)
  have he : ‖e‖ = 1 := by simp [e]
  exact ⟨h.1,e,he,fun k => lt_of_le_of_lt
    (by simpa only [he,mul_one] using (fderiv ℝ (field p q) x).le_opNorm e) (h.2 k)⟩

theorem FlatOp.not_adaptive (h : FlatOp p q L x) {k : ℕ} (le : k ≤ L) :
    ¬ Adaptive p q k x := by
  obtain ⟨_,v,hv,bad⟩ := h.ultraFlat
  rintro ⟨_,j,pos,gain⟩
  have small : theta p x j / 2 ≤ 1 :=
    (div_le_one_of_le₀ ((theta_le_one p x j).trans one_le_two) zero_le_two)
  have bound := pow_le_pow_of_le_one (div_nonneg pos.le zero_le_two) small le
  have a := gain v
  rw [hv,mul_one] at a
  have hs : 0 ≤ Conditioned.slope p q x :=
    Finset.sum_nonneg fun _ _ => div_nonneg (abs_nonneg _) (pow_nonneg dist_nonneg _)
  exact (bad j).not_ge ((mul_le_mul_of_nonneg_right bound hs).trans a)

/-- Explicit enumeration of both parts of the full equilibrium set. -/
def Sharp (p : Fin n → Space) (q : Fin n → ℝ) (L m : ℕ) : Prop :=
  ∃ (z : Space) (y : Fin m → Space), Adaptive p q 1 z ∧ Function.Injective y ∧
    (∀ k, FlatOp p q L (y k)) ∧ equilibria q p = insert z (range y)

theorem Exhaustive.mono [NeZero n] {v : Fin m → Space} (all : Exhaustive ε τ p q i j v)
    (le : ε ≤ δ) : Exhaustive δ τ p q i j v :=
  ⟨⟨all.injective,all.roots,fun k => (all.pairs k).mono le,all.together⟩,all.all⟩

theorem sharp_of_inherited [NeZero n] (hp : Function.Injective p) (prec : 1 ≤ L)
    (pos : 0 < ε) {v : Fin (m+1) → Space} (all : Exhaustive ε τ p q i j v)
    (old : Inherited p q L ε m) {z : Space} (root : Nondegenerate p q z)
    (ahead : Ahead p q z i j) : Sharp p q L m := by
  obtain ⟨y,inj,info⟩ := old
  have pass := ahead.adaptive hp root.1
  have fail (k) : FlatOp p q L (y k) := by
    have hit := (info k).1.1
    obtain ⟨b,eq⟩ := all.equilibria_eq ▸ (mem_iff.mpr hit : y k ∈ equilibria q p)
    exact (show Pair ε p q (y k) i j from eq ▸ all.pairs b).flatOp hit pos (info k).2
  have fresh : z ∉ range y := by
    rintro ⟨k,rfl⟩
    exact (fail k).not_adaptive prec pass
  refine ⟨z,y,pass,inj,fail,Eq.symm (((finite_range y).insert z).eq_of_subset_of_encard_le
    (insert_subset (mem_iff.mpr root.1) (range_subset_iff.mpr fun k => mem_iff.mpr (fail k).1)) ?_)⟩
  rw [all.count,encard_insert_of_notMem fresh,← Set.image_univ,inj.encard_image,Set.encard_univ]
  simp

/-- Prescribed precision, angular tolerance, component level and coefficient
cutoff, all chosen before the integer record is constructed. -/
theorem adaptive_entire (hn : 0 < n) (h L : ℕ) (prec : 1 ≤ L)
    (ang : 0 < δ) (low : 0 < τ) :
    ∃ (a : Fin (n+1) → Space) (r : Fin (n+1) → ℝ) (v : Fin (maxCount n+1) → Space),
      Integral h a r ∧ Exhaustive δ τ a r 0 (Fin.succ ⟨0,hn⟩) v ∧
      Minimal (n+1) (maxCount n+1) ∧ Sharp a r L (maxCount n) := by
  obtain ⟨C,pass,gp,_,mass,size⟩ := maxCount_certified 0 hn
  obtain ⟨w,inj,roots⟩ := pass.roots
  have eq : {x | Equilibrium (sites C) (charges C) x} = equilibria (charges C) (sites C) :=
    Set.ext fun _ => mem_iff.symm
  have card : {x | Equilibrium (sites C) (charges C) x}.ncard = maxCount n := by
    rw [eq,Set.ncard,size,ENat.toNat_coe]
  obtain ⟨a,r,v,ε,int,pos,small,full,old,z,new,ahead⟩ :=
    pattern gp.injective gp.active mass gp.nondegenerate inj roots card ⟨0,hn⟩ h L ang low
  exact ⟨_,_,_,int,full.mono small.le,minimal (Nat.lt_succ_self _),
    sharp_of_inherited int.1.injective prec pos full old new ahead⟩

end
end Max.Hypotheses.PolyMax.Challenge.Record

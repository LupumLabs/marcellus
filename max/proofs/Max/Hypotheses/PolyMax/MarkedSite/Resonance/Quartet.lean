import Max.Hypotheses.PolyMax.MarkedSite.Freezing.Weights
import Max.Hypotheses.PolyMax.MarkedSite.Resonance.Phase
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-! # A real charge test for four sites

The real affine and second-moment relation on four distinct sites,
if present, is unique up to scale and has two entries of each sign.
A complex cube-root cancellation then implies the single real one.
-/

namespace Max.Hypotheses.PolyMax.MarkedSite

open Electrostatics Electrostatics.SevenSystem

set_option autoImplicit false
noncomputable section

variable {ι : Type*} [Fintype ι] {p : ι → Space} {q : ι → ℝ}
  {A : Finset ι} {w : ι → ℂ} {b : ι → ℝ}

namespace Resonance

/-- The signed real cube root. -/
def root (a : ℝ) : ℝ :=
  if 0 ≤ a then a ^ ((3:ℝ)⁻¹) else -((-a) ^ ((3:ℝ)⁻¹))

theorem root_cube (a : ℝ) : root a ^ 3 = a := by
  unfold root
  split
  next h => simpa using Real.rpow_inv_natCast_pow h (by decide : (3:ℕ) ≠ 0)
  next h =>
    rw [Odd.neg_pow (by decide : Odd 3)]
    simpa using congrArg Neg.neg
      (Real.rpow_inv_natCast_pow (neg_nonneg.mpr (le_of_not_ge h)) (by decide : (3:ℕ) ≠ 0))

theorem root_of_cube (a : ℝ) : root (a ^ 3) = a :=
  (Odd.strictMono_pow (R := ℝ) (by decide : Odd 3)).injective (root_cube _)

theorem root_mul (a b : ℝ) : root (a*b) = root a * root b := by
  apply (Odd.strictMono_pow (R := ℝ) (by decide : Odd 3)).injective
  dsimp only
  rw [mul_pow,root_cube,root_cube,root_cube]

theorem complexify_real (hb : b ∈ zeroRelations p) :
    (fun i => (b i : ℂ)) ∈ relations p :=
  ⟨by simpa using hb,(zeroRelations p).zero_mem⟩

/-- No proper subset of a quartet supports a nonzero relation. -/
theorem all_four (hp : Function.Injective p) (size : A.card = 4)
    (hw : w ∈ relations p) (ne : w ≠ 0) (sub : ∀ i, i ∉ A → w i = 0) :
    ∀ i, w i ≠ 0 ↔ i ∈ A := by
  let B := Finset.univ.filter fun i => w i ≠ 0
  have incl : B ⊆ A := fun i hi => by_contra fun out => (Finset.mem_filter.mp hi).2 (sub i out)
  have eq := Finset.eq_of_subset_of_card_le incl (size.le.trans (support_four hp hw ne))
  intro i
  rw [← eq]
  simp [B]

theorem proportional (hp : Function.Injective p) (size : A.card = 4)
    (hw : w ∈ relations p) (exactly : ∀ i, w i ≠ 0 ↔ i ∈ A)
    {v : ι → ℂ} (hv : v ∈ relations p) (sub : ∀ i, i ∉ A → v i = 0) :
    ∃ c : ℂ, v = c • w := by
  obtain ⟨j,hj⟩ := Finset.card_pos.mp (show 0 < A.card by omega)
  let c := v j / w j
  refine ⟨c,sub_eq_zero.mp ?_⟩
  by_contra ne
  have all := all_four hp size ((relations p).sub_mem hv ((relations p).smul_mem c hw))
    ne (fun i out => by
      have zero : w i = 0 := by_contra fun h => out ((exactly i).mp h)
      simp [sub i out,zero])
  exact (all j).mpr hj (by simp only [Pi.sub_apply,Pi.smul_apply,smul_eq_mul,c,
    div_mul_cancel₀ _ ((exactly j).mpr hj),sub_self])

/-- Testing the squared-distance relation at the fourth point rules
out three entries of the same strict sign. -/
theorem few (hp : Function.Injective p) (size : A.card = 4)
    (hb : b ∈ zeroRelations p) (sub : ∀ i, i ∉ A → b i = 0)
    (t : ℝ) (i j k : ι) (ij : i ≠ j) (ik : i ≠ k) (jk : j ≠ k)
    (hi : 0 < t * b i) (hj : 0 < t * b j) (hk : 0 < t * b k) : False := by
  classical
  let B : Finset ι := {i,j,k}
  have incl : B ⊆ A := by
    have mem (l) (h : 0 < t * b l) : l ∈ A := by
      by_contra out
      simp [sub l out] at h
    exact Finset.insert_subset (mem i hi) (Finset.insert_subset (mem j hj)
      (Finset.singleton_subset_iff.mpr (mem k hk)))
  have card : B.card = 3 := Finset.card_eq_three.mpr ⟨i,j,k,ij,ik,jk,rfl⟩
  obtain ⟨l,hl,out⟩ := Finset.exists_mem_notMem_of_card_lt_card (show B.card < A.card by omega)
  have all : insert l B = A := Finset.eq_of_subset_of_card_le (Finset.insert_subset hl incl)
    (by rw [Finset.card_insert_of_notMem out,card,size])
  have nz : l ≠ i := fun eq => out (by simp [eq,B])
  have pos : 0 < ∑ m, t * b m * dist (p l) (p m) ^ 2 := by
    apply Finset.sum_pos' _ ⟨i,Finset.mem_univ _,mul_pos hi
      (pow_pos (dist_pos.mpr (hp.ne nz)) _)⟩
    intro m _
    by_cases hm : m ∈ A
    · rw [← all] at hm
      simp only [B,Finset.mem_insert,Finset.mem_singleton] at hm
      rcases hm with rfl|rfl|rfl|rfl
      · simp
      · exact mul_nonneg hi.le (sq_nonneg _)
      · exact mul_nonneg hj.le (sq_nonneg _)
      · exact mul_nonneg hk.le (sq_nonneg _)
    simp [sub m hm]
  simp only [mul_assoc,← Finset.mul_sum,hb.2 (p l),mul_zero,lt_self_iff_false] at pos

end Resonance

open Resonance

/-- The real relation used by the charge test is nonzero at all four sites. -/
theorem ChargedRound.real_relation (h : ChargedRound p q A) (hp : Function.Injective p)
    (size : A.card = 4) : ∃ b ∈ zeroRelations p, ∀ i, b i ≠ 0 ↔ i ∈ A := by
  obtain ⟨w,hw,sup,_⟩ := h.balance
  obtain ⟨j,hj⟩ := Finset.card_pos.mp (show 0 < A.card by omega)
  have part : ∃ b ∈ zeroRelations p, b j ≠ 0 ∧ ∀ i, i ∉ A → b i = 0 := by
    have out (i) (hi : i ∉ A) : w i = 0 := by_contra fun ne => hi ((sup i).mp ne)
    by_cases re : (w j).re = 0
    · exact ⟨_,hw.2,fun im => (sup j).mpr hj (Complex.ext re im),
        fun i hi => by simp [out i hi]⟩
    exact ⟨_,hw.1,re,fun i hi => by simp [out i hi]⟩
  obtain ⟨b,hb,nz,out⟩ := part
  have exact' := all_four hp size (complexify_real hb)
    (fun eq => Complex.ofReal_ne_zero.mpr nz (congrFun eq j)) (fun i hi => by simp [out i hi])
  exact ⟨b,hb,fun i => by simpa using exact' i⟩

/-- Any supplied relation may be used, without selecting a normalization. -/
theorem ChargedRound.cube_sum (h : ChargedRound p q A) (hp : Function.Injective p)
    (size : A.card = 4) (hb : b ∈ zeroRelations p) (sub : ∀ i, i ∉ A → b i = 0) :
    ∑ i, root (q i ^ 2 * b i) = 0 := by
  obtain ⟨w,hw,sup,z,cube,zero⟩ := h.balance
  obtain ⟨c,hc⟩ := proportional hp size hw sup (complexify_real hb)
    (fun i hi => by simp [sub i hi])
  obtain ⟨a,ha⟩ := IsAlgClosed.exists_pow_nat_eq c (by decide : 0 < (3:ℕ))
  have power (i) : (a * z i)^3 = ((q i ^ 2 * b i : ℝ) : ℂ) := by
    have eq : (b i : ℂ) = c * w i := congrFun hc i
    rw [Complex.ofReal_mul,Complex.ofReal_pow,eq,mul_pow,cube,ha]
    ring
  have sum : ∑ i, a * z i = 0 := by rw [← Finset.mul_sum,zero,mul_zero]
  have pos (t : ℝ) (i) (hi : 0 < t * (q i ^ 2 * b i)) : 0 < t * b i := by
    rw [mul_left_comm] at hi
    exact pos_of_mul_pos_right hi (sq_nonneg _)
  obtain ⟨v,hv,small⟩ := real_roots power sum fun t i j k ij ik jk hi hj hk =>
    few hp size hb sub t i j k ij ik jk (pos t i hi) (pos t j hj) (pos t k hk)
  exact (Finset.sum_congr rfl fun i _ => by rw [← hv i,root_of_cube]).trans small

end
end Max.Hypotheses.PolyMax.MarkedSite

import Max.Hypotheses.PolyMax.Scratch.Resolution.BranchBinaryWeighted

/-! # Anisotropic normalization of a signed sample

Write v as a coordinate contraction of w. A bound on all w moments
implies the same bound for v. Multiplication costs also transfer from
v to w, by absorbing the tested w monomial into the signed weights.
The two transfers let the local Taylor and atom isolation estimates
stay in their original isotropic coordinates.
-/

namespace Max.Hypotheses.PolyMax.Scratch.Resolution.BranchHarmonicScale

open BranchFlatMoment BranchFlatCost BranchBinaryRank HeightMomentIsolation
open Electrostatics LiftProject Finset

set_option autoImplicit false
noncomputable section

variable {ι : Type} [Fintype ι] {v w : ι → Space} {u f : ι → ℝ} {M D R : ℝ}
variable {m n : ℕ} {p : Fin n → Space} {q : Fin n → ℝ} {c : Space}

/-- Each original coordinate is a fixed contraction of the enlarged one. -/
def Compression (v w : ι → Space) :=
  ∃ a : Fin 3 → ℝ, (∀ k, |a k| ≤ 1) ∧ ∀ i k, v i k = a k * w i k

omit [Fintype ι] in
theorem Compression.box (s : Compression v w) (b : UnitBox w) : UnitBox v := by
  obtain ⟨a,le,eq⟩ := s
  intro i k
  rw [eq,abs_mul]
  exact (mul_le_of_le_one_left (abs_nonneg _) (le k)).trans (b i k)

theorem Compression.profile (s : Compression v w) (b : Profile w u M) :
    Profile v u M := by
  obtain ⟨a,le,eq⟩ := s
  intro d
  have value : moment v u d = (∏ k, a k ^ d k) * moment w u d := by
    rw [moment,moment,mul_sum]
    refine sum_congr rfl fun i _ => ?_
    simp only [mon,eq,mul_pow,prod_mul_distrib]
    ring
  rw [value,abs_mul]
  refine (mul_le_of_le_one_left (abs_nonneg _) ?_).trans (b d)
  rw [Finset.abs_prod]
  refine prod_le_one (fun _ _ => abs_nonneg _) fun k _ => ?_
  rw [abs_pow]
  exact pow_le_one₀ (abs_nonneg _) (le k)

theorem Compression.cost (s : Compression v w) (bound : Cost v f D) : Cost w f D := by
  refine ⟨bound.pos,?_⟩
  intro u M pos all d
  have shifted : Profile w (fun i => u i * mon d (w i)) M := by
    intro k
    simpa only [moment,mon_add,mul_assoc] using all (d+k)
  have estimate := bound.control pos (s.profile shifted) 0
  simpa only [moment,mon_zero,mul_one,mul_right_comm _ (mon d _) _] using estimate

/-- The anisotropic rank count uses axial width in w and physical secants in v. -/
theorem weighted (live : ∃ i, q i ≠ 0) (box : UnitBox w) (fit : Fit w)
    (s : Compression v w) (pos : 0 < R) (inj : Function.Injective (point c R v))
    (roots : ∀ i, Equilibrium p q (point c R v i))
    (tiny : ∀ a i, 64*R ≤ dist (point c R v a) (p i))
    {b : ι → ℝ} (large : ∀ i, 1 ≤ b i * |relative p q (point c R v i)|)
    (budget : 2^22 * (∑ i, |w i 0|^m * b i) ≤ 1) : Fintype.card ι ≤ 4*m := by
  have one : Function.Injective w := by
    intro j k eq
    obtain ⟨a,_,ev⟩ := s
    have hit : v j = v k := by ext l; rw [ev,ev,eq]
    exact inj (by simp [point,hit])
  apply BranchBinaryRank.rank one box fit
  intro u M hm hM
  have atom (a : ι) : |u a| ≤ b a * (2^21*M) := by
    have weight := large a
    have nonneg := (pos_of_mul_pos_left (zero_lt_one.trans_le weight) (abs_nonneg _)).le
    have h := isolate live (s.box box) pos inj roots a (tiny a) hm (s.profile hM)
    refine (le_mul_of_one_le_right (abs_nonneg (u a)) weight).trans ?_
    rw [mul_left_comm]
    exact mul_le_mul_of_nonneg_left h nonneg
  refine (sum_le_sum (s := univ) fun i _ => mul_le_mul_of_nonneg_left (atom i)
    (pow_nonneg (abs_nonneg _) m)).trans ?_
  simp only [← mul_assoc,← sum_mul]
  linarith only [mul_le_mul_of_nonneg_right budget hm]

end
end Max.Hypotheses.PolyMax.Scratch.Resolution.BranchHarmonicScale

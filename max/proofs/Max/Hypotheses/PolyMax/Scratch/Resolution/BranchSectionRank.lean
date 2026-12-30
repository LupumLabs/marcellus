import Max.Hypotheses.PolyMax.Scratch.Resolution.BranchHarmonicScale

/-! # A square transverse basis and a weighted univariate tail

Suppose each transverse monomial reduces to a scalar multiple of one
of the d² low monomials, up to an operator of cost at most one half.
Then d² lists of axial moments suffice for the physical determinant
estimate. The coefficients of the reduced monomials need no bound.
-/

namespace Max.Hypotheses.PolyMax.Scratch.Resolution.BranchSectionRank

open BranchFlatMoment BranchFlatCost BranchHarmonicScale HeightMomentIsolation
open Electrostatics LiftProject Finset

set_option autoImplicit false
noncomputable section

variable {ι : Type} [Fintype ι] {v w : ι → Space} {m d n : ℕ}
variable {p : Fin n → Space} {q : Fin n → ℝ} {c : Space} {R : ℝ}

/-- Reduction of one monomial, allowing the zero approximation via r = 0. -/
def Reduces (v : ι → Space) (d a b : ℕ) : Prop :=
  ∃ A < d, ∃ B < d, ∃ r : ℝ,
    Cost v (fun i => v i 1 ^ a * v i 2 ^ b - r * (v i 1 ^ A * v i 2 ^ B)) (1/2)

def Reduced (v : ι → Space) (d : ℕ) : Prop := ∀ a b, Reduces v d a b

theorem low {a b : ℕ} (v : ι → Space) (ha : a < d) (hb : b < d) : Reduces v d a b := by
  refine ⟨a,ha,b,hb,1,?_⟩
  exact ((constant 0 v).mono (by norm_num : |(0:ℝ)| ≤ 1/2)).congr fun _ => by ring

theorem high {a b : ℕ} (hd : 0 < d)
    (h : Cost v (fun i => v i 1 ^ a * v i 2 ^ b) (1/2)) : Reduces v d a b :=
  ⟨0,hd,0,hd,0,h.congr fun _ => by ring⟩

theorem annihilate (v : ι → Space) (many : d^2*m < Fintype.card ι) :
    ∃ u : ι → ℝ, u ≠ 0 ∧ ∀ a < d, ∀ b < d, ∀ k < m,
      ∑ i, u i * (v i 1 ^ a * v i 2 ^ b) * v i 0 ^ k = 0 := by
  let T : (ι → ℝ) →ₗ[ℝ] ((Fin d × Fin d) × Fin m → ℝ) :=
    { toFun := fun u w => ∑ i, u i * (v i 1 ^ w.1.1.val * v i 2 ^ w.1.2.val) * v i 0 ^ w.2.val
      map_add' := by intro a b; ext w; simp [add_mul,sum_add_distrib]
      map_smul' := by intro a b; ext w; simp [mul_sum,mul_assoc] }
  have ne : LinearMap.ker T ≠ ⊥ := by
    apply LinearMap.ker_ne_bot_of_finrank_lt
    simpa only [Module.finrank_pi,Fintype.card_prod,Fintype.card_fin,sq] using many
  obtain ⟨u,h,nz⟩ := Submodule.exists_mem_ne_zero_of_ne_bot ne
  exact ⟨u,nz,fun a ha b hb k hk =>
    congrFun (LinearMap.mem_ker.mp h) ((⟨a,ha⟩,⟨b,hb⟩),⟨k,hk⟩)⟩

theorem rank (inj : Function.Injective v) (box : UnitBox v) (fit : Reduced v d)
    (tail : ∀ (u : ι → ℝ) (M : ℝ), 0 ≤ M → Profile v u M →
      ∑ i, |v i 0|^m * |u i| ≤ M/2) : Fintype.card ι ≤ d^2*m := by
  by_contra! many
  obtain ⟨u,nz,kill⟩ := annihilate v many
  let S := Set.range fun e => |moment v u e|
  have bd : BddAbove S := ⟨_,Set.forall_mem_range.mpr (bounded box u)⟩
  let M := sSup S
  have all : Profile v u M := fun e => le_csSup bd (Set.mem_range_self e)
  have mp : 0 < M := by
    by_contra! no
    exact nz (separate inj (fun e => abs_nonpos_iff.mp ((all e).trans no)))
  suffices M ≤ M/2 by linarith
  apply csSup_le (Set.range_nonempty _)
  rintro _ ⟨e,rfl⟩
  change |moment v u e| ≤ M/2
  rcases lt_or_ge (e 0) m with short|long
  · obtain ⟨a,ha,b,hb,r,cost⟩ := fit (e 1) (e 2)
    have z : ∑ i, u i * (r * (v i 1 ^ a * v i 2 ^ b)) * v i 0 ^ e 0 = 0 := by
      simpa only [mul_zero,mul_sum,mul_left_comm r (u _),mul_assoc] using
        congrArg (r * ·) (kill a ha b hb _ short)
    have step := cost.control mp.le all (Pi.single 0 (e 0))
    simp only [moment,mon_single,mul_sub,sub_mul,sum_sub_distrib,z,sub_zero] at step
    have eq : moment v u e = ∑ i, u i * (v i 1 ^ e 1 * v i 2 ^ e 2) * v i 0 ^ e 0 := by
      unfold moment
      refine sum_congr rfl fun i _ => ?_
      rw [mon,Fin.prod_univ_three]
      ring
    rw [eq]
    linarith only [step]
  refine (abs_sum_le_sum_abs _ _).trans (le_trans ?_ (tail u M mp.le all))
  refine sum_le_sum fun i _ => ?_
  rw [abs_mul,mon,Fin.prod_univ_three,abs_mul,abs_mul,abs_pow,abs_pow,abs_pow,mul_comm]
  have h (j) := pow_le_one₀ (abs_nonneg _) (box i j) (n := e j)
  exact mul_le_mul_of_nonneg_right ((mul_le_of_le_one_right (by positivity) (h 2)).trans
    ((mul_le_of_le_one_right (by positivity) (h 1)).trans
      (pow_le_pow_of_le_one (abs_nonneg _) (box i 0) long))) (abs_nonneg _)

theorem weighted (live : ∃ i, q i ≠ 0) (box : UnitBox w) (fit : Reduced w d)
    (s : Compression v w) (pos : 0 < R) (inj : Function.Injective (point c R v))
    (roots : ∀ i, Equilibrium p q (point c R v i))
    (tiny : ∀ a i, 64*R ≤ dist (point c R v a) (p i))
    {b : ι → ℝ} (large : ∀ i, 1 ≤ b i * |relative p q (point c R v i)|)
    (budget : 2^22 * (∑ i, |w i 0|^m * b i) ≤ 1) : Fintype.card ι ≤ d^2*m := by
  have one : Function.Injective w := by
    intro j k eq
    obtain ⟨a,_,ev⟩ := s
    have hit : v j = v k := by ext l; rw [ev,ev,eq]
    exact inj (by simp [point,hit])
  apply rank one box fit
  intro u M hm hM
  have atom (a : ι) : |u a| ≤ b a * (2^21*M) := by
    have wt := large a
    have bn := (pos_of_mul_pos_left (zero_lt_one.trans_le wt) (abs_nonneg _)).le
    have h := isolate live (s.box box) pos inj roots a (tiny a) hm (s.profile hM)
    refine (le_mul_of_one_le_right (abs_nonneg (u a)) wt).trans ?_
    rw [mul_left_comm]
    exact mul_le_mul_of_nonneg_left h bn
  refine (sum_le_sum (s := univ) fun i _ => mul_le_mul_of_nonneg_left (atom i)
    (pow_nonneg (abs_nonneg _) m)).trans ?_
  simp only [← mul_assoc,← sum_mul]
  linarith only [mul_le_mul_of_nonneg_right budget hm]

end
end Max.Hypotheses.PolyMax.Scratch.Resolution.BranchSectionRank

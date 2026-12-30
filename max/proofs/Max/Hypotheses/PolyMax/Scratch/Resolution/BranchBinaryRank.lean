import Max.Hypotheses.PolyMax.Scratch.Resolution.BranchFlatCost

/-! # Four transverse monomials suffice

When multiplication by yz and y²−z² has small cost, each transverse
monomial agrees modulo a contraction with one of 0, 1, y, z or y².
Only four lists of axial moments need to vanish to reduce the count
to a weighted univariate tail. All costs are for signed measures on a
finite sample. Small pointwise values alone do not give this reduction.
-/

namespace Max.Hypotheses.PolyMax.Scratch.Resolution.BranchBinaryRank

open BranchFlatMoment BranchFlatCost Finset

set_option autoImplicit false
noncomputable section

variable {ι : Type} [Fintype ι] {v : ι → Space} {m : ℕ}

/-- Normalized equations of a binary harmonic cubic on axes 1 and 2. -/
structure Fit (v : ι → Space) : Prop where
  cross : Cost v (fun i => v i 1 * v i 2) (1/4)
  diff : Cost v (fun i => v i 1 ^ 2 - v i 2 ^ 2) (1/4)

def test (j : Fin 4) (x : Space) : ℝ :=
  if j.val = 0 then 1 else if j.val = 1 then x 1 else if j.val = 2 then x 2 else x 1 ^ 2

theorem annihilate (v : ι → Space) (many : 4*m < Fintype.card ι) :
    ∃ u : ι → ℝ, u ≠ 0 ∧ ∀ j, ∀ k < m, ∑ i, u i * test j (v i) * v i 0 ^ k = 0 := by
  let T : (ι → ℝ) →ₗ[ℝ] (Fin 4 × Fin m → ℝ) :=
    { toFun := fun u w => ∑ i, u i * test w.1 (v i) * v i 0 ^ w.2.val
      map_add' := by intro a b; ext w; simp [add_mul,sum_add_distrib]
      map_smul' := by intro a b; ext w; simp [mul_sum,mul_assoc] }
  have ne : LinearMap.ker T ≠ ⊥ := by
    apply LinearMap.ker_ne_bot_of_finrank_lt
    simpa only [Module.finrank_pi,Fintype.card_prod,Fintype.card_fin] using many
  obtain ⟨u,h,nz⟩ := Submodule.exists_mem_ne_zero_of_ne_bot ne
  exact ⟨u,nz,fun j k hk => congrFun (LinearMap.mem_ker.mp h) (j,⟨k,hk⟩)⟩

theorem cubes (fit : Fit v) :
    Cost v (fun i => v i 1 ^ 3) (1/2) ∧ Cost v (fun i => v i 2 ^ 3) (1/2) := by
  constructor
  · refine (((fit.diff.mul (coord v 1)).add
      (fit.cross.mul (coord v 2))).mono (by norm_num : (1/4:ℝ)*1+1/4*1 ≤ 1/2)).congr ?_
    intro i
    ring
  refine (((fit.cross.mul (coord v 1)).sub
    (fit.diff.mul (coord v 2))).mono (by norm_num : (1/4:ℝ)*1+1/4*1 ≤ 1/2)).congr ?_
  intro i
  ring

theorem reduce (fit : Fit v) (a b : ℕ) :
    ∃ f : ι → ℝ, (f = 0 ∨ ∃ j, f = fun i => test j (v i)) ∧
      Cost v (fun i => v i 1 ^ a * v i 2 ^ b - f i) (1/2) := by
  match a,b with
  | a+1,b+1 =>
    refine ⟨0,.inl rfl,?_⟩
    refine (((fit.cross.mul (power v 1 a)).mul (power v 2 b)).mono
      (by norm_num : (1/4:ℝ)*1*1 ≤ 1/2)).congr fun i => ?_
    simp only [Pi.zero_apply,pow_succ]
    ring
  | a+3,0 =>
    refine ⟨0,.inl rfl,?_⟩
    refine ((((cubes fit).1).mul (power v 1 a)).mono
      (by norm_num : (1/2:ℝ)*1 ≤ 1/2)).congr fun i => ?_
    simp only [Pi.zero_apply,pow_add]
    ring
  | 0,b+3 =>
    refine ⟨0,.inl rfl,?_⟩
    refine ((((cubes fit).2).mul (power v 2 b)).mono
      (by norm_num : (1/2:ℝ)*1 ≤ 1/2)).congr fun i => ?_
    simp only [Pi.zero_apply,pow_add]
    ring
  | 0,2 =>
    refine ⟨_,.inr ⟨3,rfl⟩,(fit.diff.neg.mono (by norm_num : (1/4:ℝ) ≤ 1/2)).congr ?_⟩
    intro i
    norm_num [test]
  | 0,0 => exact ⟨_,.inr ⟨0,rfl⟩,((constant 0 v).mono
      (by norm_num : |(0:ℝ)| ≤ 1/2)).congr fun i => by norm_num [test]⟩
  | 1,0 => exact ⟨_,.inr ⟨1,rfl⟩,((constant 0 v).mono
      (by norm_num : |(0:ℝ)| ≤ 1/2)).congr fun i => by norm_num [test]⟩
  | 0,1 => exact ⟨_,.inr ⟨2,rfl⟩,((constant 0 v).mono
      (by norm_num : |(0:ℝ)| ≤ 1/2)).congr fun i => by norm_num [test]⟩
  | 2,0 => exact ⟨_,.inr ⟨3,rfl⟩,((constant 0 v).mono
      (by norm_num : |(0:ℝ)| ≤ 1/2)).congr fun i => by norm_num [test]⟩

theorem rank (inj : Function.Injective v) (box : UnitBox v) (fit : Fit v)
    (tail : ∀ (u : ι → ℝ) (M : ℝ), 0 ≤ M → Profile v u M →
      ∑ i, |v i 0|^m * |u i| ≤ M/2) : Fintype.card ι ≤ 4*m := by
  by_contra! many
  obtain ⟨u,nz,kill⟩ := annihilate v many
  let S := Set.range fun d => |moment v u d|
  have bd : BddAbove S := ⟨_,Set.forall_mem_range.mpr (bounded box u)⟩
  let M := sSup S
  have all : Profile v u M := fun d => le_csSup bd (Set.mem_range_self d)
  have mp : 0 < M := by
    by_contra! no
    exact nz (separate inj (fun d => abs_nonpos_iff.mp ((all d).trans no)))
  suffices M ≤ M/2 by linarith
  apply csSup_le (Set.range_nonempty _)
  rintro _ ⟨d,rfl⟩
  change |moment v u d| ≤ M/2
  rcases lt_or_ge (d 0) m with low|high
  · obtain ⟨f,form,cost⟩ := reduce fit (d 1) (d 2)
    have z : ∑ i, u i * f i * v i 0 ^ d 0 = 0 := by
      rcases form with rfl|⟨j,rfl⟩
      · simp
      exact kill j _ low
    have step := cost.control mp.le all (Pi.single 0 (d 0))
    simp only [moment,mon_single,mul_sub,sub_mul,sum_sub_distrib,z,sub_zero] at step
    have eq : moment v u d = ∑ i, u i * (v i 1 ^ d 1 * v i 2 ^ d 2) * v i 0 ^ d 0 := by
      unfold moment
      refine sum_congr rfl fun i _ => ?_
      rw [mon,Fin.prod_univ_three]
      ring
    rw [eq]
    linarith only [step]
  refine (abs_sum_le_sum_abs _ _).trans (le_trans ?_ (tail u M mp.le all))
  refine sum_le_sum fun i _ => ?_
  rw [abs_mul,mon,Fin.prod_univ_three,abs_mul,abs_mul,abs_pow,abs_pow,abs_pow,mul_comm]
  have h (j) := pow_le_one₀ (abs_nonneg _) (box i j) (n := d j)
  exact mul_le_mul_of_nonneg_right ((mul_le_of_le_one_right (by positivity) (h 2)).trans
    ((mul_le_of_le_one_right (by positivity) (h 1)).trans
      (pow_le_pow_of_le_one (abs_nonneg _) (box i 0) high))) (abs_nonneg _)

end
end Max.Hypotheses.PolyMax.Scratch.Resolution.BranchBinaryRank

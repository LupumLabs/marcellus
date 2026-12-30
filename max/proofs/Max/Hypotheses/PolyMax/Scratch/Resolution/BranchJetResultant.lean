import Max.Hypotheses.PolyMax.Scratch.Resolution.BranchJetBinary

/-! # Two bounded univariate Bézout certificates

The price B is the larger sum of absolute coefficients in either
certificate. The default construction uses the two end columns of the
inverse Sylvester matrix. Any pair of identities with a better observed
price is equally admissible.
-/

namespace Max.Hypotheses.PolyMax.Scratch.Resolution.BranchJetResultant

open Polynomial Finset BranchFormPair BranchFormShear BranchFormSlice

set_option autoImplicit false
noncomputable section

variable {p q : Polynomial ℝ} {j k : ℕ} {B : ℝ}

def width (k : ℕ) := k+(k-1)

def cost (k : ℕ) (p : Polynomial ℝ) := ∑ i ∈ range k, |p.coeff i|

def Solves (k : ℕ) (p q : Polynomial ℝ) (B : ℝ) (j : ℕ) : Prop :=
  ∃ s t : Polynomial ℝ, s.natDegree < k ∧ t.natDegree < k ∧
    p*s + q*t = X^j ∧ cost k s + cost k t ≤ B

/-- A measured price, with both rows padded to the same degree. -/
structure Resolves (k : ℕ) (p q : Polynomial ℝ) (B : ℝ) : Prop where
  pos : 0 < k
  first : p.natDegree ≤ k
  second : q.natDegree ≤ k
  start : Solves k p q B 0
  stop : Solves k p q B (width k)

theorem Solves.mono {C : ℝ} (h : Solves k p q B j) (le : B ≤ C) : Solves k p q C j := by
  obtain ⟨s,t,hs,ht,eq,w⟩ := h
  exact ⟨s,t,hs,ht,eq,w.trans le⟩

theorem Resolves.nonneg (h : Resolves k p q B) : 0 ≤ B := by
  obtain ⟨s,t,_,_,_,w⟩ := h.start
  exact le_trans (by unfold cost; positivity) w

private theorem small {p : Polynomial ℝ} (hk : 0 < k)
    (hp : p ∈ degreeLT ℝ k) : p.natDegree < k := by
  by_cases z : p = 0
  · rwa [z,natDegree_zero]
  exact (natDegree_lt_iff_degree_lt z).mpr (mem_degreeLT.mp hp)

theorem solve (hk : 0 < k) (hp : p.natDegree ≤ k) (hq : q.natDegree ≤ k)
    (nz : resultant p q k k ≠ 0) (hj : j < k+k) : ∃ B, Solves k p q B j := by
  let input : degreeLT ℝ (k+k) := ⟨X^j,by
    rw [mem_degreeLT,degree_X_pow]
    exact_mod_cast hj⟩
  let out := adjSylvester (m := k) (n := k) p q input
  let a := (resultant p q k k)⁻¹
  let s := a • out.2
  let t := a • out.1
  have eq : p * out.2.val + q * out.1.val = resultant p q k k • X^j :=
    congr(($(sylveserMap_comp_adjSylvester p q hp hq) input).1)
  refine ⟨_,s.val,t.val,small hk s.property,small hk t.property,?_,le_rfl⟩
  change p * (a • out.2.val) + q * (a • out.1.val) = X^j
  rw [mul_smul_comm,mul_smul_comm,← smul_add,eq,smul_smul,show a = (resultant p q k k)⁻¹ from rfl,
    inv_mul_cancel₀ nz,one_smul]

theorem finite (hk : 0 < k) (hp : p.natDegree ≤ k) (hq : q.natDegree ≤ k)
    (nz : resultant p q k k ≠ 0) : ∃ B, Resolves k p q B := by
  obtain ⟨S,s⟩ := solve hk hp hq nz (j := 0) (by omega)
  obtain ⟨T,t⟩ := solve hk hp hq nz (j := width k) (by unfold width; omega)
  exact ⟨max S T,hk,hp,hq,s.mono (le_max_left ..),t.mono (le_max_right ..)⟩

theorem pair (hk : 0 < k) (deg : p.natDegree = k+1) (sep : p.Separable) :
    ∃ B, Resolves k (derivative p) (radial k p) B :=
  finite hk (BranchFormPair.first deg).1.le (BranchFormPair.degree deg) (nonzero deg sep)

theorem grid {P : Form} {S U : Finset ℝ} (hk : 0 < k) (h : P.IsHomogeneous (k+1))
    (sf : Squarefree P) (hs : k+1 < S.card) (hu : 2*(k+1)^2+1 < U.card) :
    ∃ (a b : Two) (B : ℝ), (∀ i, a i ∈ S) ∧ (∀ i, b i ∈ U) ∧ b 0 ≠ 0 ∧
      Resolves k (derivative (sectionPoly P a b)) (radial k (sectionPoly P a b)) B := by
  obtain ⟨a,b,sa,ub,_,nz,deg,sep⟩ := BranchFormGrid.choose h sf hs hu
  obtain ⟨B,ok⟩ := pair hk deg sep
  exact ⟨a,b,B,sa,ub,nz,ok⟩

end
end Max.Hypotheses.PolyMax.Scratch.Resolution.BranchJetResultant

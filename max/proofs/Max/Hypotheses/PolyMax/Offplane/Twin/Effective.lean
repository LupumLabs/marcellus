import Max.Hypotheses.PolyMax.Offplane.Twin.Support
import Max.Hypotheses.PolyMax.Offplane.Pair

/-! # Two negative charges as one effective charge

`Twin.center` is the weighted mean of two sites k and l with their
weights at a point x. `Twin.strength` is the sum of the two weights
times the cube of the distance from x to the center. Let k and l be
distinct indices whose weights at an equilibrium have nonzero sum, and
let the equilibrium differ from its center. Then it is an equilibrium
of the sites with k and l moved to the center and charges there that
sum to the strength, with the same sum of the weights (`Twin.merge`).

Let the charges of k and l be negative, every other charge positive,
the two sites distinct and the other sites not on one line. Two
equilibria whose weights have nonpositive sum, with the same center and
the same strength, are at equal distances from every site
(`Twin.effective`). The proof applies `Lone.light_dist` to the merged
sites. Two equilibria on one side of a plane through all sites, with
the same center and the same strength, are equal
(`Twin.effective_side`).
-/

namespace Max.Hypotheses.PolyMax.Offplane.Twin

open Electrostatics Finset Challenge Lone
open scoped RealInnerProductSpace

set_option autoImplicit false
noncomputable section

variable {n : ℕ} {p : Fin n → Space} {q : Fin n → ℝ} {v x x' y z : Space} {b σ : ℝ}
  {k l : Fin n}

/-- The weighted mean of sites k and l with their weights at x. -/
def center (p : Fin n → Space) (q : Fin n → ℝ) (k l : Fin n) (x : Space) : Space :=
  (weight p q x k + weight p q x l)⁻¹ • (weight p q x k • p k + weight p q x l • p l)

/-- The charge at the center whose weight at x is the sum of the weights of sites k and l. -/
def strength (p : Fin n → Space) (q : Fin n → ℝ) (k l : Fin n) (x : Space) : ℝ :=
  (weight p q x k + weight p q x l) * dist x (center p q k l x) ^ 3

/-- The sites with k and l moved to z. -/
def merged (p : Fin n → Space) (k l : Fin n) (z : Space) (j : Fin n) : Space :=
  if j = k ∨ j = l then z else p j

/-- The charges with that of k replaced by σ - 1 and that of l by 1. -/
def fused (q : Fin n → ℝ) (k l : Fin n) (σ : ℝ) (j : Fin n) : ℝ :=
  if j = k then σ - 1 else if j = l then 1 else q j

/-- Let the weights of two distinct indices k and l at an equilibrium y have nonzero sum,
with center z other than y and strength σ. Then y is an equilibrium of the sites with k and
l moved to z and charges σ - 1 and 1 there, with the same sum of the weights. -/
theorem merge (kl : k ≠ l) (hy : y ∈ equilibria q p)
    (mass : weight p q y k + weight p q y l ≠ 0) (hz : center p q k l y = z)
    (hσ : strength p q k l y = σ) (ne : y ≠ z) :
    y ∈ equilibria (fused q k l σ) (merged p k l z) ∧
      ∑ j, weight (merged p k l z) (fused q k l σ) y j = ∑ j, weight p q y j := by
  have away := (mem_iff.mp hy).1
  have d := (dist_pos.mpr ne).ne'
  have wk : weight (merged p k l z) (fused q k l σ) y k = (σ - 1) / dist y z ^ 3 := by
    simp [weight,merged,fused]
  have wl : weight (merged p k l z) (fused q k l σ) y l = 1 / dist y z ^ 3 := by
    simp [weight,merged,fused,kl.symm]
  have rest (j : Fin n) (h : j ≠ k ∧ j ≠ l) :
      weight (merged p k l z) (fused q k l σ) y j = weight p q y j ∧
        merged p k l z j = p j := by
    simp [weight,merged,fused,h.1,h.2]
  have both : (σ - 1) / dist y z ^ 3 + 1 / dist y z ^ 3 = weight p q y k + weight p q y l := by
    rw [← hσ,strength,hz]
    field_simp
    ring
  have sums : ∑ j, weight (merged p k l z) (fused q k l σ) y j = ∑ j, weight p q y j := by
    rw [← sub_eq_zero,← sum_sub_distrib,sum_eq_add k l kl (fun j _ h => by
      rw [(rest j h).1,sub_self]) (fun h => absurd (mem_univ k) h)
      (fun h => absurd (mem_univ l) h),wk,wl]
    linear_combination both
  have mean : (weight p q y k + weight p q y l) • z =
      weight p q y k • p k + weight p q y l • p l := by
    rw [← hz,center,smul_smul,mul_inv_cancel₀ mass,one_smul]
  refine ⟨mem_iff.mpr ⟨fun j => ?_,?_⟩,sums⟩
  · by_cases h : j = k ∨ j = l
    · simpa [merged,h] using ne
    · rw [not_or] at h
      rw [(rest j h).2]
      exact away j
  · rw [← (mem_iff.mp hy).2,← sub_eq_zero,field,field,← sum_sub_distrib,
      sum_eq_add k l kl (fun j _ h => by rw [(rest j h).1,(rest j h).2,sub_self])
        (fun h => absurd (mem_univ k) h) (fun h => absurd (mem_univ l) h),wk,wl]
    have zk : merged p k l z k = z := by simp [merged]
    have zl : merged p k l z l = z := by simp [merged]
    rw [zk,zl]
    calc _ = ((σ - 1) / dist y z ^ 3 + 1 / dist y z ^ 3) • (y - z) -
          (weight p q y k • (y - p k) + weight p q y l • (y - p l)) := by module
      _ = (weight p q y k + weight p q y l) • (y - z) -
          (weight p q y k • (y - p k) + weight p q y l • (y - p l)) := by rw [both]
      _ = weight p q y k • p k + weight p q y l • p l -
          (weight p q y k + weight p q y l) • z := by module
      _ = 0 := by rw [mean,sub_self]

/-- With the charges of sites k and l negative, every other charge positive, the two sites
distinct and the other sites not on one line, two equilibria whose weights have nonpositive
sum, with the same center and the same strength of k and l, are at equal distances from
every site. -/
theorem effective (kl : p k ≠ p l) (hk : q k < 0) (hl : q l < 0)
    (pos : ∀ j, j ≠ k → j ≠ l → 0 < q j)
    (line : ¬Collinear ℝ {a | ∃ j, j ≠ k ∧ j ≠ l ∧ p j = a}) (hx : x ∈ light p q)
    (hx' : x' ∈ light p q) (hz : center p q k l x = center p q k l x')
    (hσ : strength p q k l x = strength p q k l x') (j : Fin n) :
    dist x (p j) = dist x' (p j) := by
  have ne : k ≠ l := fun e => kl (e ▸ rfl)
  have away := (mem_iff.mp hx.1).1
  have away' := (mem_iff.mp hx'.1).1
  have neg (y : Space) (hy : ∀ j, y ≠ p j) : weight p q y k + weight p q y l < 0 :=
    add_neg (div_neg_of_neg_of_pos hk (pow_pos (dist_pos.mpr (hy k)) 3))
      (div_neg_of_neg_of_pos hl (pow_pos (dist_pos.mpr (hy l)) 3))
  have s := neg x away
  have s' := neg x' away'
  have far : dist x (center p q k l x) = dist x' (center p q k l x) := by
    by_cases at_ : x = center p q k l x
    · have zero : strength p q k l x' = 0 := by
        rw [← hσ,strength,← at_,dist_self,zero_pow three_ne_zero,mul_zero]
      rw [strength,← hz] at zero
      rw [(pow_eq_zero_iff three_ne_zero).mp ((mul_eq_zero.mp zero).resolve_left s'.ne),
        ← at_,dist_self]
    · have at' : x' ≠ center p q k l x := fun e => by
        have zero : strength p q k l x = 0 := by
          rw [hσ,strength,← hz,← e,dist_self,zero_pow three_ne_zero,mul_zero]
        rw [strength] at zero
        exact at_ (dist_eq_zero.mp ((pow_eq_zero_iff three_ne_zero).mp
          ((mul_eq_zero.mp zero).resolve_left s.ne)))
      obtain ⟨eq,m⟩ := merge ne hx.1 s.ne rfl rfl at_
      obtain ⟨eq',m'⟩ := merge ne hx'.1 s'.ne hz.symm hσ.symm at'
      have line' : ¬Collinear ℝ (Set.range (merged p k l (center p q k l x))) := fun c =>
        line (c.subset (by
          rintro _ ⟨i,ik,il,rfl⟩
          exact ⟨i,by simp [merged,ik,il]⟩))
      have pos' (i : Fin n) (ik : i ≠ k) : 0 < fused q k l (strength p q k l x) i := by
        by_cases il : i = l
        · simp [fused,il,ne.symm]
        · simpa [fused,ik,il] using pos i ik il
      have h := light_dist line' pos' ⟨eq,m.trans_le hx.2⟩ ⟨eq',m'.trans_le hx'.2⟩ k
      simpa [merged] using h
  have sum : weight p q x k + weight p q x l = weight p q x' k + weight p q x' l := by
    by_cases at_ : dist x (center p q k l x) = 0
    · have e : x = x' := by
        rw [dist_eq_zero.mp at_]
        exact (dist_eq_zero.mp (far ▸ at_)).symm
      rw [e]
    · have h := hσ
      rw [strength,strength,← hz,← far] at h
      exact mul_right_cancel₀ (pow_ne_zero 3 at_) h
  have mean : weight p q x k • p k + weight p q x l • p l =
      weight p q x' k • p k + weight p q x' l • p l := by
    have h := congrArg (fun a => (weight p q x k + weight p q x l) • a) hz
    simp only [center] at h
    rw [smul_smul,mul_inv_cancel₀ s.ne,one_smul,sum,smul_smul,mul_inv_cancel₀ s'.ne,
      one_smul] at h
    exact h
  have wk : weight p q x k = weight p q x' k := by
    have h : (weight p q x k - weight p q x' k) • (p k - p l) = 0 := by
      have e : weight p q x l = weight p q x' k + weight p q x' l - weight p q x k := by
        linarith
      rw [e,← sub_eq_zero] at mean
      rw [← mean]
      module
    rcases smul_eq_zero.mp h with h | h
    · exact sub_eq_zero.mp h
    · exact absurd (sub_eq_zero.mp h) kl
  have wl : weight p q x l = weight p q x' l := by linarith
  have cube (i : Fin n) (hi : q i ≠ 0) (w : weight p q x i = weight p q x' i) :
      dist x (p i) = dist x' (p i) := by
    rw [weight,weight,div_eq_div_iff (pow_pos (dist_pos.mpr (away i)) 3).ne'
      (pow_pos (dist_pos.mpr (away' i)) 3).ne'] at w
    exact ((pow_left_inj₀ dist_nonneg dist_nonneg three_ne_zero).mp
      (mul_left_cancel₀ hi w)).symm
  have low (i : Fin n) (hi : q i < 0) : dist x (p i) = dist x' (p i) := by
    by_cases ik : i = k
    · rw [ik]
      exact cube k hk.ne wk
    by_cases il : i = l
    · rw [il]
      exact cube l hl.ne wl
    exact absurd hi (pos i ik il).not_gt
  by_cases jk : j = k
  · exact low j (jk ▸ hk)
  by_cases jl : j = l
  · exact low j (jl ▸ hl)
  exact dist_positive hx.1 hx'.1 (add_nonpos hx.2 hx'.2) low (pos j jk jl)

/-- With the charges of sites k and l negative, every other charge positive, the two sites
distinct and the other sites not on one line, two equilibria on one side of a plane through
all sites, with the same center and the same strength of k and l, are equal. -/
theorem effective_side (hv : ‖v‖ = 1) (level : ∀ j, ⟪v, p j⟫ = b) (kl : p k ≠ p l)
    (hk : q k < 0) (hl : q l < 0) (pos : ∀ j, j ≠ k → j ≠ l → 0 < q j)
    (line : ¬Collinear ℝ {a | ∃ j, j ≠ k ∧ j ≠ l ∧ p j = a}) {s : ℝ}
    (hx : x ∈ side p q v b s) (hx' : x' ∈ side p q v b s)
    (hz : center p q k l x = center p q k l x')
    (hσ : strength p q k l x = strength p q k l x') : x = x' :=
  Offplane.eq_of_dist hv level
    (fun c => line (c.subset (by
      rintro _ ⟨i,-,-,rfl⟩
      exact Set.mem_range_self i)))
    (same_side hx hx')
    (effective kl hk hl pos line (side_light level hx) (side_light level hx') hz hσ)

end
end Max.Hypotheses.PolyMax.Offplane.Twin

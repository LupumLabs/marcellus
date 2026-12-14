import Mhd.Kyp.Hall.Locality.SampledLimit

/-!
# A sharp threshold at quadratic rate scale

A polynomial certified on one source grid of size n transfers to every
target size m with the same sampled tolerance. Its degree d gives a
physical radius at most (2d+1)m/n + 2. Thus every fraction above the
limit works with a fixed quadratic rate coefficient. Below the limit
even unbounded growth of the finite rates does not suffice.
-/

namespace Mhd.Kyp.Hall.Model.Cycle.Sampled
noncomputable section

open Real Filter Finset Mhd.HallCycle Mhd.Kyp.Hall.Locality.CosineExchange
open Mhd.Certificates.Polynomial.SignedMoments

variable {m n d : ℕ} {η β c : ℝ}

private theorem transferred_degree (hn : 0 < n) :
    2*(((d*m + m/2 + (n-1))/n:ℕ):ℝ) ≤ (2*(d:ℝ)+1)/n*m+2 := by
  let e := (d*m + m/2 + (n-1))/n
  have h : 2*e*n ≤ 2*d*m + m + 2*n := by
    have a : e*n ≤ d*m + m/2 + (n-1) := Nat.div_mul_le_self _ _
    rw [mul_assoc,mul_assoc]
    omega
  have h' : 2*(e:ℝ)*n ≤ 2*d*m + m + 2*n := by exact_mod_cast h
  apply le_of_mul_le_mul_right _ (show 0 < (n:ℝ) by positivity)
  rw [add_mul,mul_right_comm _ (m:ℝ),div_mul_cancel₀ _ (by positivity)]
  linarith only [h']

/-- A single source-grid certificate yields a strict realization at
every target size. The rate coefficient c is independent of the size. -/
theorem transplant (hn : 0 < n) (hp : PassesAt n d η) (he : 0 < η) (hu : η < 1/6)
    (hc : 0 < c) (ht : 5/2 ≤ (1-6*η)/5*(4*c)^2) (hm : 3 ≤ m) :
    ∃ R : ℕ, (R:ℝ) ≤ (2*(d:ℝ)+1)/n*m+2 ∧ c*(m:ℝ)^2 ∈ localStrictRates m R := by
  haveI : NeZero (2*m) := ⟨by omega⟩
  have hm' : 0 < m := by omega
  have h := dilate_at hn hm' he hp
  rw [Nat.mul_comm n m] at h
  obtain ⟨a,ha,hb⟩ := fold_at hm' hn h
  have hs : 2 ≤ m*sin (π/m) := by
    have hsin := mul_le_sin (show 0 ≤ π/m by positivity)
      (div_le_div_of_nonneg_left pi_pos.le (by norm_num)
        (show (2:ℝ) ≤ m by exact_mod_cast show 2 ≤ m by omega))
    have h' : 2/π*(π/m) = 2/m := by field_simp
    rwa [h',div_le_iff₀ (by positivity),mul_comm] at hsin
  have hg : 4*c ≤ c*(m:ℝ)^2*sin (π/m)^2 := by
    linarith only [mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by norm_num) hs 2) hc.le]
  have hl : 0 < c*(m:ℝ)^2 := by positivity
  have hb' := ht.trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hg 2)
    (by linarith only [hu] : 0 ≤ (1-6*η)/5))
  exact ⟨_,by simpa using transferred_degree (m := m) (d := d) hn,hl,inferInstance,
    strict_of_primal hm ⟨ha,fun i => (hb i).le⟩ hu hl hb'⟩

private theorem margin (hn : 3 ≤ n) :
    ∃ η : ℝ, 0 < η ∧ η < 1/6 ∧ PassesAt n (scalarDegree n) η := by
  obtain ⟨a,ha,h⟩ := passes_min n
  obtain ⟨j,_,hj⟩ := exists_max_image univ (fun i => |value a (node n i)|)
    ⟨⟨0,by omega⟩,mem_univ _⟩
  obtain ⟨η,hl,hu⟩ := exists_between (h j)
  exact ⟨η,lt_of_le_of_lt (abs_nonneg _) hl,hu,a,ha,
    fun i => lt_of_le_of_lt (hj i (mem_univ _)) hl⟩

/-- Strict feasibility at a single quadratic rate coefficient, uniformly
for all sufficiently large cycles. -/
theorem above (hβ : fraction < β) :
    ∃ c : ℝ, 0 < c ∧ ∀ᶠ m : ℕ in atTop, ∃ R : ℕ, (R:ℝ) ≤ β*m ∧
      c*(m:ℝ)^2 ∈ localStrictRates m R := by
  obtain ⟨n,hn⟩ := exists_nat_gt (3/(β-fraction)+3)
  have he : 0 < β-fraction := sub_pos.mpr hβ
  have hn' : 3 ≤ n := by
    exact_mod_cast (show (3:ℝ) ≤ n by linarith only [hn,show 0 < 3/(β-fraction) by positivity])
  have hn₀ : 0 < n := by omega
  let a := (2*(scalarDegree n:ℝ)+1)/n
  have ha : a < β := by
    have h := (fraction_bounds hn₀).1
    rw [div_le_iff₀ (by positivity)] at h
    have h' : 3/(β-fraction) < n := by linarith only [hn]
    rw [div_lt_iff₀ he] at h'
    unfold a
    rw [div_lt_iff₀ (by positivity)]
    linarith only [h,h']
  obtain ⟨η,hl,hu,hp⟩ := margin hn'
  let δ := (1-6*η)/5
  have hd : 0 < δ := by unfold δ; linarith only [hu]
  let c := √(5/2/δ)/4
  have hc : 0 < c := by unfold c; positivity
  have ht : 5/2 ≤ δ*(4*c)^2 := by
    rw [show 4*c = √(5/2/δ) by unfold c; ring,sq_sqrt (by positivity),
      mul_div_cancel₀ _ hd.ne']
  refine ⟨c,hc,?_⟩
  obtain ⟨M,hM⟩ := exists_nat_gt (2/(β-a))
  filter_upwards [eventually_ge_atTop M,eventually_ge_atTop 3] with m hm hm'
  obtain ⟨R,hr,hR⟩ := transplant hn₀ hp hl hu hc ht hm'
  have h : 2/(β-a) < m := hM.trans_le (Nat.cast_le.mpr hm)
  rw [div_lt_iff₀ (sub_pos.mpr ha)] at h
  exact ⟨R,hr.trans (show a*m+2 ≤ β*m by linarith only [h]),hR⟩

/-- Below the threshold the obstruction applies to any finite rate,
of either sign, even with no storage window. -/
theorem below (hβ : β < fraction) :
    ∀ᶠ m : ℕ in atTop, ∀ [NeZero (2*m)] (l : ℝ) (B : Storage m) (R : ℕ),
      LiveSymm B → Weak 0 l B → Radius R B → β*m < (R:ℝ) := by
  obtain ⟨M,hM⟩ := exists_nat_gt (3/(fraction-β))
  filter_upwards [eventually_ge_atTop M,eventually_ge_atTop 3] with m hm hm'
  intro inst l B R hs hw hb
  have hp : 0 < m := by omega
  have h : 3/(fraction-β) < m := hM.trans_le (Nat.cast_le.mpr hm)
  rw [div_lt_iff₀ (sub_pos.mpr hβ)] at h
  have a := (fraction_bounds hp).2
  rw [le_div_iff₀ (by positivity)] at a
  have b : 2*(scalarDegree m:ℝ) ≤ R+2 := by exact_mod_cast necessary hm' hs hw hb
  linarith only [a,b,h]

end
end Mhd.Kyp.Hall.Model.Cycle.Sampled

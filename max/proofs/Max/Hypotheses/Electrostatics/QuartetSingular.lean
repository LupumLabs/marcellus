import Max.Hypotheses.Electrostatics.QuartetPropagation
import Max.Hypotheses.Electrostatics.QuartetTransverse

/-! # The second quartet at a singular contact

Recover moments from the one-variable branch by differentiating an
analytic identity. The samples themselves need only converge.
-/

namespace Max.Hypotheses.Electrostatics.Quartet

set_option autoImplicit false
noncomputable section

open Filter Topology Finset
open scoped Classical

variable {δ ι κ : Type*} {l : Filter δ} [Fintype ι] [Fintype κ]
  {α x : ι → ℂ} {β y : κ → ℂ} {p q : ℂ} {s t : δ → ℂ}

private theorem lower (hp : p ≠ 0)
    (h : ∀ᶠ z in 𝓝 (0 : ℂ), ∑ i, α i * branch p (z * x i) = 0) :
    ∀ᶠ z in 𝓝 (0 : ℂ), ∑ i, α i * x i * branch (p - 1) (z * x i) = 0 := by
  have near : ∀ᶠ z in 𝓝 (0 : ℂ), ∀ i, 1 + z * x i ∈ Complex.slitPlane := by
    apply eventually_all.mpr
    intro i
    exact (continuousAt_const.add (continuousAt_id.mul continuousAt_const)).eventually
      (Complex.isOpen_slitPlane.eventually_mem (by simp))
  have eq : (fun z => ∑ i, α i * branch p (z * x i)) =ᶠ[𝓝 0] fun _ => 0 := h
  filter_upwards [near, eq.deriv] with z hz dz
  have d : HasDerivAt (fun z => ∑ i, α i * branch p (z * x i))
      (p * ∑ i, α i * x i * branch (p - 1) (z * x i)) z := by
    rw [mul_sum]
    apply HasDerivAt.fun_sum
    intro i _
    have di := ((branch_deriv p (hz i)).comp z ((hasDerivAt_id' z).mul_const (x i))).const_mul
      (α i)
    simpa only [Function.comp_def, one_mul, mul_assoc, mul_left_comm, mul_comm] using! di
  rw [d.deriv, deriv_const] at dz
  exact (mul_eq_zero.mp dz).resolve_left hp

/-- The exponents excluded here are precisely the ones that truncate before the cubic. -/
theorem branch_moments [l.NeBot] (hp : p ≠ 0) (hp' : p ≠ 1) (hp'' : p ≠ 2)
    (hs : Tendsto s l (𝓝 0)) (hs' : ∀ᶠ n in l, s n ≠ 0)
    (law : ∀ᶠ n in l, ∑ i, α i * branch p (s n * x i) = 0) :
    ∀ m : ℕ, m < 4 → ∑ i, α i * x i ^ m = 0 := by
  have analytic : AnalyticAt ℂ (fun z => ∑ i, α i * branch p (z * x i)) 0 := by
    apply univ.analyticAt_fun_sum
    intro i _
    have h : AnalyticAt ℂ (branch p) (0 * x i) := by rw [zero_mul]; exact branch_analytic p
    exact analyticAt_const.mul
      (h.fun_comp (f := fun z => z * x i) (analyticAt_id.mul analyticAt_const))
  have h₀ := analytic.eventually_eq_zero_or_eventually_ne_zero.resolve_right fun bad =>
    ((tendsto_nhdsWithin_iff.mpr ⟨hs, hs'⟩).eventually bad |>.and law).exists.elim
      fun _ h => h.1 h.2
  have h₁ := lower hp h₀
  have h₂ := lower (sub_ne_zero.mpr hp') h₁
  have h₃ := lower (show p - 1 - 1 ≠ 0 by
    rw [sub_sub, one_add_one_eq_two]; exact sub_ne_zero.mpr hp'') h₂
  intro m hm
  rcases (show m = 0 ∨ m = 1 ∨ m = 2 ∨ m = 3 by omega) with rfl | rfl | rfl | rfl
  · simpa using h₀.self_of_nhds
  · simpa using h₁.self_of_nhds
  · simpa [sq, mul_assoc] using h₂.self_of_nhds
  · simpa [pow_succ, mul_assoc] using h₃.self_of_nhds

private theorem mate (hy : Doubletons β y) (i : κ) :
    ∃ j, y j = y i ∧ ∀ z : κ → ℂ,
      ∑ k ∈ fiber y (y i), β k * z k = β i * (z i - z j) := by
  obtain ⟨two, mass⟩ := hy.pair i
  obtain ⟨p, q, ne, pair⟩ := card_eq_two.mp two
  obtain ⟨j, hij, eq⟩ : ∃ j, i ≠ j ∧ fiber y (y i) = {i, j} := by
    have hi : i ∈ ({p, q} : Finset κ) := pair ▸ (show i ∈ fiber y (y i) by simp [fiber])
    simp only [mem_insert, mem_singleton] at hi
    rcases hi with rfl | rfl
    · exact ⟨q, ne, pair⟩
    · exact ⟨p, ne.symm, pair.trans (pair_comm _ _)⟩
  have hj : j ∈ fiber y (y i) := by rw [eq]; simp
  refine ⟨j, (mem_filter.mp hj).2, ?_⟩
  intro z
  rw [eq, sum_pair hij] at mass ⊢
  rw [eq_neg_of_add_eq_zero_right mass, neg_mul, mul_sub, sub_eq_add_neg]

variable {j₀ : κ} {i₀ : ι} {z : δ → κ → ℂ}

/-- The two moving coordinates in each limiting pair must agree on a tail. -/
theorem Doubletons.rigid (hy : Doubletons β y) (hβ : ∀ j, β j ≠ 0) (ay : y j₀ = 0)
    (hq : q ≠ 0) (hq' : q ≠ 1) (ht : Tendsto t l (𝓝 0)) (ht' : ∀ᶠ n in l, t n ≠ 0)
    (lim : ∀ j, Tendsto (fun n => z n j) l (𝓝 (y j)))
    (anchor : ∀ᶠ n in l, z n j₀ = 0) (mass : ∀ᶠ n in l, total β (z n) = 0)
    (law : ∀ᶠ n in l, total β (fun j => branch q (t n * z n j)) = 0) :
    ∀ᶠ n in l, ∃ b : ℂ, z n = b • y := by
  obtain ⟨k, hk, values⟩ := hy.values
  obtain ⟨j, hj, low⟩ := mate hy j₀
  obtain ⟨r, hr, high⟩ := mate hy k
  have dj : Disjoint (fiber y (y j₀)) (fiber y (y k)) := by
    apply disjoint_left.mpr
    intro i hi hi'
    exact hk ((mem_filter.mp hi').2.symm.trans ((mem_filter.mp hi).2.trans ay))
  have cover : fiber y (y j₀) ∪ fiber y (y k) = univ := by
    ext i
    simpa [fiber, ay] using values i
  have split (v) : total β v = β j₀ * (v j₀ - v j) + β k * (v k - v r) := by
    rw [total, ← cover, sum_union dj, low, high]
  have h := branch_transverse hq hq' (hβ j₀) (hβ k) hk ht ht'
    (show Tendsto (fun n => z n j) l (𝓝 0) by simpa only [hj, ay] using lim j)
    (lim k) (show Tendsto (fun n => z n r) l (𝓝 (y k)) by simpa only [hr] using lim r)
  have eq : ∀ᶠ n in l, z n j = 0 ∧ z n k = z n r := by
    apply h
    · filter_upwards [anchor, mass] with n hn hm
      rw [split, hn, zero_sub, mul_neg, neg_add_eq_zero] at hm
      exact hm
    · filter_upwards [anchor, law] with n hn hl
      rw [split, hn, mul_zero, branch_zero, ← neg_sub, mul_neg, neg_add_eq_zero] at hl
      exact hl
  filter_upwards [eq, anchor, mass] with n hn ha hm
  apply hy.eq_smul hβ ay ha hm
  rw [split]
  simp [ay, hj, hr, hn.2]

private theorem branch_ne (hq : q ≠ 0) (ht : Tendsto t l (𝓝 0))
    (ht' : ∀ᶠ n in l, t n ≠ 0) : ∀ᶠ n in l, branch q (t n) ≠ 1 := by
  have d := branch_deriv q (z := 0) (by simp)
  have lim := (continuousAt_dslope_same.mpr d.differentiableAt).tendsto.comp ht
  rw [dslope_same, d.deriv, branch_zero, mul_one] at lim
  filter_upwards [lim.eventually_ne hq, ht'] with n hn ne
  have mul := mul_ne_zero ne hn
  have eq := sub_smul_dslope (branch q) 0 (t n)
  rw [sub_zero, smul_eq_mul, branch_zero] at eq
  exact sub_ne_zero.mp (eq ▸ (show t n * dslope (branch q) 0 (t n) ≠ 0 from mul))

private theorem amplitude (hy : Doubletons β y) (hq : q ≠ 0)
    (ht : Tendsto t l (𝓝 0)) (ht' : ∀ᶠ n in l, t n ≠ 0)
    (lim : ∀ j, Tendsto (fun n => z n j) l (𝓝 (y j)))
    (rigid : ∀ᶠ n in l, ∃ b : ℂ, z n = b • y) :
    ∃ H : δ → ℂ, Tendsto H l (𝓝 0) ∧ ∀ᶠ n in l, H n ≠ 0 ∧
      (fun j => branch q (t n * z n j)) = 1 + H n • y := by
  obtain ⟨k, hk, values⟩ := hy.values
  have arg := ht.mul (lim k)
  rw [zero_mul] at arg
  have ne := branch_ne hq arg ((ht'.and ((lim k).eventually_ne hk)).mono
    fun _ h => mul_ne_zero h.1 h.2)
  refine ⟨fun n => (branch q (t n * z n k) - 1) / y k, ?_, ?_⟩
  · simpa using (((branch_analytic q).continuousAt.tendsto.comp arg).sub_const 1).div_const (y k)
  filter_upwards [ne, rigid] with n hn hr
  refine ⟨div_ne_zero (sub_ne_zero.mpr hn) hk, ?_⟩
  obtain ⟨b, hb⟩ := hr
  funext j
  simp only [hb, Pi.add_apply, Pi.smul_apply, Pi.one_apply, smul_eq_mul]
  rcases values j with hj | hj
  · simp [hj]
  · rw [hj, div_mul_cancel₀ _ hk, add_sub_cancel]

variable {X : (κ → ℂ) →ₗ[ℂ] (ι → ℂ)} {Y : (ι → ℂ) →ₗ[ℂ] (κ → ℂ)}
  {U : δ → ι → ℂ} {V : δ → κ → ℂ}

/-- Either block may be the vanishing one. In relative coordinates the
second profile is X (Y 1), and all the conclusions hold on the original samples. -/
theorem one_zero [l.NeBot] (card : Fintype.card ι = 4) (card' : Fintype.card κ = 4)
    (hα : ∀ i, α i ≠ 0) (hβ : ∀ j, β j ≠ 0)
    (dual : ∀ u v, total α u = 0 → total β v = 0 →
      total α (u * X v) = -total β (v * Y u))
    (ax : ∀ v, total β v = 0 → X v i₀ = 0)
    (ay : ∀ u, total α u = 0 → Y u j₀ = 0)
    (hx : X 1 = 0) (hy : Doubletons β (Y 1))
    (hp : p ≠ 0) (hp' : p ≠ 1) (hp'' : p ≠ 2) (hq : q ≠ 0) (hq' : q ≠ 1)
    (hs : Tendsto s l (𝓝 0)) (hs' : ∀ᶠ n in l, s n ≠ 0)
    (ht : Tendsto t l (𝓝 0)) (ht' : ∀ᶠ n in l, t n ≠ 0)
    (lim : Tendsto U l (𝓝 1))
    (mass : ∀ᶠ n in l, total α (U n) = 0 ∧ total β (V n) = 0)
    (law : ∀ᶠ n in l, U n = (fun i => branch p (s n * X (V n) i)) ∧
      V n = (fun j => branch q (t n * Y (U n) j))) :
    (X (Y 1) = 0 ∨ Doubletons α (X (Y 1))) ∧
      ∃ H : δ → ℂ, Tendsto H l (𝓝 0) ∧ ∀ᶠ n in l, H n ≠ 0 ∧
        (∃ b : ℂ, Y (U n) = b • Y 1) ∧ V n = 1 + H n • Y 1 ∧
        U n = fun i => branch p (s n * H n * X (Y 1) i) := by
  have moments := (four_iff card').mpr fun j => (hy.pair j).2
  have m₀ : total β 1 = 0 := by simpa [total] using moments 0 (by decide)
  have m₁ : total β (Y 1) = 0 := by simpa [total] using moments 1 (by decide)
  have limY : ∀ j, Tendsto (fun n => Y (U n) j) l (𝓝 (Y 1 j)) :=
    tendsto_pi_nhds.mp (Y.continuous_of_finiteDimensional.continuousAt.tendsto.comp lim)
  have anchor := mass.mono fun n hn => ay (U n) hn.1
  have zero : Y 1 j₀ = 0 :=
    tendsto_nhds_unique (limY j₀) (tendsto_const_nhds.congr' (anchor.mono fun _ h => h.symm))
  have balance : ∀ᶠ n in l, total β (Y (U n)) = 0 := by
    filter_upwards [mass] with n hn
    have d := dual (U n) 1 hn.1 m₀
    simpa [hx, total] using d
  have rigid := hy.rigid hβ zero hq hq' ht ht' limY anchor balance (by
    filter_upwards [mass, law] with n hm he
    rw [← he.2, hm.2])
  obtain ⟨H, hH, eq⟩ := amplitude hy hq ht ht' limY rigid
  have tail : ∀ᶠ n in l, H n ≠ 0 ∧ (∃ b : ℂ, Y (U n) = b • Y 1) ∧
      V n = 1 + H n • Y 1 ∧ U n = fun i => branch p (s n * H n * X (Y 1) i) := by
    filter_upwards [law, rigid, eq] with n he hr heq
    have ve := he.2.trans heq.2
    refine ⟨heq.1, hr, ve, ?_⟩
    rw [he.1, ve, map_add, map_smul, hx, zero_add]
    simp only [Pi.smul_apply, smul_eq_mul, mul_assoc]
  refine ⟨classify card hα (ax _ m₁) ?_, H, hH, tail⟩
  have sh := hs.mul hH
  rw [zero_mul] at sh
  apply branch_moments hp hp' hp'' sh
  · exact (hs'.and tail).mono fun _ h => mul_ne_zero h.1 h.2.1
  filter_upwards [mass, tail] with n hm he
  have hz := hm.1
  rw [he.2.2.2] at hz
  exact hz

end
end Max.Hypotheses.Electrostatics.Quartet

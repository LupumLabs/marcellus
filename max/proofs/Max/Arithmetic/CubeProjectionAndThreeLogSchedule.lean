import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Data.Fin.VecNotation
import Mathlib.Data.Finset.Card
import Mathlib.Data.Int.GCD
import Mathlib.Data.Rat.Cast.Order
import Mathlib.Data.Real.Basic
import Mathlib.Data.ZMod.Basic
import Mathlib.GroupTheory.OrderOfElement
import Mathlib.GroupTheory.QuotientGroup.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Core Elementary Theorems: Cube-Projection Lemma, Structured Jet Spectrum, Partial-Minor Cutoff, and `r = 4` Five-Prime Closure (`M < 10^30`)

Completely `Complex`-free, scheme-free, Kummer-free, `sorry`-free, `native_decide`-free
Lean 4 mechanization of the core algebraic and real-analytic engine:

1. **Cube-Projection Lemma `(G1)` & `(G2)` (`cube_projection_lower_bound`, `cube_projection_short_relation`):**
   For every `q : ℕ` and every nonzero primitive `a ∈ ℤ^3` with `A = max_i |a_i|`,
   `q * min q A ≤ |(a · [0, q)^3)|`, including negative coordinates, zero coordinates, and `A = 1`.
   Consequently `|a · [0, q)^3| ≤ D < q^2 → A * q ≤ D`.
2. **Primitive Pullback Injectivity & Double-Pivot Height Transfer (`primitive_pullback_injective`,
   `short_relation_power_identity`, `double_pivot_height_transfer`):**
   - `φ_c(r, j, t) = (r - (c_1/c_3) t, j - (c_2/c_3) t)` is injective on `[0, q)^3` whenever
     `c` is primitive, `c_3 ≠ 0`, and `q ≤ max |c_i|`.
   - Any nonzero `c` orthogonal to `a` (`a · c = 0`) with `a_3 ≠ 0` forces `(c_1, c_2) ≠ (0, 0)`
     and satisfies `η_1^{c_1} η_2^{c_2} = U^{a_3}` with double-pivot height cost
     `h(η_1) + h(η_2) ≤ A * (h(γ_1) + h(γ_2) + 2 * h(γ_3))`.
3. **H1b Exact Jet Degree-Spectrum & Numerical Partial-Minor Cutoff (`jet_degree_spectrum_closed_forms`,
   `partial_minor_cutoff_attained_at_full`):**
   - Exact closed forms `N = K(K+1)L/2`, `W_0 = L K(K+1)(K-1)/3`, `max D_{K,L} = KL - 1`,
     `12 (Θ(N) - W_0) = L(L-1)K(K+1)(2K+1) = 2 N (2K+1)(L-1)`.
   - Exact numerical cutoff minimization: `V ≥ s (KL - 1) → ∀ j ≤ N, s Θ(N) ≤ (N - j) V + s Θ(j)`
     (applying this to partial perturbation minors requires a separate proof of their valuation bounds).
4. **Exact Real-Analysis `r = 4` Five-Prime Closure (`five_prime_r4_closure_global_u384`,
   `five_prime_r4_closure_barrier_u384`):**
   - Abstract 2-axiom `Complex`-free logarithm interface `RealLogSpec` (`L(x y) = L x + L y`,
     `L x ≤ x - 1`), proving `2/3 < L 2 < 72/100`, `4 < L 64`, strict monotonicity of
     `x / (L x)^4` on `4 < L x` via iterated `Real.sqrt` (zero calculus, zero `Complex`),
     and conditional `M < 10^30` (`U384` closure) from independently established `p`-adic
     valuation bounds on `M ≥ 2` or on `M ≥ 10^30`
.
-/

namespace Max.Arithmetic.CubeProjectionAndThreeLogSchedule

open scoped BigOperators

set_option autoImplicit false

/-! ## Section 1: Cube-Projection Lemma `(G1)` and `(G2)` -/

/-- The discrete cube `I_q^3 = [0, q)^3` as a `Finset (ℕ × ℕ × ℕ)`. -/
def cubeSet (q : ℕ) : Finset (ℕ × ℕ × ℕ) :=
  Finset.range q ×ˢ (Finset.range q ×ˢ Finset.range q)

/-- Integer inner product `a · (r, j, t)` of `a : Fin 3 → ℤ` with a cube point. -/
def dotCube (a : Fin 3 → ℤ) (p : ℕ × ℕ × ℕ) : ℤ :=
  a 0 * (p.1 : ℤ) + a 1 * (p.2.1 : ℤ) + a 2 * (p.2.2 : ℤ)

/-- Infinity norm `A = max(|a_0|, |a_1|, |a_2|)` of `a : Fin 3 → ℤ`. -/
def vecInfNorm (a : Fin 3 → ℤ) : ℕ :=
  max (a 0).natAbs (max (a 1).natAbs (a 2).natAbs)

/-- Primitivity predicate `gcd(|a_0|, |a_1|, |a_2|) = 1`. -/
def IsPrimitive3 (a : Fin 3 → ℤ) : Prop :=
  Nat.gcd (a 0).natAbs (Nat.gcd (a 1).natAbs (a 2).natAbs) = 1

/-- Core positive-leading case of `(G1)`: if `A > 0` and `gcd(A, |b|, |c|) = 1`, then
`q * min q A ≤ |{A r + b s + c t : 0 ≤ r, s, t < q}|`. -/
private lemma cube_projection_pos_lead (q A : ℕ) (hA : 0 < A) (b c : ℤ)
    (hprim : Nat.gcd A (Nat.gcd b.natAbs c.natAbs) = 1) :
    q * min q A ≤ ((cubeSet q).image (dotCube ![((A : ℤ)), b, c])).card := by
  haveI : NeZero A := ⟨Nat.ne_of_gt hA⟩
  -- Step 1: Residue-class image `R ⊆ ZMod A` of `(b s + c t) mod A` over `0 ≤ s, t < q`.
  let fMod : ℕ × ℕ → ZMod A := fun st => ((b * (st.1 : ℤ) + c * (st.2 : ℤ) : ℤ) : ZMod A)
  let R : Finset (ZMod A) := (Finset.range q ×ˢ Finset.range q).image fMod
  -- Step 2: Fiber-counting injection `Finset.range q ×ˢ R ↪ (cubeSet q).image (dotCube ...)`.
  have hrep : ∀ x : ZMod A, x ∈ R → ∃ st ∈ Finset.range q ×ˢ Finset.range q, fMod st = x := by
    intro x hx
    exact Finset.mem_image.mp hx
  have hfiber : q * R.card ≤ ((cubeSet q).image (dotCube ![(A : ℤ), b, c])).card := by
    classical
    let pick : ZMod A → ℕ × ℕ := fun x =>
      if hx : x ∈ R then Classical.choose (hrep x hx) else (0, 0)
    have hpick_mem : ∀ x ∈ R, pick x ∈ Finset.range q ×ˢ Finset.range q := by
      intro x hx
      simp only [pick, dif_pos hx]
      exact (Classical.choose_spec (hrep x hx)).1
    have hpick_val : ∀ x ∈ R, fMod (pick x) = x := by
      intro x hx
      simp only [pick, dif_pos hx]
      exact (Classical.choose_spec (hrep x hx)).2
    let lift : ℕ × ZMod A → ℤ := fun rx =>
      dotCube ![(A : ℤ), b, c] (rx.1, (pick rx.2).1, (pick rx.2).2)
    have hsub : (Finset.range q ×ˢ R).image lift ⊆
        (cubeSet q).image (dotCube ![(A : ℤ), b, c]) := by
      intro z hz
      rcases Finset.mem_image.mp hz with ⟨⟨r, x⟩, hrx, rfl⟩
      rcases Finset.mem_product.mp hrx with ⟨hr, hx⟩
      have hst := Finset.mem_product.mp (hpick_mem x hx)
      exact Finset.mem_image.mpr ⟨(r, (pick x).1, (pick x).2),
        Finset.mem_product.mpr ⟨hr, Finset.mem_product.mpr hst⟩, rfl⟩
    have hinj : Set.InjOn lift ((Finset.range q ×ˢ R : Finset (ℕ × ZMod A)) : Set (ℕ × ZMod A)) := by
      intro ⟨r1, x1⟩ h1 ⟨r2, x2⟩ h2 heq
      rcases Finset.mem_product.mp (Finset.mem_coe.mp h1) with ⟨hr1, hx1⟩
      rcases Finset.mem_product.mp (Finset.mem_coe.mp h2) with ⟨hr2, hx2⟩
      have hmod : (lift (r1, x1) : ZMod A) = (lift (r2, x2) : ZMod A) := congrArg Int.cast heq
      have hcast_eq : ∀ (r : ℕ) (x : ZMod A), x ∈ R → (lift (r, x) : ZMod A) = x := by
        intro r x hx
        simp only [lift, dotCube, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
          Int.cast_add, Int.cast_mul, Int.cast_natCast, ZMod.natCast_self, zero_mul, zero_add]
        simpa [fMod] using hpick_val x hx
      rw [hcast_eq r1 x1 hx1, hcast_eq r2 x2 hx2] at hmod
      subst hmod
      have heq' : (A : ℤ) * (r1 : ℤ) = (A : ℤ) * (r2 : ℤ) := by
        simp only [lift, dotCube, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] at heq
        linarith
      have hr_eq : r1 = r2 := by
        have hAne : (A : ℤ) ≠ 0 := by omega
        exact Int.ofNat.inj (mul_left_cancel₀ hAne heq')
      exact Prod.ext hr_eq rfl
    calc q * R.card = (Finset.range q ×ˢ R).card := by rw [Finset.card_product, Finset.card_range]
      _ = ((Finset.range q ×ˢ R).image lift).card := (Finset.card_image_of_injOn hinj).symm
      _ ≤ ((cubeSet q).image (dotCube ![(A : ℤ), b, c])).card := Finset.card_le_card hsub
  -- Step 3: Prove `min q A ≤ R.card` via the cyclic subgroup `H = ⟨b̄⟩ ≤ ZMod A`.
  have hR_lb : min q A ≤ R.card := by
    let bBar : ZMod A := (b : ZMod A)
    let cBar : ZMod A := (c : ZMod A)
    let m : ℕ := addOrderOf bBar
    have hm_pos : 0 < m := addOrderOf_pos_iff.mpr (isOfFinAddOrder_of_finite bBar)
    by_cases hqm : q ≤ m
    · -- First `q` multiples `s • bBar` (`s < q`) are pairwise distinct and all lie in `R`.
      have hsub : (Finset.range q).image (fun s : ℕ => s • bBar) ⊆ R := by
        intro x hx
        rcases Finset.mem_image.mp hx with ⟨s, hs, rfl⟩
        have h0q : 0 ∈ Finset.range q := by
          have hs' := Finset.mem_range.mp hs
          exact Finset.mem_range.mpr (by omega)
        refine Finset.mem_image.mpr ⟨(s, 0), Finset.mem_product.mpr ⟨hs, h0q⟩, ?_⟩
        simp [fMod, bBar, nsmul_eq_mul, mul_comm]
      have hinj : Set.InjOn (fun s : ℕ => s • bBar) (Finset.range q : Set ℕ) := by
        intro s1 hs1 s2 hs2 heq
        have h1 : s1 < q := Finset.mem_range.mp (Finset.mem_coe.mp hs1)
        have h2 : s2 < q := Finset.mem_range.mp (Finset.mem_coe.mp hs2)
        wlog hle : s1 ≤ s2 generalizing s1 s2
        · exact (this hs2 hs1 heq.symm h2 h1 (le_of_not_ge hle)).symm
        by_contra hne
        have hlt : s1 < s2 := lt_of_le_of_ne hle hne
        have hdiff_zero : (s2 - s1) • bBar = 0 := by
          have hadd : (s2 - s1) • bBar + s1 • bBar = s2 • bBar := by
            rw [← add_nsmul, Nat.sub_add_cancel hle]
          have heq' : s1 • bBar = s2 • bBar := heq
          rw [← heq'] at hadd
          exact add_right_cancel (hadd.trans (zero_add _).symm)
        have hdvd : m ∣ (s2 - s1) := addOrderOf_dvd_of_nsmul_eq_zero hdiff_zero
        have hpos : 0 < s2 - s1 := Nat.sub_pos_of_lt hlt
        have hm_le : m ≤ s2 - s1 := Nat.le_of_dvd hpos hdvd
        omega
      have hq_le : q ≤ R.card := by
        calc q = (Finset.range q).card := (Finset.card_range q).symm
          _ = ((Finset.range q).image (fun s : ℕ => s • bBar)).card :=
                (Finset.card_image_of_injOn hinj).symm
          _ ≤ R.card := Finset.card_le_card hsub
      exact le_trans (min_le_left q A) hq_le
    · -- Case `m < q`: `s • bBar` (`s < m`) covers the entire subgroup `H = zmultiples bBar`,
      -- and `cBar` generates `ZMod A ⧸ H` of cardinality `A / m`.
      have hmq : m < q := Nat.lt_of_not_ge hqm
      let H : AddSubgroup (ZMod A) := AddSubgroup.zmultiples bBar
      let π : ZMod A →+ ZMod A ⧸ H := QuotientAddGroup.mk' H
      have hH_card : Fintype.card H = m := by
        simpa [H, m] using (Fintype.card_zmultiples (x := bBar))
      have hQ_mul : Fintype.card (ZMod A ⧸ H) * m = A := by
        have hlag := AddSubgroup.card_mul_index H
        rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card, ZMod.card A, hH_card,
          AddSubgroup.index_eq_card, Nat.card_eq_fintype_card] at hlag
        linarith
      have hQ_card : Fintype.card (ZMod A ⧸ H) = A / m := by
        calc Fintype.card (ZMod A ⧸ H)
            = Fintype.card (ZMod A ⧸ H) * m / m := (Nat.mul_div_cancel _ hm_pos).symm
          _ = A / m := by rw [hQ_mul]
      -- Primitivity `gcd(A, |b|, |c|) = 1` implies `π cBar` generates `ZMod A ⧸ H`.
      have hbez : ∃ u v w : ℤ, u * (A : ℤ) + v * b + w * c = 1 := by
        -- First `gcd(|b|, |c|) = s * b + t * c`, then `gcd(A, gcd(|b|, |c|)) = 1`.
        let g := Nat.gcd b.natAbs c.natAbs
        have hg_eq : (g : ℤ) = Int.gcd b c := rfl
        have hbc : ∃ s t : ℤ, s * b + t * c = (g : ℤ) := by
          refine ⟨Int.gcdA b c, Int.gcdB b c, ?_⟩
          have h := Int.gcd_eq_gcd_ab b c
          linarith
        rcases hbc with ⟨s, t, hst⟩
        have hAg : Int.gcd (A : ℤ) (g : ℤ) = 1 := by
          simpa [Int.gcd, g] using hprim
        have h1 : (1 : ℤ) = (A : ℤ) * Int.gcdA (A : ℤ) (g : ℤ) + (g : ℤ) * Int.gcdB (A : ℤ) (g : ℤ) := by
          have := Int.gcd_eq_gcd_ab (A : ℤ) (g : ℤ)
          rw [hAg] at this
          simpa using this
        refine ⟨Int.gcdA (A : ℤ) (g : ℤ), Int.gcdB (A : ℤ) (g : ℤ) * s,
                Int.gcdB (A : ℤ) (g : ℤ) * t, ?_⟩
        calc Int.gcdA (A : ℤ) (g : ℤ) * (A : ℤ) +
              (Int.gcdB (A : ℤ) (g : ℤ) * s) * b +
              (Int.gcdB (A : ℤ) (g : ℤ) * t) * c
            = (A : ℤ) * Int.gcdA (A : ℤ) (g : ℤ) +
                (s * b + t * c) * Int.gcdB (A : ℤ) (g : ℤ) := by ring
          _ = (A : ℤ) * Int.gcdA (A : ℤ) (g : ℤ) + (g : ℤ) * Int.gcdB (A : ℤ) (g : ℤ) := by
                rw [hst]
          _ = 1 := h1.symm
      have hgen_Q : ∀ y : ZMod A ⧸ H, ∃ z : ℤ, z • π cBar = y := by
        rcases hbez with ⟨u, v, w, huvw⟩
        have h1_mod : v • bBar + w • cBar = (1 : ZMod A) := by
          have hcast := congrArg (Int.cast : ℤ → ZMod A) huvw
          simp only [Int.cast_add, Int.cast_mul, Int.cast_natCast, ZMod.natCast_self,
            mul_zero, zero_add, Int.cast_one] at hcast
          simpa [bBar, cBar, zsmul_eq_mul] using hcast
        have hpi1 : w • π cBar = π 1 := by
          have h := congrArg π h1_mod
          rw [map_add, map_zsmul, map_zsmul] at h
          have hb0 : π bBar = 0 := (QuotientAddGroup.eq_zero_iff bBar).mpr (AddSubgroup.mem_zmultiples bBar)
          rw [hb0, smul_zero, zero_add] at h
          exact h
        intro y
        obtain ⟨a, rfl⟩ := QuotientAddGroup.mk'_surjective H y
        refine ⟨(a.val : ℤ) * w, ?_⟩
        rw [mul_smul, hpi1, ← map_zsmul]
        congr 1
        simp [zsmul_eq_mul]
      have hord_c : addOrderOf (π cBar) = Fintype.card (ZMod A ⧸ H) := by
        have hcard_z : Fintype.card (AddSubgroup.zmultiples (π cBar)) = addOrderOf (π cBar) := by
          simpa using (Fintype.card_zmultiples (x := π cBar))
        have heq_e : AddSubgroup.zmultiples (π cBar) ≃ (ZMod A ⧸ H) :=
          { toFun := Subtype.val
            invFun := fun y => ⟨y, AddSubgroup.mem_zmultiples_iff.mpr (hgen_Q y)⟩
            left_inv := fun ⟨_, _⟩ => rfl
            right_inv := fun _ => rfl }
        rw [← hcard_z]
        exact Fintype.card_congr heq_e
      let k : ℕ := min q (A / m)
      have hk_le_q : k ≤ q := min_le_left _ _
      have hk_le_ord : k ≤ addOrderOf (π cBar) := by
        rw [hord_c, hQ_card]
        exact min_le_right _ _
      -- Injection `(Finset.range m ×ˢ Finset.range k) ↪ R` via `(s, t) ↦ s • bBar + t • cBar`.
      have hsub : (Finset.range m ×ˢ Finset.range k).image (fun st => st.1 • bBar + st.2 • cBar) ⊆ R := by
        intro x hx
        rcases Finset.mem_image.mp hx with ⟨⟨s, t⟩, hst, rfl⟩
        rcases Finset.mem_product.mp hst with ⟨hs, ht⟩
        have hs' : s < q := lt_trans (Finset.mem_range.mp hs) hmq
        have ht' : t < q := lt_of_lt_of_le (Finset.mem_range.mp ht) hk_le_q
        refine Finset.mem_image.mpr ⟨(s, t),
          Finset.mem_product.mpr ⟨Finset.mem_range.mpr hs', Finset.mem_range.mpr ht'⟩, ?_⟩
        simp [fMod, bBar, cBar, nsmul_eq_mul, mul_comm]
      have hinj : Set.InjOn (fun st : ℕ × ℕ => st.1 • bBar + st.2 • cBar)
          ((Finset.range m ×ˢ Finset.range k : Finset (ℕ × ℕ)) : Set (ℕ × ℕ)) := by
        intro ⟨s1, t1⟩ h1 ⟨s2, t2⟩ h2 heq
        rcases Finset.mem_product.mp (Finset.mem_coe.mp h1) with ⟨hs1, ht1⟩
        rcases Finset.mem_product.mp (Finset.mem_coe.mp h2) with ⟨hs2, ht2⟩
        have hs1' := Finset.mem_range.mp hs1
        have hs2' := Finset.mem_range.mp hs2
        have ht1' := Finset.mem_range.mp ht1
        have ht2' := Finset.mem_range.mp ht2
        -- First project via `π` to force `t1 = t2`.
        have hpi := congrArg π heq
        have hb0 : π bBar = 0 := (QuotientAddGroup.eq_zero_iff bBar).mpr (AddSubgroup.mem_zmultiples bBar)
        simp only [map_add, map_nsmul, hb0, smul_zero, zero_add] at hpi
        have ht_ne : ∀ u v : ℕ, u < v → v < k → u • π cBar = v • π cBar → False := by
          intro u v hlt hv heq_uv
          have hdiff : (v - u) • π cBar = 0 := by
            have hadd : (v - u) • π cBar + u • π cBar = v • π cBar := by
              rw [← add_nsmul, Nat.sub_add_cancel (le_of_lt hlt)]
            rw [← heq_uv] at hadd
            exact add_right_cancel (hadd.trans (zero_add _).symm)
          have hdvd := addOrderOf_dvd_of_nsmul_eq_zero hdiff
          have hle_ord := Nat.le_of_dvd (Nat.sub_pos_of_lt hlt) hdvd
          omega
        have ht_eq : t1 = t2 := by
          rcases lt_trichotomy t1 t2 with hlt | heq_t | hgt
          · exact False.elim (ht_ne t1 t2 hlt ht2' hpi)
          · exact heq_t
          · exact False.elim (ht_ne t2 t1 hgt ht1' hpi.symm)
        subst ht_eq
        have hs_eq_bar : s1 • bBar = s2 • bBar := add_right_cancel heq
        have hs_ne : ∀ u v : ℕ, u < v → v < m → u • bBar = v • bBar → False := by
          intro u v hlt hv heq_uv
          have hdiff : (v - u) • bBar = 0 := by
            have hadd : (v - u) • bBar + u • bBar = v • bBar := by
              rw [← add_nsmul, Nat.sub_add_cancel (le_of_lt hlt)]
            rw [← heq_uv] at hadd
            exact add_right_cancel (hadd.trans (zero_add _).symm)
          have hdvd := addOrderOf_dvd_of_nsmul_eq_zero hdiff
          have hle_m := Nat.le_of_dvd (Nat.sub_pos_of_lt hlt) hdvd
          omega
        have hs_eq : s1 = s2 := by
          rcases lt_trichotomy s1 s2 with hlt | heq_s | hgt
          · exact False.elim (hs_ne s1 s2 hlt hs2' hs_eq_bar)
          · exact heq_s
          · exact False.elim (hs_ne s2 s1 hgt hs1' hs_eq_bar.symm)
        exact Prod.ext hs_eq rfl
      have hmk_le : m * k ≤ R.card := by
        calc m * k = (Finset.range m ×ˢ Finset.range k).card := by
              rw [Finset.card_product, Finset.card_range, Finset.card_range]
          _ = ((Finset.range m ×ˢ Finset.range k).image (fun st => st.1 • bBar + st.2 • cBar)).card :=
                (Finset.card_image_of_injOn hinj).symm
          _ ≤ R.card := Finset.card_le_card hsub
      have hmin_le : min q A ≤ m * k := by
        dsimp only [k]
        by_cases hle : q ≤ A / m
        · rw [min_eq_left hle]
          calc min q A ≤ q := min_le_left _ _
            _ = 1 * q := (one_mul q).symm
            _ ≤ m * q := Nat.mul_le_mul_right q hm_pos
        · rw [min_eq_right (le_of_not_ge hle)]
          have hmulA : m * (A / m) = A := by rw [mul_comm, ← hQ_card, hQ_mul]
          rw [hmulA]
          exact min_le_right q A
      exact le_trans hmin_le hmk_le
  exact le_trans (Nat.mul_le_mul_left q hR_lb) hfiber

/-- Reflecting the first coordinate `r ↦ q - 1 - r` negates `a 0` while preserving cardinality. -/
private lemma card_image_dotCube_neg0 (q : ℕ) (a0 a1 a2 : ℤ) :
    ((cubeSet q).image (dotCube ![-a0, a1, a2])).card =
    ((cubeSet q).image (dotCube ![a0, a1, a2])).card := by
  by_cases hq : q = 0
  · subst hq; simp [cubeSet]
  let c : ℤ := a0 * ((q - 1 : ℕ) : ℤ)
  have hshift : (cubeSet q).image (dotCube ![-a0, a1, a2]) =
      ((cubeSet q).image (dotCube ![a0, a1, a2])).image (fun z => z - c) := by
    ext z
    simp only [Finset.mem_image, cubeSet, Finset.mem_product, Finset.mem_range]
    constructor
    · rintro ⟨⟨r, j, t⟩, ⟨hr, hj, ht⟩, rfl⟩
      refine ⟨dotCube ![a0, a1, a2] (q - 1 - r, j, t),
        ⟨(q - 1 - r, j, t), ⟨by omega, hj, ht⟩, rfl⟩, ?_⟩
      simp only [dotCube, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, c]
      have hcast : ((q - 1 - r : ℕ) : ℤ) = ((q - 1 : ℕ) : ℤ) - (r : ℤ) := by omega
      rw [hcast]; ring
    · rintro ⟨_, ⟨⟨r, j, t⟩, ⟨hr, hj, ht⟩, rfl⟩, rfl⟩
      refine ⟨(q - 1 - r, j, t), ⟨by omega, hj, ht⟩, ?_⟩
      simp only [dotCube, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, c]
      have hcast : ((q - 1 - r : ℕ) : ℤ) = ((q - 1 : ℕ) : ℤ) - (r : ℤ) := by omega
      rw [hcast]; ring
  rw [hshift, Finset.card_image_of_injective _ (fun x y h => by linarith)]

private lemma card_image_dotCube_swap01 (q : ℕ) (a0 a1 a2 : ℤ) :
    ((cubeSet q).image (dotCube ![a1, a0, a2])).card =
    ((cubeSet q).image (dotCube ![a0, a1, a2])).card := by
  congr 1
  ext z
  simp only [Finset.mem_image, cubeSet, Finset.mem_product, Finset.mem_range, dotCube,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
  constructor
  · rintro ⟨⟨r, j, t⟩, ⟨hr, hj, ht⟩, rfl⟩
    exact ⟨(j, r, t), ⟨hj, hr, ht⟩, by ring⟩
  · rintro ⟨⟨r, j, t⟩, ⟨hr, hj, ht⟩, rfl⟩
    exact ⟨(j, r, t), ⟨hj, hr, ht⟩, by ring⟩

private lemma card_image_dotCube_swap02 (q : ℕ) (a0 a1 a2 : ℤ) :
    ((cubeSet q).image (dotCube ![a2, a1, a0])).card =
    ((cubeSet q).image (dotCube ![a0, a1, a2])).card := by
  congr 1
  ext z
  simp only [Finset.mem_image, cubeSet, Finset.mem_product, Finset.mem_range, dotCube,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
  constructor
  · rintro ⟨⟨r, j, t⟩, ⟨hr, hj, ht⟩, rfl⟩
    exact ⟨(t, j, r), ⟨ht, hj, hr⟩, by ring⟩
  · rintro ⟨⟨r, j, t⟩, ⟨hr, hj, ht⟩, rfl⟩
    exact ⟨(t, j, r), ⟨ht, hj, hr⟩, by ring⟩

/-- ** Cube-Projection Lemma `(G1)`:**
For every `q : ℕ` and every primitive integer triple `a : Fin 3 → ℤ` (automatically nonzero,
handling negative coordinates, zero coordinates, and `A = 1`),
`q * min q (vecInfNorm a) ≤ ((cubeSet q).image (dotCube a)).card`. -/
theorem cube_projection_lower_bound (q : ℕ) (a : Fin 3 → ℤ) (hprim : IsPrimitive3 a) :
    q * min q (vecInfNorm a) ≤ ((cubeSet q).image (dotCube a)).card := by
  have ha_eq : a = ![a 0, a 1, a 2] := by
    ext i; fin_cases i <;> rfl
  set A := vecInfNorm a
  have hA_pos : 0 < A := by
    by_contra h0
    have hA0 : A = 0 := by omega
    have h0' : (a 0).natAbs = 0 := by simp [A, vecInfNorm] at hA0; omega
    have h1' : (a 1).natAbs = 0 := by simp [A, vecInfNorm] at hA0; omega
    have h2' : (a 2).natAbs = 0 := by simp [A, vecInfNorm] at hA0; omega
    unfold IsPrimitive3 at hprim
    rw [h0', h1', h2'] at hprim
    norm_num at hprim
  have hcase : ∀ (x y z : ℤ), x.natAbs = A →
      Nat.gcd x.natAbs (Nat.gcd y.natAbs z.natAbs) = 1 →
      q * min q A ≤ ((cubeSet q).image (dotCube ![x, y, z])).card := by
    intro x y z hx hg
    rcases Int.natAbs_eq x with hpos | hneg
    · have hxeq : x = (A : ℤ) := by omega
      rw [hxeq]
      exact cube_projection_pos_lead q A hA_pos y z (hx ▸ hg)
    · have hxeq : -x = (A : ℤ) := by omega
      rw [← card_image_dotCube_neg0 q x y z, hxeq]
      exact cube_projection_pos_lead q A hA_pos y z (hx ▸ hg)
  rw [ha_eq]
  -- Pick which of `|a 0|, |a 1|, |a 2|` attains `A = vecInfNorm a`.
  by_cases h0 : (a 0).natAbs = A
  · exact hcase (a 0) (a 1) (a 2) h0 hprim
  · by_cases h1 : (a 1).natAbs = A
    · rw [← card_image_dotCube_swap01]
      have hg1 : Nat.gcd (a 1).natAbs (Nat.gcd (a 0).natAbs (a 2).natAbs) = 1 := by
        rw [← Nat.gcd_assoc, Nat.gcd_comm (a 1).natAbs (a 0).natAbs, Nat.gcd_assoc]
        exact hprim
      exact hcase (a 1) (a 0) (a 2) h1 hg1
    · have h2 : (a 2).natAbs = A := by
        dsimp only [A, vecInfNorm] at h0 h1 ⊢
        omega
      rw [← card_image_dotCube_swap02]
      have hg2 : Nat.gcd (a 2).natAbs (Nat.gcd (a 1).natAbs (a 0).natAbs) = 1 := by
        rw [Nat.gcd_comm (a 1).natAbs (a 0).natAbs, ← Nat.gcd_assoc,
          Nat.gcd_comm (a 2).natAbs, Nat.gcd_assoc, Nat.gcd_comm (a 2).natAbs (a 1).natAbs]
        exact hprim
      exact hcase (a 2) (a 1) (a 0) h2 hg2

/-- ** Cube-Projection Short-Relation Corollary `(G2)`:**
If `a : Fin 3 → ℤ` is primitive and `|(a · [0, q)^3)| ≤ D < q^2`, then `vecInfNorm a * q ≤ D`. -/
theorem cube_projection_short_relation (q D : ℕ) (a : Fin 3 → ℤ)
    (hprim : IsPrimitive3 a)
    (hcard : ((cubeSet q).image (dotCube a)).card ≤ D)
    (hDq : D < q * q) :
    vecInfNorm a * q ≤ D := by
  have hlb := le_trans (cube_projection_lower_bound q a hprim) hcard
  by_cases hAq : q ≤ vecInfNorm a
  · rw [min_eq_left hAq] at hlb
    omega
  · rw [min_eq_right (le_of_not_ge hAq)] at hlb
    rw [mul_comm]
    exact hlb

/-! ## Section 2: Primitive Pullback Injectivity & Double-Pivot Height Transfer -/

/-- The rational additive projection `φ_c(r, j, t) = (r - (c_0/c_2) t, j - (c_1/c_2) t)`. -/
def phiMap (c : Fin 3 → ℤ) (p : ℕ × ℕ × ℕ) : ℚ × ℚ :=
  ((p.1 : ℚ) - (c 0 : ℚ) / (c 2 : ℚ) * (p.2.2 : ℚ),
   (p.2.1 : ℚ) - (c 1 : ℚ) / (c 2 : ℚ) * (p.2.2 : ℚ))

/-- **Primitive Pullback Injectivity:**
If `c : Fin 3 → ℤ` is primitive with `c 2 ≠ 0` and `q ≤ vecInfNorm c`, then `φ_c` is
injective on `cubeSet q = [0, q)^3`. -/
theorem primitive_pullback_injective (q : ℕ) (c : Fin 3 → ℤ)
    (hprim : IsPrimitive3 c) (hc2 : c 2 ≠ 0) (hq : q ≤ vecInfNorm c) :
    Set.InjOn (phiMap c) (cubeSet q : Set (ℕ × ℕ × ℕ)) := by
  intro ⟨r1, j1, t1⟩ h1 ⟨r2, j2, t2⟩ h2 heq
  rcases Finset.mem_product.mp (Finset.mem_coe.mp h1) with ⟨hr1, hjt1⟩
  rcases Finset.mem_product.mp hjt1 with ⟨hj1, ht1⟩
  rcases Finset.mem_product.mp (Finset.mem_coe.mp h2) with ⟨hr2, hjt2⟩
  rcases Finset.mem_product.mp hjt2 with ⟨hj2, ht2⟩
  have hr1' : r1 < q := Finset.mem_range.mp hr1
  have hj1' : j1 < q := Finset.mem_range.mp hj1
  have ht1' : t1 < q := Finset.mem_range.mp ht1
  have hr2' : r2 < q := Finset.mem_range.mp hr2
  have hj2' : j2 < q := Finset.mem_range.mp hj2
  have ht2' : t2 < q := Finset.mem_range.mp ht2
  have hc2q : (c 2 : ℚ) ≠ 0 := Int.cast_ne_zero.mpr hc2
  have hfst := congrArg Prod.fst heq
  have hsnd := congrArg Prod.snd heq
  dsimp only [phiMap] at hfst hsnd
  -- Clear denominator `c 2` in `ℤ`: `c 2 * dr = c 0 * dt` and `c 2 * dj = c 1 * dt`.
  let dr : ℤ := (r1 : ℤ) - (r2 : ℤ)
  let dj : ℤ := (j1 : ℤ) - (j2 : ℤ)
  let dt : ℤ := (t1 : ℤ) - (t2 : ℤ)
  have hdr_eq : c 2 * dr = c 0 * dt := by
    have hq_eq : ((c 2 * dr : ℤ) : ℚ) = ((c 0 * dt : ℤ) : ℚ) := by
      simp only [dr, dt, Int.cast_mul, Int.cast_sub, Int.cast_natCast]
      field_simp [hc2q] at hfst
      linarith
    exact Int.cast_injective hq_eq
  have hdj_eq : c 2 * dj = c 1 * dt := by
    have hq_eq : ((c 2 * dj : ℤ) : ℚ) = ((c 1 * dt : ℤ) : ℚ) := by
      simp only [dj, dt, Int.cast_mul, Int.cast_sub, Int.cast_natCast]
      field_simp [hc2q] at hsnd
      linarith
    exact Int.cast_injective hq_eq
  -- By primitivity `u_0 c_0 + u_1 c_1 + u_2 c_2 = 1`, `c 2 ∣ dt` so `(dr, dj, dt) = k • c`.
  have hbez : ∃ u0 u1 u2 : ℤ, u0 * c 0 + u1 * c 1 + u2 * c 2 = 1 := by
    let g := Nat.gcd (c 1).natAbs (c 2).natAbs
    have hg_eq : (g : ℤ) = (Int.gcd (c 1) (c 2) : ℤ) := rfl
    have hbc : Int.gcdA (c 1) (c 2) * c 1 + Int.gcdB (c 1) (c 2) * c 2 = (g : ℤ) := by
      rw [hg_eq]
      have h := Int.gcd_eq_gcd_ab (c 1) (c 2); linarith
    have h0g : Int.gcd (c 0) (g : ℤ) = 1 := by
      unfold IsPrimitive3 at hprim
      simpa [Int.gcd, g] using hprim
    have h1 := Int.gcd_eq_gcd_ab (c 0) (g : ℤ)
    rw [h0g] at h1
    refine ⟨Int.gcdA (c 0) (g : ℤ), Int.gcdB (c 0) (g : ℤ) * Int.gcdA (c 1) (c 2),
            Int.gcdB (c 0) (g : ℤ) * Int.gcdB (c 1) (c 2), ?_⟩
    calc Int.gcdA (c 0) (g : ℤ) * c 0 +
          (Int.gcdB (c 0) (g : ℤ) * Int.gcdA (c 1) (c 2)) * c 1 +
          (Int.gcdB (c 0) (g : ℤ) * Int.gcdB (c 1) (c 2)) * c 2
        = c 0 * Int.gcdA (c 0) (g : ℤ) +
            (Int.gcdA (c 1) (c 2) * c 1 + Int.gcdB (c 1) (c 2) * c 2) * Int.gcdB (c 0) (g : ℤ) := by ring
      _ = c 0 * Int.gcdA (c 0) (g : ℤ) + (g : ℤ) * Int.gcdB (c 0) (g : ℤ) := by rw [hbc]
      _ = 1 := by simpa using h1.symm
  rcases hbez with ⟨u0, u1, u2, huv⟩
  let k : ℤ := u0 * dr + u1 * dj + u2 * dt
  have hdt_k : dt = k * c 2 := by
    calc dt = (u0 * c 0 + u1 * c 1 + u2 * c 2) * dt := by rw [huv, one_mul]
      _ = u0 * (c 0 * dt) + u1 * (c 1 * dt) + u2 * dt * c 2 := by ring
      _ = u0 * (c 2 * dr) + u1 * (c 2 * dj) + u2 * dt * c 2 := by rw [← hdr_eq, ← hdj_eq]
      _ = k * c 2 := by dsimp only [k]; ring
  have hdr_k : dr = k * c 0 := by
    apply mul_left_cancel₀ hc2
    rw [hdr_eq, hdt_k]; ring
  have hdj_k : dj = k * c 1 := by
    apply mul_left_cancel₀ hc2
    rw [hdj_eq, hdt_k]; ring
  -- Since `|dr|, |dj|, |dt| < q ≤ max |c_i|`, `k` must be `0`.
  have hk0 : k = 0 := by
    by_contra hkne
    have hk1 : 1 ≤ k.natAbs := Int.natAbs_pos.mpr hkne
    have hlt_r : dr.natAbs < q := by dsimp only [dr]; omega
    have hlt_j : dj.natAbs < q := by dsimp only [dj]; omega
    have hlt_t : dt.natAbs < q := by dsimp only [dt]; omega
    have h0_lt : (c 0).natAbs < q := by
      have := congrArg Int.natAbs hdr_k
      rw [Int.natAbs_mul] at this
      have : (c 0).natAbs ≤ k.natAbs * (c 0).natAbs := Nat.le_mul_of_pos_left _ hk1
      omega
    have h1_lt : (c 1).natAbs < q := by
      have := congrArg Int.natAbs hdj_k
      rw [Int.natAbs_mul] at this
      have : (c 1).natAbs ≤ k.natAbs * (c 1).natAbs := Nat.le_mul_of_pos_left _ hk1
      omega
    have h2_lt : (c 2).natAbs < q := by
      have := congrArg Int.natAbs hdt_k
      rw [Int.natAbs_mul] at this
      have : (c 2).natAbs ≤ k.natAbs * (c 2).natAbs := Nat.le_mul_of_pos_left _ hk1
      omega
    unfold vecInfNorm at hq
    omega
  rw [hk0, zero_mul] at hdr_k hdj_k hdt_k
  have hr_eq : r1 = r2 := by dsimp only [dr] at hdr_k; omega
  have hj_eq : j1 = j2 := by dsimp only [dj] at hdj_k; omega
  have ht_eq : t1 = t2 := by dsimp only [dt] at hdt_k; omega
  exact Prod.ext hr_eq (Prod.ext hj_eq ht_eq)

/-- **Exact Short-Relation Multiplicative Reduction:**
If `a · c = 0` with `a 2 ≠ 0` and `c ≠ 0`, then `(c 0, c 1) ≠ (0, 0)` automatically, and
for any nonzero rational bases `γ_1, γ_2, γ_3 ∈ ℚ^×`, setting
`η_1 = γ_1^{a_2} γ_3^{-a_0}` and `η_2 = γ_2^{a_2} γ_3^{-a_1}` yields
`η_1^{c_0} η_2^{c_1} = (γ_1^{c_0} γ_2^{c_1} γ_3^{c_2})^{a_2}`. -/
theorem short_relation_power_identity
    (a c : Fin 3 → ℤ)
    (horth : a 0 * c 0 + a 1 * c 1 + a 2 * c 2 = 0)
    (ha2 : a 2 ≠ 0) (hc_ne : c 0 ≠ 0 ∨ c 1 ≠ 0 ∨ c 2 ≠ 0)
    (g1 g2 g3 : ℚ) (_hg1 : g1 ≠ 0) (_hg2 : g2 ≠ 0) (hg3 : g3 ≠ 0) :
    (c 0 ≠ 0 ∨ c 1 ≠ 0) ∧
    (g1 ^ a 2 * g3 ^ (-a 0)) ^ c 0 * (g2 ^ a 2 * g3 ^ (-a 1)) ^ c 1 =
      (g1 ^ c 0 * g2 ^ c 1 * g3 ^ c 2) ^ a 2 := by
  constructor
  · by_contra h01
    push Not at h01
    rcases h01 with ⟨hc0, hc1⟩
    rw [hc0, hc1, mul_zero, mul_zero, add_zero, zero_add] at horth
    have hc2 : c 2 = 0 := (mul_eq_zero.mp horth).resolve_left ha2
    rcases hc_ne with h | h | h <;> contradiction
  · have h3_exp : (-a 0) * c 0 + (-a 1) * c 1 = c 2 * a 2 := by linarith
    rw [mul_zpow, mul_zpow, mul_zpow, mul_zpow]
    simp only [← zpow_mul]
    rw [show g1 ^ (a 2 * c 0) * g3 ^ (-a 0 * c 0) * (g2 ^ (a 2 * c 1) * g3 ^ (-a 1 * c 1)) =
        g1 ^ (c 0 * a 2) * g2 ^ (c 1 * a 2) * (g3 ^ (-a 0 * c 0) * g3 ^ (-a 1 * c 1)) by
      rw [mul_comm (a 2) (c 0), mul_comm (a 2) (c 1)]; ring]
    rw [← zpow_add₀ hg3, h3_exp]

/-! ## Section 3: H1b Structured Jet Degree-Multiset & All-Perturbation-Minor Cutoff -/

/-- Exact row count `N = ∑_{a < K} (K - a) * L = K * (K + 1) * L / 2`. -/
def jetRowCount (K L : ℕ) : ℕ :=
  ∑ a ∈ Finset.range K, (K - a) * L

/-- Exact polynomial-degree row sum `W_0 = L * ∑_{k < K} ∑_{m < K - k} (k + m)`. -/
def jetPolyDegreeSum (K L : ℕ) : ℕ :=
  L * ∑ k ∈ Finset.range K, ∑ m ∈ Finset.range (K - k), (k + m)

/-- Exact total initial-degree sum `Θ(N) = ∑_{a < K} ∑_{c < (K - a) * L} (a + c)`. -/
def jetFullInitialSum (K L : ℕ) : ℕ :=
  ∑ a ∈ Finset.range K, ∑ c ∈ Finset.range ((K - a) * L), (a + c)

/-- ** H1b Exact Jet Degree-Spectrum Closed Forms:**
For all `K, L : ℕ`:
1. `2 * N = K * (K + 1) * L`,
2. `3 * W_0 = L * K * (K + 1) * (K - 1)`,
3. When `1 ≤ L`, `W_0 ≤ Θ(N)` and `12 * (Θ(N) - W_0) = L * (L - 1) * K * (K + 1) * (2 * K + 1)`,
4. When `1 ≤ L`, `6 * (Θ(N) - W_0) = N * (2 * K + 1) * (L - 1)` (vanishing at `L = 1`, growing
   quadratically in `N` along `K = 1`, and scaling as `Θ(N * K * L)` in general),
5. Exact maximum element `K * L - 1`: `∀ a < K, ∀ c < (K - a) * L, a + c + 1 ≤ K * L`,
   attained at `(0, K * L - 1)` whenever `1 ≤ K` and `1 ≤ L`. -/
theorem jet_degree_spectrum_closed_forms (K L : ℕ) :
    2 * jetRowCount K L = K * (K + 1) * L ∧
    3 * jetPolyDegreeSum K L = L * K * (K + 1) * (K - 1) ∧
    (1 ≤ L → jetPolyDegreeSum K L ≤ jetFullInitialSum K L ∧
      12 * (jetFullInitialSum K L - jetPolyDegreeSum K L) =
        L * (L - 1) * K * (K + 1) * (2 * K + 1) ∧
      6 * (jetFullInitialSum K L - jetPolyDegreeSum K L) =
        jetRowCount K L * (2 * K + 1) * (L - 1)) ∧
    (∀ a c : ℕ, a < K → c < (K - a) * L → a + c + 1 ≤ K * L) ∧
    (1 ≤ K → 1 ≤ L → ∃ a c : ℕ, a < K ∧ c < (K - a) * L ∧ a + c = K * L - 1) := by
  have hsum_id : ∀ n : ℕ, 2 * (∑ i ∈ Finset.range n, i) = n * (n - 1) := by
    intro n
    induction n with
    | zero => simp
    | succ m ih =>
        rw [Finset.sum_range_succ, mul_add, ih]
        cases m with
        | zero => simp
        | succ k => simp; ring
  have hsum_sq : ∀ n : ℕ, 6 * (∑ i ∈ Finset.range n, (i + 1) ^ 2) = n * (n + 1) * (2 * n + 1) := by
    intro n
    induction n with
    | zero => simp
    | succ m ih =>
        rw [Finset.sum_range_succ, mul_add, ih]
        ring
  have hN : 2 * jetRowCount K L = K * (K + 1) * L := by
    unfold jetRowCount
    induction K with
    | zero => simp
    | succ m ih =>
        have hstep : ∑ a ∈ Finset.range (m + 1), (m + 1 - a) * L =
            (m + 1) * L + ∑ a ∈ Finset.range m, (m - a) * L := by
          rw [Finset.sum_range_succ']
          simp only [Nat.sub_zero, Nat.succ_sub_succ, add_comm]
        rw [hstep, mul_add, ih]
        ring
  have hW0 : 3 * jetPolyDegreeSum K L = L * K * (K + 1) * (K - 1) := by
    unfold jetPolyDegreeSum
    have hinner : ∀ n : ℕ,
        3 * (∑ k ∈ Finset.range n, ∑ m ∈ Finset.range (n - k), (k + m)) =
          n * (n + 1) * (n - 1) := by
      intro n
      induction n with
      | zero => simp
      | succ r ih =>
          have hsplit :
              ∑ k ∈ Finset.range (r + 1), ∑ m ∈ Finset.range (r + 1 - k), (k + m) =
              (∑ k ∈ Finset.range r, ∑ m ∈ Finset.range (r - k), (k + m)) +
                r * (r + 1) := by
            rw [Finset.sum_range_succ, show r + 1 - r = 1 by omega, Finset.range_one,
              Finset.sum_singleton, add_zero]
            have hterm : ∀ k ∈ Finset.range r,
                ∑ m ∈ Finset.range (r + 1 - k), (k + m) =
                  (∑ m ∈ Finset.range (r - k), (k + m)) + r := by
              intro k hk
              have hkr := Finset.mem_range.mp hk
              rw [show r + 1 - k = (r - k) + 1 by omega, Finset.sum_range_succ]
              omega
            rw [Finset.sum_congr rfl hterm, Finset.sum_add_distrib, Finset.sum_const,
              Finset.card_range, smul_eq_mul]
            ring
          rw [hsplit, mul_add, ih]
          cases r with
          | zero => simp
          | succ s => simp; ring
    calc 3 * (L * ∑ k ∈ Finset.range K, ∑ m ∈ Finset.range (K - k), (k + m))
        = L * (3 * ∑ k ∈ Finset.range K, ∑ m ∈ Finset.range (K - k), (k + m)) := by ring
      _ = L * (K * (K + 1) * (K - 1)) := by rw [hinner K]
      _ = L * K * (K + 1) * (K - 1) := by ring
  have hTheta : ∀ n : ℕ, 1 ≤ L →
      12 * jetFullInitialSum n L =
        4 * L * n * (n + 1) * (n - 1) + L * (L - 1) * n * (n + 1) * (2 * n + 1) := by
    intro n hL
    unfold jetFullInitialSum
    induction n with
    | zero => simp
    | succ r ih =>
        have hstep : ∑ a ∈ Finset.range (r + 1), ∑ c ∈ Finset.range ((r + 1 - a) * L), (a + c) =
            (∑ c ∈ Finset.range ((r + 1) * L), c) +
            ∑ a ∈ Finset.range r, ∑ c ∈ Finset.range ((r - a) * L), (a + 1 + c) := by
          rw [Finset.sum_range_succ']
          simp only [Nat.sub_zero, Nat.succ_sub_succ, add_comm, add_zero]
        have hshift :
            ∑ a ∈ Finset.range r, ∑ c ∈ Finset.range ((r - a) * L), (a + 1 + c) =
            (∑ a ∈ Finset.range r, ∑ c ∈ Finset.range ((r - a) * L), (a + c)) +
              jetRowCount r L := by
          unfold jetRowCount
          rw [← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun a _ => ?_
          have : ∑ c ∈ Finset.range ((r - a) * L), (a + 1 + c) =
              ∑ c ∈ Finset.range ((r - a) * L), ((a + c) + 1) :=
            Finset.sum_congr rfl fun c _ => by omega
          rw [this, Finset.sum_add_distrib, Finset.sum_const, Finset.card_range, smul_eq_mul, mul_one]
        have hfirst : 2 * (∑ c ∈ Finset.range ((r + 1) * L), c) =
            ((r + 1) * L) * ((r + 1) * L - 1) := hsum_id ((r + 1) * L)
        have hN_r : 2 * jetRowCount r L = r * (r + 1) * L := by
          -- Reuse the same proof for `r`
          unfold jetRowCount
          clear hN hW0 ih hstep hshift hfirst
          induction r with
          | zero => simp
          | succ s ihs =>
              have hs : ∑ a ∈ Finset.range (s + 1), (s + 1 - a) * L =
                  (s + 1) * L + ∑ a ∈ Finset.range s, (s - a) * L := by
                rw [Finset.sum_range_succ']
                simp only [Nat.sub_zero, Nat.succ_sub_succ, add_comm]
              rw [hs, mul_add, ihs]; ring
        rw [hstep, hshift]
        have h12 :
            12 * ((∑ c ∈ Finset.range ((r + 1) * L), c) +
              ((∑ a ∈ Finset.range r, ∑ c ∈ Finset.range ((r - a) * L), (a + c)) + jetRowCount r L)) =
            6 * (2 * ∑ c ∈ Finset.range ((r + 1) * L), c) +
            12 * (∑ a ∈ Finset.range r, ∑ c ∈ Finset.range ((r - a) * L), (a + c)) +
            6 * (2 * jetRowCount r L) := by ring
        rw [h12, hfirst, ih, hN_r]
        cases L with
        | zero => omega
        | succ L' =>
            cases r with
            | zero => simp; ring
            | succ r' =>
                have hpos : 1 ≤ (r' + 1 + 1) * (L' + 1) := by nlinarith
                have hpos_r : 1 ≤ r' + 1 := by omega
                have hpos_r2 : 1 ≤ r' + 1 + 1 := by omega
                have hpos_L : 1 ≤ L' + 1 := by omega
                have hsub_r : r' + 1 + 1 - 1 = r' + 1 := by omega
                rw [hsub_r]
                zify [hpos, hpos_r, hpos_r2, hpos_L]
                ring
  refine ⟨hN, hW0, fun hL => ?_, fun a c ha hc => ?_, fun hK hL => ?_⟩
  · have hT := hTheta K hL
    have h4W : 12 * jetPolyDegreeSum K L = 4 * L * K * (K + 1) * (K - 1) := by
      calc 12 * jetPolyDegreeSum K L = 4 * (3 * jetPolyDegreeSum K L) := by ring
        _ = 4 * (L * K * (K + 1) * (K - 1)) := by rw [hW0]
        _ = 4 * L * K * (K + 1) * (K - 1) := by ring
    have hle : jetPolyDegreeSum K L ≤ jetFullInitialSum K L := by omega
    have hdiff12 : 12 * (jetFullInitialSum K L - jetPolyDegreeSum K L) =
        L * (L - 1) * K * (K + 1) * (2 * K + 1) := by omega
    have hdiff6 : 6 * (jetFullInitialSum K L - jetPolyDegreeSum K L) =
        jetRowCount K L * (2 * K + 1) * (L - 1) := by
      have h2 : 2 * (6 * (jetFullInitialSum K L - jetPolyDegreeSum K L)) =
          2 * (jetRowCount K L * (2 * K + 1) * (L - 1)) := by
        calc 2 * (6 * (jetFullInitialSum K L - jetPolyDegreeSum K L))
            = 12 * (jetFullInitialSum K L - jetPolyDegreeSum K L) := by ring
          _ = L * (L - 1) * K * (K + 1) * (2 * K + 1) := hdiff12
          _ = (K * (K + 1) * L) * (2 * K + 1) * (L - 1) := by ring
          _ = (2 * jetRowCount K L) * (2 * K + 1) * (L - 1) := by rw [← hN]
          _ = 2 * (jetRowCount K L * (2 * K + 1) * (L - 1)) := by ring
      omega
    exact ⟨hle, hdiff12, hdiff6⟩
  · -- `a < K` and `c < (K - a) * L` imply `a + c + 1 ≤ K * L` (for `L = 0`, `c < 0` is vacuous).
    cases L with
    | zero => simp at hc
    | succ L' =>
        have h1 : a + (K - a) * (L' + 1) ≤ K * (L' + 1) := by
          have : a ≤ a * (L' + 1) := Nat.le_mul_of_pos_right a (Nat.succ_pos L')
          have hmul : a * (L' + 1) + (K - a) * (L' + 1) = K * (L' + 1) := by
            rw [← Nat.add_mul, Nat.add_sub_of_le (le_of_lt ha)]
          omega
        omega
  · refine ⟨0, K * L - 1, by omega, ?_, by omega⟩
    have hKL_pos : 1 ≤ K * L := Nat.mul_pos hK hL
    simp only [Nat.sub_zero]
    omega

/-- ** H1b Numerical Cutoff Minimization `(D3*)`:**
For any degree sequence `d : ℕ → ℕ` bounded above by `M_max` on `[0, N)`, let
`Θ(j) = ∑_{i < j} d i`. Whenever `s * M_max ≤ V`, the numerical expression
`min_{0 ≤ j ≤ N} ((N - j) * V + s * Θ(j))` is minimized at `j = N`.
Applying this inequality to partial perturbation minors requires a separate proof
bounding each minor's `p`-adic valuation in terms of `(N - j) * V + s * Θ(j)`. -/
theorem partial_minor_cutoff_attained_at_full (N s V M_max : ℕ) (d : ℕ → ℕ)
    (hbound : ∀ i < N, d i ≤ M_max) (hV : s * M_max ≤ V) :
    ∀ j ≤ N,
      s * (∑ i ∈ Finset.range N, d i) ≤ (N - j) * V + s * (∑ i ∈ Finset.range j, d i) := by
  intro j hj
  have hsplit : ∑ i ∈ Finset.range N, d i =
      (∑ i ∈ Finset.range j, d i) + ∑ i ∈ Finset.Ico j N, d i := by
    rw [Finset.sum_range_add_sum_Ico d hj]
  have htail : ∑ i ∈ Finset.Ico j N, d i ≤ (N - j) * M_max := by
    calc ∑ i ∈ Finset.Ico j N, d i
        ≤ ∑ _i ∈ Finset.Ico j N, M_max :=
          Finset.sum_le_sum fun i hi => hbound i (Finset.mem_Ico.mp hi).2
      _ = (N - j) * M_max := by simp [Nat.card_Ico]
  calc s * (∑ i ∈ Finset.range N, d i)
      = s * (∑ i ∈ Finset.range j, d i) + s * (∑ i ∈ Finset.Ico j N, d i) := by
          rw [hsplit, mul_add]
    _ ≤ s * (∑ i ∈ Finset.range j, d i) + s * ((N - j) * M_max) :=
          Nat.add_le_add_left (Nat.mul_le_mul_left s htail) _
    _ = s * (∑ i ∈ Finset.range j, d i) + (N - j) * (s * M_max) := by ring
    _ ≤ s * (∑ i ∈ Finset.range j, d i) + (N - j) * V :=
          Nat.add_le_add_left (Nat.mul_le_mul_left (N - j) hV) _
    _ = (N - j) * V + s * (∑ i ∈ Finset.range j, d i) := by ring

/-! ## Section 4: `Complex`-Free Real Logarithm Interface, Height Transfer, and `M < 10^30` Closure -/

/-- Minimal 2-axiom `Complex`-free specification of the natural logarithm on `(0, ∞)`.
This keeps the module itself free of `Mathlib.Data.Complex.Exponential` (note that in the
pinned Mathlib version, the standard proof that `Real.log` instantiates these two axioms
passes through the complex exponential transitively). -/
structure RealLogSpec where
  /-- Logarithm map `L : ℝ → ℝ`. -/
  L : ℝ → ℝ
  /-- Multiplicative homomorphism on positive reals. -/
  map_mul : ∀ {x y : ℝ}, 0 < x → 0 < y → L (x * y) = L x + L y
  /-- Tangent-line upper bound `L(x) ≤ x - 1` on positive reals. -/
  le_sub_one : ∀ {x : ℝ}, 0 < x → L x ≤ x - 1

namespace RealLogSpec

lemma map_one (S : RealLogSpec) : S.L 1 = 0 := by
  have h := S.map_mul (x := 1) (y := 1) zero_lt_one zero_lt_one
  rw [mul_one] at h
  linarith

lemma map_inv (S : RealLogSpec) {x : ℝ} (hx : 0 < x) : S.L x⁻¹ = -S.L x := by
  have h := S.map_mul hx (inv_pos.mpr hx)
  rw [mul_inv_cancel₀ (ne_of_gt hx), S.map_one] at h
  linarith

lemma map_div (S : RealLogSpec) {x y : ℝ} (hx : 0 < x) (hy : 0 < y) :
    S.L (x / y) = S.L x - S.L y := by
  rw [div_eq_mul_inv, S.map_mul hx (inv_pos.mpr hy), S.map_inv hy]
  ring

lemma one_sub_inv_le (S : RealLogSpec) {x : ℝ} (hx : 0 < x) : 1 - x⁻¹ ≤ S.L x := by
  have h := S.le_sub_one (inv_pos.mpr hx)
  rw [S.map_inv hx] at h
  linarith

lemma strictMonoOn_pos (S : RealLogSpec) {x y : ℝ} (hx : 0 < x) (hxy : x < y) :
    S.L x < S.L y := by
  have hy : 0 < y := lt_trans hx hxy
  have hdiv := S.one_sub_inv_le (div_pos hy hx)
  rw [S.map_div hy hx, inv_div] at hdiv
  have hlt1 : x / y < 1 := (div_lt_one hy).mpr hxy
  linarith

lemma monoOn_pos (S : RealLogSpec) {x y : ℝ} (hx : 0 < x) (hxy : x ≤ y) :
    S.L x ≤ S.L y := by
  rcases eq_or_lt_of_le hxy with rfl | hlt
  · exact le_rfl
  · exact le_of_lt (S.strictMonoOn_pos hx hlt)

lemma map_pow (S : RealLogSpec) {x : ℝ} (hx : 0 < x) :
    ∀ n : ℕ, S.L (x ^ n) = (n : ℝ) * S.L x
  | 0 => by simp [S.map_one]
  | n + 1 => by
      rw [pow_succ, S.map_mul (pow_pos hx n) hx, S.map_pow hx n]
      push_cast; ring

lemma map_zpow (S : RealLogSpec) {x : ℝ} (hx : 0 < x) (n : ℤ) :
    S.L (x ^ n) = (n : ℝ) * S.L x := by
  cases n with
  | ofNat k => simpa using S.map_pow hx k
  | negSucc k =>
      rw [zpow_negSucc, S.map_inv (pow_pos hx (k + 1)), S.map_pow hx (k + 1)]
      push_cast; ring

/-- Exact elementary telescoping bounds `2/3 < L 2 < 72/100` (and `1/2 < L 2`) using only
10 rational steps `2 = ∏_{k=10}^{19} (k+1)/k` and `L(u) ≤ u - 1` (zero `Complex`, zero series). -/
theorem log_two_bounds (S : RealLogSpec) :
    (2 / 3 : ℝ) < S.L 2 ∧ S.L 2 < (72 / 100 : ℝ) := by
  have htel : S.L 2 = ∑ k ∈ Finset.Ico (10 : ℕ) 20, S.L (((k + 1 : ℕ) : ℝ) / (k : ℝ)) := by
    have hstep : ∀ k ∈ Finset.Ico (10 : ℕ) 20,
        S.L (((k + 1 : ℕ) : ℝ) / (k : ℝ)) = S.L ((k + 1 : ℕ) : ℝ) - S.L (k : ℝ) := by
      intro k hk
      have hk10 := (Finset.mem_Ico.mp hk).1
      exact S.map_div (by positivity) (by positivity)
    rw [Finset.sum_congr rfl hstep]
    have hcalc :
        ∑ k ∈ Finset.Ico (10 : ℕ) 20, (S.L ((k + 1 : ℕ) : ℝ) - S.L (k : ℝ)) =
          S.L (20 : ℝ) - S.L (10 : ℝ) := by
      rw [Finset.sum_Ico_eq_sum_range]
      simp only [show 20 - 10 = 10 by decide, Finset.sum_range_succ, Finset.sum_range_zero]
      norm_num
    rw [hcalc, ← S.map_div (by norm_num : (0 : ℝ) < 20) (by norm_num : (0 : ℝ) < 10)]
    norm_num
  constructor
  · have hlb : ∑ k ∈ Finset.Ico (10 : ℕ) 20, (1 : ℝ) / ((k + 1 : ℕ) : ℝ) ≤
        ∑ k ∈ Finset.Ico (10 : ℕ) 20, S.L (((k + 1 : ℕ) : ℝ) / (k : ℝ)) := by
      refine Finset.sum_le_sum fun k hk => ?_
      have hk10 := (Finset.mem_Ico.mp hk).1
      have hpos : (0 : ℝ) < ((k + 1 : ℕ) : ℝ) / (k : ℝ) := by positivity
      have h1 := S.one_sub_inv_le hpos
      rw [inv_div] at h1
      have hsub : 1 - (k : ℝ) / ((k + 1 : ℕ) : ℝ) = 1 / ((k + 1 : ℕ) : ℝ) := by
        have hne : ((k + 1 : ℕ) : ℝ) ≠ 0 := by positivity
        field_simp [hne]; push_cast; ring
      linarith
    have hnum : (2 / 3 : ℝ) < ∑ k ∈ Finset.Ico (10 : ℕ) 20, (1 : ℝ) / ((k + 1 : ℕ) : ℝ) := by
      rw [Finset.sum_Ico_eq_sum_range]
      simp only [show 20 - 10 = 10 by decide, Finset.sum_range_succ, Finset.sum_range_zero]
      norm_num
    linarith
  · have hub : ∑ k ∈ Finset.Ico (10 : ℕ) 20, S.L (((k + 1 : ℕ) : ℝ) / (k : ℝ)) ≤
        ∑ k ∈ Finset.Ico (10 : ℕ) 20, (1 : ℝ) / (k : ℝ) := by
      refine Finset.sum_le_sum fun k hk => ?_
      have hk10 := (Finset.mem_Ico.mp hk).1
      have hpos : (0 : ℝ) < ((k + 1 : ℕ) : ℝ) / (k : ℝ) := by positivity
      have h1 := S.le_sub_one hpos
      have hsub : ((k + 1 : ℕ) : ℝ) / (k : ℝ) - 1 = 1 / (k : ℝ) := by
        have hne : (k : ℝ) ≠ 0 := by positivity
        field_simp [hne]; push_cast; ring
      linarith
    have hnum : ∑ k ∈ Finset.Ico (10 : ℕ) 20, (1 : ℝ) / (k : ℝ) < (72 / 100 : ℝ) := by
      rw [Finset.sum_Ico_eq_sum_range]
      simp only [show 20 - 10 = 10 by decide, Finset.sum_range_succ, Finset.sum_range_zero]
      norm_num
    linarith

/-- **Zero-Calculus, Zero-`Complex` Strict Monotonicity of `x / (L x)^4` on `4 < L x`:**
Using `s = Real.sqrt (Real.sqrt (y / x))` (`s^4 = y / x`) and `L s ≤ s - 1`, any
`0 < x < y` with `4 < L x` satisfies `x / (L x)^4 < y / (L y)^4`. -/
theorem div_log_pow4_strictMono (S : RealLogSpec) {x y : ℝ}
    (hx : 0 < x) (h4 : 4 < S.L x) (hxy : x < y) :
    x / (S.L x) ^ 4 < y / (S.L y) ^ 4 := by
  have hy : 0 < y := lt_trans hx hxy
  have hLx_pos : 0 < S.L x := by linarith
  have hLy_gt : S.L x < S.L y := S.strictMonoOn_pos hx hxy
  have hLy_pos : 0 < S.L y := lt_trans hLx_pos hLy_gt
  let s : ℝ := Real.sqrt (Real.sqrt (y / x))
  have hs_pos : 0 < s := Real.sqrt_pos.mpr (Real.sqrt_pos.mpr (div_pos hy hx))
  have hs4 : s ^ 4 = y / x := by
    dsimp only [s]
    have h1 : (Real.sqrt (Real.sqrt (y / x))) ^ 2 = Real.sqrt (y / x) :=
      Real.sq_sqrt (Real.sqrt_nonneg _)
    have h2 : (Real.sqrt (y / x)) ^ 2 = y / x := Real.sq_sqrt (le_of_lt (div_pos hy hx))
    calc (Real.sqrt (Real.sqrt (y / x))) ^ 4
        = ((Real.sqrt (Real.sqrt (y / x))) ^ 2) ^ 2 := by ring
      _ = (Real.sqrt (y / x)) ^ 2 := by rw [h1]
      _ = y / x := h2
  have h4Ls : 4 * S.L s = S.L y - S.L x := by
    have h := S.map_pow hs_pos 4
    rw [hs4, S.map_div hy hx] at h
    norm_num at h
    linarith
  have hLs_le : S.L s ≤ s - 1 := S.le_sub_one hs_pos
  have hratio_lt : S.L y / S.L x < s := by
    have hdiff_pos : 0 < S.L y - S.L x := by linarith
    have h1 : (S.L y - S.L x) / S.L x < (S.L y - S.L x) / 4 :=
      div_lt_div_of_pos_left hdiff_pos (by norm_num) h4
    have h2 : S.L y / S.L x = 1 + (S.L y - S.L x) / S.L x := by
      field_simp [ne_of_gt hLx_pos]; ring
    linarith
  have hpow4 : (S.L y / S.L x) ^ 4 < y / x := by
    rw [← hs4]
    exact pow_lt_pow_left₀ hratio_lt (le_of_lt (div_pos hLy_pos hLx_pos)) (by decide)
  rw [div_pow] at hpow4
  rw [div_lt_div_iff₀ (pow_pos hLx_pos 4) (pow_pos hLy_pos 4)]
  have hmul := (div_lt_div_iff₀ (pow_pos hLx_pos 4) hx).mp hpow4
  linarith

end RealLogSpec

/-- Rational logarithmic height `h(q) = L(max(|num(q)|, den(q)))` under `RealLogSpec`. -/
def ratHeight (S : RealLogSpec) (q : ℚ) : ℝ :=
  S.L (max (q.num.natAbs : ℝ) (q.den : ℝ))

lemma ratHeight_nonneg (S : RealLogSpec) (q : ℚ) : 0 ≤ ratHeight S q := by
  unfold ratHeight
  have hden : (1 : ℝ) ≤ (q.den : ℝ) := by exact_mod_cast q.pos
  have hmax : (1 : ℝ) ≤ max (q.num.natAbs : ℝ) (q.den : ℝ) := le_trans hden (le_max_right _ _)
  have := S.monoOn_pos zero_lt_one hmax
  rwa [S.map_one] at this

lemma ratHeight_mul_le (S : RealLogSpec) (a b : ℚ) :
    ratHeight S (a * b) ≤ ratHeight S a + ratHeight S b := by
  unfold ratHeight
  have hda : (0 : ℝ) < (a.den : ℝ) := by exact_mod_cast a.pos
  have hdb : (0 : ℝ) < (b.den : ℝ) := by exact_mod_cast b.pos
  have hma : (0 : ℝ) < max (a.num.natAbs : ℝ) (a.den : ℝ) := lt_of_lt_of_le hda (le_max_right _ _)
  have hmb : (0 : ℝ) < max (b.num.natAbs : ℝ) (b.den : ℝ) := lt_of_lt_of_le hdb (le_max_right _ _)
  have hnab : (0 : ℝ) < max ((a * b).num.natAbs : ℝ) ((a * b).den : ℝ) :=
    lt_of_lt_of_le (by exact_mod_cast (a * b).pos) (le_max_right _ _)
  rw [← S.map_mul hma hmb]
  apply S.monoOn_pos hnab
  have hnum_le : ((a * b).num.natAbs : ℝ) ≤ (a.num.natAbs : ℝ) * (b.num.natAbs : ℝ) := by
    have hnat : (a * b).num.natAbs ≤ a.num.natAbs * b.num.natAbs := by
      by_cases hab : (a * b).num = 0
      · simp [hab]
      · have hne : a.num * b.num ≠ 0 := by
          intro h0
          have hab0 : a * b = 0 := by
            rcases mul_eq_zero.mp h0 with ha | hb
            · rw [Rat.num_eq_zero.mp ha, zero_mul]
            · rw [Rat.num_eq_zero.mp hb, mul_zero]
          exact hab (by simp [hab0])
        have hda_q : (a.den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (ne_of_gt a.pos)
        have hdb_q : (b.den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (ne_of_gt b.pos)
        have hdab_q : ((a * b).den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (ne_of_gt (a * b).pos)
        have hq : ((a * b).num : ℚ) / ((a * b).den : ℚ) =
            ((a.num : ℚ) / (a.den : ℚ)) * ((b.num : ℚ) / (b.den : ℚ)) := by
          rw [Rat.num_div_den, Rat.num_div_den, Rat.num_div_den]
        have hz : (a * b).num * ((a.den : ℤ) * (b.den : ℤ)) =
            ((a * b).den : ℤ) * (a.num * b.num) := by
          have hq' : (((a * b).num * ((a.den : ℤ) * (b.den : ℤ)) : ℤ) : ℚ) =
              ((((a * b).den : ℤ) * (a.num * b.num) : ℤ) : ℚ) := by
            push_cast
            field_simp [hda_q, hdb_q, hdab_q] at hq
            linarith
          exact Int.cast_injective hq'
        have hnat_eq : (a * b).num.natAbs * (a.den * b.den) =
            (a * b).den * (a.num.natAbs * b.num.natAbs) := by
          have := congrArg Int.natAbs hz
          simpa only [Int.natAbs_mul, Int.natAbs_natCast] using this
        have hdvd : (a * b).num.natAbs ∣ a.num.natAbs * b.num.natAbs :=
          (a * b).reduced.dvd_of_dvd_mul_left ⟨a.den * b.den, by linarith⟩
        exact Nat.le_of_dvd (Nat.mul_pos (Int.natAbs_pos.mpr (left_ne_zero_of_mul hne))
          (Int.natAbs_pos.mpr (right_ne_zero_of_mul hne))) hdvd
    exact_mod_cast hnat
  have hden_le : ((a * b).den : ℝ) ≤ (a.den : ℝ) * (b.den : ℝ) := by
    have hnat : (a * b).den ≤ a.den * b.den :=
      Nat.le_of_dvd (Nat.mul_pos a.pos b.pos) (Rat.mul_den_dvd a b)
    exact_mod_cast hnat
  exact max_le
    (le_trans hnum_le (mul_le_mul (le_max_left _ _) (le_max_left _ _) (Nat.cast_nonneg _) (le_of_lt hma)))
    (le_trans hden_le (mul_le_mul (le_max_right _ _) (le_max_right _ _) (Nat.cast_nonneg _) (le_of_lt hma)))

lemma ratHeight_inv (S : RealLogSpec) {a : ℚ} (ha : a ≠ 0) :
    ratHeight S a⁻¹ = ratHeight S a := by
  have hmul : a⁻¹ * a = 1 := inv_mul_cancel₀ ha
  have hq : (a⁻¹.num : ℚ) / (a⁻¹.den : ℚ) * ((a.num : ℚ) / (a.den : ℚ)) = 1 := by
    rw [Rat.num_div_den, Rat.num_div_den, hmul]
  have hda : (a.den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (ne_of_gt a.pos)
  have hdai : (a⁻¹.den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (ne_of_gt a⁻¹.pos)
  have hz : a⁻¹.num * a.num = (a⁻¹.den : ℤ) * (a.den : ℤ) := by
    have hq' : ((a⁻¹.num * a.num : ℤ) : ℚ) = (((a⁻¹.den : ℤ) * (a.den : ℤ) : ℤ) : ℚ) := by
      push_cast
      have hq1 : (a⁻¹.num : ℚ) * (a.num : ℚ) / ((a⁻¹.den : ℚ) * (a.den : ℚ)) = 1 := by
        calc (a⁻¹.num : ℚ) * (a.num : ℚ) / ((a⁻¹.den : ℚ) * (a.den : ℚ))
            = (a⁻¹.num : ℚ) / (a⁻¹.den : ℚ) * ((a.num : ℚ) / (a.den : ℚ)) := by ring
          _ = 1 := hq
      exact (div_eq_one_iff_eq (mul_ne_zero hdai hda)).mp hq1
    exact Int.cast_injective hq'
  have hnat : a⁻¹.num.natAbs * a.num.natAbs = a⁻¹.den * a.den := by
    have := congrArg Int.natAbs hz
    simpa only [Int.natAbs_mul, Int.natAbs_natCast] using this
  have hdvd1 : a⁻¹.num.natAbs ∣ a.den :=
    a⁻¹.reduced.dvd_of_dvd_mul_left ⟨a.num.natAbs, by linarith⟩
  have hdvd2 : a.den ∣ a⁻¹.num.natAbs :=
    a.reduced.symm.dvd_of_dvd_mul_right ⟨a⁻¹.den, by linarith⟩
  have hnum_eq : a⁻¹.num.natAbs = a.den := Nat.dvd_antisymm hdvd1 hdvd2
  have hden_eq : a⁻¹.den = a.num.natAbs := by
    have hpos : 0 < a.den := a.pos
    rw [hnum_eq] at hnat
    exact Nat.eq_of_mul_eq_mul_left hpos (by linarith)
  unfold ratHeight
  rw [hnum_eq, hden_eq, max_comm]

lemma ratHeight_pow_le (S : RealLogSpec) (a : ℚ) :
    ∀ n : ℕ, ratHeight S (a ^ n) ≤ (n : ℝ) * ratHeight S a
  | 0 => by
      simp only [pow_zero, Nat.cast_zero, zero_mul]
      unfold ratHeight
      simp [S.map_one]
  | n + 1 => by
      rw [pow_succ]
      calc ratHeight S (a ^ n * a)
          ≤ ratHeight S (a ^ n) + ratHeight S a := ratHeight_mul_le S _ _
        _ ≤ (n : ℝ) * ratHeight S a + ratHeight S a :=
              add_le_add_left (ratHeight_pow_le S a n) _
        _ = ((n + 1 : ℕ) : ℝ) * ratHeight S a := by push_cast; ring

lemma ratHeight_zpow_le (S : RealLogSpec) {a : ℚ} (ha : a ≠ 0) (n : ℤ) :
    ratHeight S (a ^ n) ≤ (n.natAbs : ℝ) * ratHeight S a := by
  cases n with
  | ofNat k => simpa using ratHeight_pow_le S a k
  | negSucc k =>
      rw [zpow_negSucc, ratHeight_inv S (pow_ne_zero (k + 1) ha)]
      simpa using ratHeight_pow_le S a (k + 1)

/-- ** Double-Pivot Base-Height Transfer (§7):**
For nonzero rational bases `γ_1, γ_2, γ_3` and integer vector `a : Fin 3 → ℤ` with
`A = vecInfNorm a`, the eliminated two-log bases `η_1 = γ_1^{a_2} γ_3^{-a_0}` and
`η_2 = γ_2^{a_2} γ_3^{-a_1}` satisfy
`h(η_1) + h(η_2) ≤ A * (h(γ_1) + h(γ_2) + 2 * h(γ_3))`. -/
theorem double_pivot_height_transfer (S : RealLogSpec) (a : Fin 3 → ℤ)
    (g1 g2 g3 : ℚ) (hg1 : g1 ≠ 0) (hg2 : g2 ≠ 0) (hg3 : g3 ≠ 0) :
    ratHeight S (g1 ^ a 2 * g3 ^ (-a 0)) + ratHeight S (g2 ^ a 2 * g3 ^ (-a 1)) ≤
      (vecInfNorm a : ℝ) * (ratHeight S g1 + ratHeight S g2 + 2 * ratHeight S g3) := by
  have hA0 : ((a 0).natAbs : ℝ) ≤ (vecInfNorm a : ℝ) := by
    exact_mod_cast le_max_left (a 0).natAbs (max (a 1).natAbs (a 2).natAbs)
  have hA1 : ((a 1).natAbs : ℝ) ≤ (vecInfNorm a : ℝ) := by
    exact_mod_cast le_trans (le_max_left _ _) (le_max_right (a 0).natAbs _)
  have hA2 : ((a 2).natAbs : ℝ) ≤ (vecInfNorm a : ℝ) := by
    exact_mod_cast le_trans (le_max_right _ _) (le_max_right (a 0).natAbs _)
  have h1 := le_trans (ratHeight_mul_le S (g1 ^ a 2) (g3 ^ (-a 0)))
    (add_le_add (ratHeight_zpow_le S hg1 (a 2)) (ratHeight_zpow_le S hg3 (-a 0)))
  have h2 := le_trans (ratHeight_mul_le S (g2 ^ a 2) (g3 ^ (-a 1)))
    (add_le_add (ratHeight_zpow_le S hg2 (a 2)) (ratHeight_zpow_le S hg3 (-a 1)))
  simp only [Int.natAbs_neg] at h1 h2
  have hg1_nn := ratHeight_nonneg S g1
  have hg2_nn := ratHeight_nonneg S g2
  have hg3_nn := ratHeight_nonneg S g3
  have m1 : ((a 2).natAbs : ℝ) * ratHeight S g1 ≤ (vecInfNorm a : ℝ) * ratHeight S g1 :=
    mul_le_mul_of_nonneg_right hA2 hg1_nn
  have m2 : ((a 2).natAbs : ℝ) * ratHeight S g2 ≤ (vecInfNorm a : ℝ) * ratHeight S g2 :=
    mul_le_mul_of_nonneg_right hA2 hg2_nn
  have m3 : ((a 0).natAbs : ℝ) * ratHeight S g3 ≤ (vecInfNorm a : ℝ) * ratHeight S g3 :=
    mul_le_mul_of_nonneg_right hA0 hg3_nn
  have m4 : ((a 1).natAbs : ℝ) * ratHeight S g3 ≤ (vecInfNorm a : ℝ) * ratHeight S g3 :=
    mul_le_mul_of_nonneg_right hA1 hg3_nn
  linarith

/-- Exact integer base-11 power inequalities backing both and `max-arith`'s
`verify_five_prime_r4_closure_budget`. -/
theorem exact_base11_power_inequalities :
    24 ^ 2 < 11 ^ 3 ∧ 35 ^ 2 < 11 ^ 3 ∧
    2 ^ 17 < 11 ^ 5 ∧ 3 ^ 13 < 11 ^ 6 ∧
    5 ^ 67 < 11 ^ 45 ∧ 7 ^ 16 < 11 ^ 13 := by
  norm_num

/-- ** Global `r = 4` Five-Prime Closure Theorem (`M < 10^30`, `U384` target):**
Under any `Complex`-free `RealLogSpec S`, if nonnegative exponents `(a, b, c, d, e)` satisfy
the all-sign archimedean inequality `11^e ≤ 2^a 3^b + 5^c 7^d` and the global `r = 4`
`p`-adic bounds (`A_2 = 12 * 10^21`, `A_3 = A_5 = A_7 = 4 * 10^21`) with `M = max(a, b, c, d, e)`,
then `M < 10^30`. -/
theorem five_prime_r4_closure_global_u384 (S : RealLogSpec)
    (a b c d e : ℕ)
    (harch : (11 : ℝ) ^ e ≤ (2 : ℝ) ^ a * (3 : ℝ) ^ b + (5 : ℝ) ^ c * (7 : ℝ) ^ d)
    (M : ℕ) (hMa : a ≤ M) (hMb : b ≤ M) (hMc : c ≤ M) (hMd : d ≤ M) (hMe : e ≤ M)
    (hM_eq : M = a ∨ M = b ∨ M = c ∨ M = d ∨ M = e)
    (ha : 2 ≤ M → (a : ℝ) < 12 * (10 : ℝ) ^ 21 * (S.L (M : ℝ)) ^ 4)
    (hb : 2 ≤ M → (b : ℝ) < 4 * (10 : ℝ) ^ 21 * (S.L (M : ℝ)) ^ 4)
    (hc : 2 ≤ M → (c : ℝ) < 4 * (10 : ℝ) ^ 21 * (S.L (M : ℝ)) ^ 4)
    (hd : 2 ≤ M → (d : ℝ) < 4 * (10 : ℝ) ^ 21 * (S.L (M : ℝ)) ^ 4) :
    M < 10 ^ 30 := by
  by_contra hge
  have hM30 : 10 ^ 30 ≤ M := Nat.le_of_not_lt hge
  have hM2 : 2 ≤ M := le_trans (by norm_num : 2 ≤ 10 ^ 30) hM30
  have hM_pos : (0 : ℝ) < (M : ℝ) := by positivity
  have hL2 := S.log_two_bounds
  have hL2_pos : 0 < S.L 2 := by linarith
  have hL11_pos : 0 < S.L 11 := by
    have h := S.strictMonoOn_pos zero_lt_one (by norm_num : (1 : ℝ) < 11)
    rwa [S.map_one] at h
  have hL11_gt_L2 : S.L 2 < S.L 11 := S.strictMonoOn_pos (by norm_num) (by norm_num)
  have hLM_ge : (2 / 3 : ℝ) < S.L (M : ℝ) := by
    have h1 := S.monoOn_pos (by norm_num : (0 : ℝ) < 2) (by exact_mod_cast hM2 : (2 : ℝ) ≤ (M : ℝ))
    linarith
  have hLM_pos : 0 < S.L (M : ℝ) := by linarith
  -- Step 1: Bound `e < 6.1 * 10^21 * (L M)^4` via `24^2 < 11^3` and `35^2 < 11^3`.
  have h24 : 2 * (3 * S.L 2 + S.L 3) < 3 * S.L 11 := by
    have hpow : (24 : ℝ) ^ 2 < (11 : ℝ) ^ 3 := by norm_num
    have hlt := S.strictMonoOn_pos (by positivity : (0 : ℝ) < (24 : ℝ) ^ 2) hpow
    rw [S.map_pow (by norm_num : (0 : ℝ) < 24) 2, S.map_pow (by norm_num : (0 : ℝ) < 11) 3] at hlt
    have h24_eq : S.L 24 = 3 * S.L 2 + S.L 3 := by
      have : (24 : ℝ) = (2 : ℝ) ^ 3 * 3 := by norm_num
      rw [this, S.map_mul (by positivity) (by norm_num), S.map_pow (by norm_num) 3]
      push_cast; ring
    rw [h24_eq] at hlt
    push_cast at hlt
    linarith
  have h35 : 2 * (S.L 5 + S.L 7) < 3 * S.L 11 := by
    have hpow : (35 : ℝ) ^ 2 < (11 : ℝ) ^ 3 := by norm_num
    have hlt := S.strictMonoOn_pos (by positivity : (0 : ℝ) < (35 : ℝ) ^ 2) hpow
    rw [S.map_pow (by norm_num : (0 : ℝ) < 35) 2, S.map_pow (by norm_num : (0 : ℝ) < 11) 3] at hlt
    have h35_eq : S.L 35 = S.L 5 + S.L 7 := by
      have : (35 : ℝ) = 5 * 7 := by norm_num
      rw [this, S.map_mul (by norm_num) (by norm_num)]
    rw [h35_eq] at hlt
    push_cast at hlt
    linarith
  have he_bound : (e : ℝ) < 61 * (10 : ℝ) ^ 20 * (S.L (M : ℝ)) ^ 4 := by
    have h11e_pos : (0 : ℝ) < (11 : ℝ) ^ e := by positivity
    have hmax_le : (11 : ℝ) ^ e ≤ 2 * max ((2 : ℝ) ^ a * (3 : ℝ) ^ b) ((5 : ℝ) ^ c * (7 : ℝ) ^ d) := by
      have h1 := le_max_left ((2 : ℝ) ^ a * (3 : ℝ) ^ b) ((5 : ℝ) ^ c * (7 : ℝ) ^ d)
      have h2 := le_max_right ((2 : ℝ) ^ a * (3 : ℝ) ^ b) ((5 : ℝ) ^ c * (7 : ℝ) ^ d)
      linarith
    have hL11e : (e : ℝ) * S.L 11 ≤
        S.L 2 + max ((a : ℝ) * S.L 2 + (b : ℝ) * S.L 3) ((c : ℝ) * S.L 5 + (d : ℝ) * S.L 7) := by
      have hmono := S.monoOn_pos h11e_pos hmax_le
      rw [S.map_pow (by norm_num : (0 : ℝ) < 11) e,
        S.map_mul (by norm_num : (0 : ℝ) < 2) (by positivity)] at hmono
      have hLmax : S.L (max ((2 : ℝ) ^ a * (3 : ℝ) ^ b) ((5 : ℝ) ^ c * (7 : ℝ) ^ d)) =
          max ((a : ℝ) * S.L 2 + (b : ℝ) * S.L 3) ((c : ℝ) * S.L 5 + (d : ℝ) * S.L 7) := by
        have hL_ab : S.L ((2 : ℝ) ^ a * (3 : ℝ) ^ b) = (a : ℝ) * S.L 2 + (b : ℝ) * S.L 3 := by
          rw [S.map_mul (by positivity) (by positivity), S.map_pow (by norm_num) a,
            S.map_pow (by norm_num) b]
        have hL_cd : S.L ((5 : ℝ) ^ c * (7 : ℝ) ^ d) = (c : ℝ) * S.L 5 + (d : ℝ) * S.L 7 := by
          rw [S.map_mul (by positivity) (by positivity), S.map_pow (by norm_num) c,
            S.map_pow (by norm_num) d]
        rcases le_total ((2 : ℝ) ^ a * (3 : ℝ) ^ b) ((5 : ℝ) ^ c * (7 : ℝ) ^ d) with hle | hle
        · rw [max_eq_right hle, hL_cd, max_eq_right]
          rw [← hL_ab, ← hL_cd]
          exact S.monoOn_pos (by positivity) hle
        · rw [max_eq_left hle, hL_ab, max_eq_left]
          rw [← hL_ab, ← hL_cd]
          exact S.monoOn_pos (by positivity) hle
      linarith
    have hL3_pos : 0 < S.L 3 := by
      have h := S.strictMonoOn_pos zero_lt_one (by norm_num : (1 : ℝ) < 3); rwa [S.map_one] at h
    have hL5_pos : 0 < S.L 5 := by
      have h := S.strictMonoOn_pos zero_lt_one (by norm_num : (1 : ℝ) < 5); rwa [S.map_one] at h
    have hL7_pos : 0 < S.L 7 := by
      have h := S.strictMonoOn_pos zero_lt_one (by norm_num : (1 : ℝ) < 7); rwa [S.map_one] at h
    have hab_lt : (a : ℝ) * S.L 2 + (b : ℝ) * S.L 3 < 6 * (10 : ℝ) ^ 21 * (S.L (M : ℝ)) ^ 4 * S.L 11 := by
      have ha' := ha hM2
      have hb' := hb hM2
      have h1 : (a : ℝ) * S.L 2 + (b : ℝ) * S.L 3 <
          4 * (10 : ℝ) ^ 21 * (S.L (M : ℝ)) ^ 4 * (3 * S.L 2 + S.L 3) := by
        nlinarith
      have hpow_pos : 0 < 4 * (10 : ℝ) ^ 21 * (S.L (M : ℝ)) ^ 4 := by positivity
      nlinarith
    have hcd_lt : (c : ℝ) * S.L 5 + (d : ℝ) * S.L 7 < 6 * (10 : ℝ) ^ 21 * (S.L (M : ℝ)) ^ 4 * S.L 11 := by
      have hc' := hc hM2
      have hd' := hd hM2
      have h1 : (c : ℝ) * S.L 5 + (d : ℝ) * S.L 7 <
          4 * (10 : ℝ) ^ 21 * (S.L (M : ℝ)) ^ 4 * (S.L 5 + S.L 7) := by
        nlinarith
      have hpow_pos : 0 < 4 * (10 : ℝ) ^ 21 * (S.L (M : ℝ)) ^ 4 := by positivity
      nlinarith
    have hmax_lt : max ((a : ℝ) * S.L 2 + (b : ℝ) * S.L 3) ((c : ℝ) * S.L 5 + (d : ℝ) * S.L 7) <
        6 * (10 : ℝ) ^ 21 * (S.L (M : ℝ)) ^ 4 * S.L 11 := max_lt hab_lt hcd_lt
    have hLM4_gt : (1 / 16 : ℝ) < (S.L (M : ℝ)) ^ 4 := by
      have hhalf : (1 / 2 : ℝ) < S.L (M : ℝ) := by linarith
      have : ((1 / 2 : ℝ) ^ 4) < (S.L (M : ℝ)) ^ 4 :=
        pow_lt_pow_left₀ hhalf (by norm_num) (by decide)
      norm_num at this; exact this
    have hadd_lt : S.L 2 < 16 * (S.L (M : ℝ)) ^ 4 * S.L 11 := by nlinarith
    have htot : (e : ℝ) * S.L 11 < 61 * (10 : ℝ) ^ 20 * (S.L (M : ℝ)) ^ 4 * S.L 11 := by
      have : (6 * (10 : ℝ) ^ 21 + 16) * (S.L (M : ℝ)) ^ 4 * S.L 11 <
          61 * (10 : ℝ) ^ 20 * (S.L (M : ℝ)) ^ 4 * S.L 11 := by
        have hpos : 0 < (S.L (M : ℝ)) ^ 4 * S.L 11 := by positivity
        nlinarith
      linarith
    exact lt_of_mul_lt_mul_right htot (le_of_lt hL11_pos)
  -- Step 2: Unified strict inequality `M < 12 * 10^21 * (L M)^4`.
  have hM_lt : (M : ℝ) < 12 * (10 : ℝ) ^ 21 * (S.L (M : ℝ)) ^ 4 := by
    have hLM4_pos : 0 < (S.L (M : ℝ)) ^ 4 := by positivity
    rcases hM_eq with rfl | rfl | rfl | rfl | rfl
    · exact ha hM2
    · linarith [hb hM2]
    · linarith [hc hM2]
    · linarith [hd hM2]
    · linarith [he_bound]
  -- Step 3: Monotonicity contradiction on `M ≥ 10^30` (`10^30 / (L 10^30)^4 > 12 * 10^21`).
  have hT_pos : (0 : ℝ) < (10 : ℝ) ^ 30 := by positivity
  have hLT_gt4 : 4 < S.L ((10 : ℝ) ^ 30) := by
    have h64 : (64 : ℝ) < (10 : ℝ) ^ 30 := by norm_num
    have hL64 : 4 < S.L 64 := by
      have h6 : (64 : ℝ) = (2 : ℝ) ^ 6 := by norm_num
      rw [h6, S.map_pow (by norm_num : (0 : ℝ) < 2) 6]
      push_cast; linarith [hL2.1]
    exact lt_trans hL64 (S.strictMonoOn_pos (by norm_num) h64)
  have hLT_lt72 : S.L ((10 : ℝ) ^ 30) < 72 := by
    have h2100 : (10 : ℝ) ^ 30 < (2 : ℝ) ^ 100 := by norm_num
    have hlt := S.strictMonoOn_pos hT_pos h2100
    rw [S.map_pow (by norm_num : (0 : ℝ) < 2) 100] at hlt
    push_cast at hlt
    linarith [hL2.2]
  have hT_ratio : 12 * (10 : ℝ) ^ 21 < (10 : ℝ) ^ 30 / (S.L ((10 : ℝ) ^ 30)) ^ 4 := by
    have hLT_pos : 0 < S.L ((10 : ℝ) ^ 30) := by linarith
    rw [lt_div_iff₀ (pow_pos hLT_pos 4)]
    have hpow4 : (S.L ((10 : ℝ) ^ 30)) ^ 4 < (72 : ℝ) ^ 4 :=
      pow_lt_pow_left₀ hLT_lt72 (le_of_lt hLT_pos) (by decide)
    have hnum : 12 * (10 : ℝ) ^ 21 * (72 : ℝ) ^ 4 < (10 : ℝ) ^ 30 := by norm_num
    nlinarith
  have hM_ratio : (10 : ℝ) ^ 30 / (S.L ((10 : ℝ) ^ 30)) ^ 4 ≤ (M : ℝ) / (S.L (M : ℝ)) ^ 4 := by
    have hM30r : (10 : ℝ) ^ 30 ≤ (M : ℝ) := by exact_mod_cast hM30
    rcases eq_or_lt_of_le hM30r with heq | hlt
    · rw [heq]
    · exact le_of_lt (S.div_log_pow4_strictMono hT_pos hLT_gt4 hlt)
  have hM_div_lt : (M : ℝ) / (S.L (M : ℝ)) ^ 4 < 12 * (10 : ℝ) ^ 21 := by
    rw [div_lt_iff₀ (pow_pos hLM_pos 4)]
    exact hM_lt
  linarith

/-- ** Barrier-Specific `r = 4` Five-Prime Closure Theorem (`M < 10^30`, `U384` Ready):**
Under ANY `RealLogSpec S` (zero `Complex`, zero calculus), if `a, b, c, d, e : ℕ` satisfy
`11^e ≤ 2^a 3^b + 5^c 7^d` with `M = max(a, b, c, d, e)` and the barrier-specific
`p`-adic valuation bounds on `M ≥ 10^30` (including the conservative doubled `p = 5` cap
`A_5' = 3.11 * 10^21`):
- `a < 9 * 10^21 * (L M)^4`, `b < 3 * 10^21 * (L M)^4`,
- `c < 3.11 * 10^21 * (L M)^4`, `d < 3 * 10^21 * (L M)^4`,
then `M < 10^30` (`e < 4.53 * 10^21 * (L M)^4` via exact base-11 inequalities
`2^17 < 11^5`, `3^13 < 11^6`, `5^67 < 11^45`, `7^16 < 11^13`). -/
theorem five_prime_r4_closure_barrier_u384 (S : RealLogSpec)
    (a b c d e : ℕ)
    (heq : (11 : ℝ) ^ e ≤ (2 : ℝ) ^ a * (3 : ℝ) ^ b + (5 : ℝ) ^ c * (7 : ℝ) ^ d)
    (M : ℕ) (hM_eq : M = a ∨ M = b ∨ M = c ∨ M = d ∨ M = e)
    (ha : 10 ^ 30 ≤ M → (a : ℝ) < 9 * (10 : ℝ) ^ 21 * (S.L (M : ℝ)) ^ 4)
    (hb : 10 ^ 30 ≤ M → (b : ℝ) < 3 * (10 : ℝ) ^ 21 * (S.L (M : ℝ)) ^ 4)
    (hc : 10 ^ 30 ≤ M → (c : ℝ) < 311 * (10 : ℝ) ^ 19 * (S.L (M : ℝ)) ^ 4)
    (hd : 10 ^ 30 ≤ M → (d : ℝ) < 3 * (10 : ℝ) ^ 21 * (S.L (M : ℝ)) ^ 4) :
    M < 10 ^ 30 := by
  by_contra hge
  have hM30 : 10 ^ 30 ≤ M := Nat.le_of_not_lt hge
  have hL2 := S.log_two_bounds
  have hL2_pos : 0 < S.L 2 := by linarith
  have hL3_pos : 0 < S.L 3 := by
    have h := S.strictMonoOn_pos zero_lt_one (by norm_num : (1 : ℝ) < 3); rwa [S.map_one] at h
  have hL5_pos : 0 < S.L 5 := by
    have h := S.strictMonoOn_pos zero_lt_one (by norm_num : (1 : ℝ) < 5); rwa [S.map_one] at h
  have hL7_pos : 0 < S.L 7 := by
    have h := S.strictMonoOn_pos zero_lt_one (by norm_num : (1 : ℝ) < 7); rwa [S.map_one] at h
  have hL11_pos : 0 < S.L 11 := by
    have h := S.strictMonoOn_pos zero_lt_one (by norm_num : (1 : ℝ) < 11); rwa [S.map_one] at h
  have hL11_gt_L2 : S.L 2 < S.L 11 := S.strictMonoOn_pos (by norm_num) (by norm_num)
  have hT_pos : (0 : ℝ) < (10 : ℝ) ^ 30 := by positivity
  have hLT_gt4 : 4 < S.L ((10 : ℝ) ^ 30) := by
    have hL64 : 4 < S.L 64 := by
      have h6 : (64 : ℝ) = (2 : ℝ) ^ 6 := by norm_num
      rw [h6, S.map_pow (by norm_num : (0 : ℝ) < 2) 6]
      push_cast; linarith [hL2.1]
    exact lt_trans hL64 (S.strictMonoOn_pos (by norm_num) (by norm_num : (64 : ℝ) < (10 : ℝ) ^ 30))
  have hLM_gt4 : 4 < S.L (M : ℝ) :=
    lt_of_lt_of_le hLT_gt4 (S.monoOn_pos hT_pos (by exact_mod_cast hM30))
  have hLM_pos : 0 < S.L (M : ℝ) := by linarith
  -- Exact base-11 log inequalities from `2^17 < 11^5`, `3^13 < 11^6`, `5^67 < 11^45`, `7^16 < 11^13`:
  have hlog_pow : ∀ (p q u v : ℕ), 0 < p → 0 < q → (p : ℝ) ^ u < (q : ℝ) ^ v →
      (u : ℝ) * S.L (p : ℝ) < (v : ℝ) * S.L (q : ℝ) := by
    intro p q u v hp hq hlt
    have hp' : (0 : ℝ) < (p : ℝ) := by exact_mod_cast hp
    have hq' : (0 : ℝ) < (q : ℝ) := by exact_mod_cast hq
    have h := S.strictMonoOn_pos (pow_pos hp' u) hlt
    rwa [S.map_pow hp' u, S.map_pow hq' v] at h
  have h2_11 : 17 * S.L 2 < 5 * S.L 11 := by
    simpa using hlog_pow 2 11 17 5 (by decide) (by decide) (by norm_num)
  have h3_11 : 13 * S.L 3 < 6 * S.L 11 := by
    simpa using hlog_pow 3 11 13 6 (by decide) (by decide) (by norm_num)
  have h5_11 : 67 * S.L 5 < 45 * S.L 11 := by
    simpa using hlog_pow 5 11 67 45 (by decide) (by decide) (by norm_num)
  have h7_11 : 16 * S.L 7 < 13 * S.L 11 := by
    simpa using hlog_pow 7 11 16 13 (by decide) (by decide) (by norm_num)
  have he_bound : (e : ℝ) < 453 * (10 : ℝ) ^ 19 * (S.L (M : ℝ)) ^ 4 := by
    have hmax_le : (11 : ℝ) ^ e ≤ 2 * max ((2 : ℝ) ^ a * (3 : ℝ) ^ b) ((5 : ℝ) ^ c * (7 : ℝ) ^ d) := by
      have h1 := le_max_left ((2 : ℝ) ^ a * (3 : ℝ) ^ b) ((5 : ℝ) ^ c * (7 : ℝ) ^ d)
      have h2 := le_max_right ((2 : ℝ) ^ a * (3 : ℝ) ^ b) ((5 : ℝ) ^ c * (7 : ℝ) ^ d)
      linarith
    have hL11e : (e : ℝ) * S.L 11 ≤
        S.L 2 + max ((a : ℝ) * S.L 2 + (b : ℝ) * S.L 3) ((c : ℝ) * S.L 5 + (d : ℝ) * S.L 7) := by
      have hmono := S.monoOn_pos (by positivity : (0 : ℝ) < (11 : ℝ) ^ e) hmax_le
      rw [S.map_pow (by norm_num : (0 : ℝ) < 11) e,
        S.map_mul (by norm_num : (0 : ℝ) < 2) (by positivity)] at hmono
      have hLmax : S.L (max ((2 : ℝ) ^ a * (3 : ℝ) ^ b) ((5 : ℝ) ^ c * (7 : ℝ) ^ d)) =
          max ((a : ℝ) * S.L 2 + (b : ℝ) * S.L 3) ((c : ℝ) * S.L 5 + (d : ℝ) * S.L 7) := by
        have hL_ab : S.L ((2 : ℝ) ^ a * (3 : ℝ) ^ b) = (a : ℝ) * S.L 2 + (b : ℝ) * S.L 3 := by
          rw [S.map_mul (by positivity) (by positivity), S.map_pow (by norm_num) a,
            S.map_pow (by norm_num) b]
        have hL_cd : S.L ((5 : ℝ) ^ c * (7 : ℝ) ^ d) = (c : ℝ) * S.L 5 + (d : ℝ) * S.L 7 := by
          rw [S.map_mul (by positivity) (by positivity), S.map_pow (by norm_num) c,
            S.map_pow (by norm_num) d]
        rcases le_total ((2 : ℝ) ^ a * (3 : ℝ) ^ b) ((5 : ℝ) ^ c * (7 : ℝ) ^ d) with hle | hle
        · rw [max_eq_right hle, hL_cd, max_eq_right]
          rw [← hL_ab, ← hL_cd]; exact S.monoOn_pos (by positivity) hle
        · rw [max_eq_left hle, hL_ab, max_eq_left]
          rw [← hL_ab, ← hL_cd]; exact S.monoOn_pos (by positivity) hle
      linarith
    have hLM4_pos : 0 < (S.L (M : ℝ)) ^ 4 := by positivity
    have hab_lt : (a : ℝ) * S.L 2 + (b : ℝ) * S.L 3 <
        452 * (10 : ℝ) ^ 19 * (S.L (M : ℝ)) ^ 4 * S.L 11 := by
      have ha' := ha hM30
      have hb' := hb hM30
      have h1 : (a : ℝ) * S.L 2 < 9 * (10 : ℝ) ^ 21 * (S.L (M : ℝ)) ^ 4 * S.L 2 := by nlinarith
      have h2 : (b : ℝ) * S.L 3 < 3 * (10 : ℝ) ^ 21 * (S.L (M : ℝ)) ^ 4 * S.L 3 := by nlinarith
      -- `9 * 5 / 17 + 3 * 6 / 13 = 891 / 221 < 4.04 < 4.52`.
      nlinarith
    have hcd_lt : (c : ℝ) * S.L 5 + (d : ℝ) * S.L 7 <
        4528 * (10 : ℝ) ^ 18 * (S.L (M : ℝ)) ^ 4 * S.L 11 := by
      have hc' := hc hM30
      have hd' := hd hM30
      have h1 : (c : ℝ) * S.L 5 < 311 * (10 : ℝ) ^ 19 * (S.L (M : ℝ)) ^ 4 * S.L 5 := by nlinarith
      have h2 : (d : ℝ) * S.L 7 < 3 * (10 : ℝ) ^ 21 * (S.L (M : ℝ)) ^ 4 * S.L 7 := by nlinarith
      -- `3.11 * 45 / 67 + 3 * 13 / 16 = 2.0888... + 2.4375 = 4.5263... < 4.528`.
      nlinarith
    have hmax_lt : max ((a : ℝ) * S.L 2 + (b : ℝ) * S.L 3) ((c : ℝ) * S.L 5 + (d : ℝ) * S.L 7) <
        4528 * (10 : ℝ) ^ 18 * (S.L (M : ℝ)) ^ 4 * S.L 11 :=
      max_lt (by nlinarith) hcd_lt
    have hLM4_gt1 : (1 : ℝ) < (S.L (M : ℝ)) ^ 4 := by
      have : (1 : ℝ) ^ 4 < (S.L (M : ℝ)) ^ 4 := pow_lt_pow_left₀ (by linarith) (by norm_num) (by decide)
      simpa using this
    have htot : (e : ℝ) * S.L 11 < 453 * (10 : ℝ) ^ 19 * (S.L (M : ℝ)) ^ 4 * S.L 11 := by
      have hadd : S.L 2 < (S.L (M : ℝ)) ^ 4 * S.L 11 := by nlinarith
      have : (4528 * (10 : ℝ) ^ 18 + 1) * (S.L (M : ℝ)) ^ 4 * S.L 11 <
          453 * (10 : ℝ) ^ 19 * (S.L (M : ℝ)) ^ 4 * S.L 11 := by
        have hpos : 0 < (S.L (M : ℝ)) ^ 4 * S.L 11 := by positivity
        nlinarith
      linarith
    exact lt_of_mul_lt_mul_right htot (le_of_lt hL11_pos)
  have hM_lt : (M : ℝ) < 9 * (10 : ℝ) ^ 21 * (S.L (M : ℝ)) ^ 4 := by
    have hLM4_pos : 0 < (S.L (M : ℝ)) ^ 4 := by positivity
    rcases hM_eq with rfl | rfl | rfl | rfl | rfl
    · exact ha hM30
    · linarith [hb hM30]
    · linarith [hc hM30]
    · linarith [hd hM30]
    · linarith [he_bound]
  have hLT_lt72 : S.L ((10 : ℝ) ^ 30) < 72 := by
    have hlt := S.strictMonoOn_pos hT_pos (by norm_num : (10 : ℝ) ^ 30 < (2 : ℝ) ^ 100)
    rw [S.map_pow (by norm_num : (0 : ℝ) < 2) 100] at hlt
    push_cast at hlt
    linarith [hL2.2]
  have hT_ratio : 9 * (10 : ℝ) ^ 21 < (10 : ℝ) ^ 30 / (S.L ((10 : ℝ) ^ 30)) ^ 4 := by
    have hLT_pos : 0 < S.L ((10 : ℝ) ^ 30) := by linarith
    rw [lt_div_iff₀ (pow_pos hLT_pos 4)]
    have hpow4 : (S.L ((10 : ℝ) ^ 30)) ^ 4 < (72 : ℝ) ^ 4 :=
      pow_lt_pow_left₀ hLT_lt72 (le_of_lt hLT_pos) (by decide)
    have hnum : 9 * (10 : ℝ) ^ 21 * (72 : ℝ) ^ 4 < (10 : ℝ) ^ 30 := by norm_num
    nlinarith
  have hM_ratio : (10 : ℝ) ^ 30 / (S.L ((10 : ℝ) ^ 30)) ^ 4 ≤ (M : ℝ) / (S.L (M : ℝ)) ^ 4 := by
    have hM30r : (10 : ℝ) ^ 30 ≤ (M : ℝ) := by exact_mod_cast hM30
    rcases eq_or_lt_of_le hM30r with heq | hlt
    · rw [heq]
    · exact le_of_lt (S.div_log_pow4_strictMono hT_pos hLT_gt4 hlt)
  have hM_div_lt : (M : ℝ) / (S.L (M : ℝ)) ^ 4 < 9 * (10 : ℝ) ^ 21 := by
    rw [div_lt_iff₀ (pow_pos hLM_pos 4)]
    exact hM_lt
  linarith

end Max.Arithmetic.CubeProjectionAndThreeLogSchedule

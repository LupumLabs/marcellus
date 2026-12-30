import Max.Hypotheses.PolyMax.Challenge.Model

/-! # Dense regular configurations with integer dilations

Start with arbitrary sites and strengths. First choose active rational
strengths with distinct bounded sums. At fixed active strengths,
separate the sites, regularize by one displacement, then approximate
by rational sites in general position. The integer dilations come
last, so the unscaled data can meet any open condition at the input.
-/

namespace Max.Hypotheses.PolyMax.Challenge

open Electrostatics Filter Topology MeasureTheory

set_option autoImplicit false

variable {n h k : ℕ} {p : Fin n → Space} {q : Fin n → ℝ}

theorem DistinctSums.mono (d : DistinctSums h q) (le : k ≤ h) : DistinctSums k q := by
  let e := Fin.castLEEmb (Nat.succ_le_succ le)
  intro a b eq
  have same : e ∘ a = e ∘ b := d eq
  exact funext fun i => e.injective (congrFun same i)

theorem DistinctSums.active (d : DistinctSums h q) (hh : 0 < h) (i : Fin n) :
    q i ≠ 0 := by
  intro zero
  let one : Fin (h + 1) := ⟨1, by omega⟩
  have eq : (fun j => if j = i then one else 0) = (fun _ : Fin n => 0) := by
    apply d
    simp [apply_ite Fin.val, one, zero]
  have ne := congrArg Fin.val (congrFun eq i)
  simp [one] at ne

private theorem dense_injective (n : ℕ) : Dense {p : Fin n → Space | Function.Injective p} := by
  have avoid (i j : Fin n) : ∀ᵐ a : Fin n → Space ∂volume, a i = a j → i = j := by
    by_cases e : i = j
    · exact ae_of_all _ fun _ _ => e
    let coord (k : Fin n) : (Fin n → Space) →ₗ[ℝ] Space := LinearMap.proj k
    let L := coord i - coord j
    have proper : L.ker ≠ ⊤ := by
      intro top
      obtain ⟨v,hv⟩ := exists_ne (0 : Space)
      have zero : L (Pi.single i v) = 0 := LinearMap.mem_ker.mp (top ▸ Submodule.mem_top)
      exact hv (by simpa [L,coord,Pi.single_apply,Ne.symm e] using zero)
    filter_upwards [measure_eq_zero_iff_ae_notMem.mp
      (Measure.addHaar_submodule volume _ proper)] with a ha eq
    exact (ha (LinearMap.mem_ker.mpr (sub_eq_zero.mpr eq))).elim
  apply Measure.dense_of_ae (μ := volume)
  filter_upwards [ae_all_iff.mpr (fun i => ae_all_iff.mpr (avoid i))] with a ha
  exact fun i j => ha i j

private theorem frequently_regular [NeZero n] (hp : Function.Injective p) (hq : ∀ i, q i ≠ 0) :
    ∃ᶠ u in 𝓝 p, Function.Injective u ∧ ∑ i, q i • u i ≠ 0 ∧
      ∀ x, Equilibrium u q x → Nondegenerate u q x := by
  have ct : Continuous (OneSite.move p 0) := continuous_pi (OneSite.continuous_move p 0)
  have lim : Tendsto (OneSite.move p 0) (𝓝 0) (𝓝 p) := by
    simpa only [OneSite.move_zero] using ct.tendsto 0
  apply lim.frequently
  intro bad
  obtain ⟨δ,hd,near⟩ := Metric.eventually_nhds_iff.mp bad
  obtain ⟨y,_,small,inj,dip,s,all,reg,_⟩ :=
    Index.regularize 0 hp hq hd (U := Set.univ) (fun _ _ => univ_mem)
  exact near (y := y) (by simpa using small)
    ⟨inj,dip,fun x hx => reg x ((all x).mpr hx)⟩

/-- Approximate even coincident sites while keeping all strengths
fixed and nonzero. Their total may be zero. -/
theorem frequently_rational_position [NeZero n] (a : Fin n → Space) (hq : ∀ i, q i ≠ 0) :
    ∃ᶠ u in 𝓝 a, RegularPosition u q ∧
      ∃ v : Fin n → Fin 3 → ℚ, ∀ i j, (v i j : ℝ) = u i j := by
  rw [← frequently_frequently_nhds]
  refine (mem_closure_iff_frequently.mp (dense_injective n a)).mono fun b hb => ?_
  rw [← frequently_frequently_nhds]
  refine (frequently_regular hb hq).mono ?_
  rintro r ⟨inj,dip,reg⟩
  have stay := eventually_injective_family (g := fun i (u : Fin n → Space) => u i)
    (fun i => (continuous_apply i).continuousAt) inj
  have near := stay.and (eventually_dipole_regular inj hq dip reg)
  refine ((GeneralPosition.frequently_rational r).and_eventually near).mono ?_
  rintro u ⟨⟨gp,rat⟩,hu,du,good⟩
  exact ⟨RegularPosition.of_regular hu hq gp du good,rat⟩

/-- Joint density at arbitrary real data, including zero strengths.
The two common positive integer factors scale lengths and charges
independently. No bound on the factors or integer heights is asserted. -/
theorem frequently_position (h : ℕ) (hn : 0 < n) (a : Fin n → Space) (q : Fin n → ℝ) :
    ∃ᶠ z : (Fin n → Space) × (Fin n → ℝ) in 𝓝 (a,q),
      RegularPosition z.1 z.2 ∧ DistinctSums h z.2 ∧ (∑ i, z.2 i) ≠ 0 ∧
      ∃ (A B : ℕ) (_ : 0 < A) (_ : 0 < B) (p : Fin n → ℤ) (b : Fin n → Fin 3 → ℤ),
        latticeSite ∘ b = (A : ℝ) • z.1 ∧ (fun j => (p j : ℝ)) = (B : ℝ) • z.2 := by
  letI : NeZero n := ⟨hn.ne'⟩
  rw [← frequently_frequently_nhds]
  have first : Tendsto (fun r => (a,r)) (𝓝 q) (𝓝 (a,q)) :=
    tendsto_const_nhds.prodMk_nhds tendsto_id
  apply first.frequently
  refine (DistinctSums.frequently_rational q (h+1)).mono ?_
  rintro r ⟨sums,rq⟩
  have second : Tendsto (fun u => (u,r)) (𝓝 a) (𝓝 (a,r)) :=
    tendsto_id.prodMk_nhds tendsto_const_nhds
  apply second.frequently
  refine (frequently_rational_position a (sums.active (Nat.succ_pos _))).mono ?_
  rintro u ⟨good,rp⟩
  obtain ⟨C,A,B,_,ha,hb,site,charge⟩ :=
    Realization.lattice_certificate good.injective good.active rp rq
      (Function.injective_of_subsingleton (Fin.elim0 : Fin 0 → Space)) (fun j => Fin.elim0 j)
  exact ⟨good,sums.mono (Nat.le_succ _),sums.mass (Nat.succ_pos _) hn,
    A,B,ha,hb,C.charges,C.sites,site,charge⟩

end Max.Hypotheses.PolyMax.Challenge

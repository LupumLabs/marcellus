import Max.Hypotheses.Electrostatics.OddSphere

/-! # Recovering a low-degree density from a missing spherical band

Use the area-orthogonal layers of the restriction spaces. The Gram map
is invertible on each degree. Subtracting a projection peels off one
layer at a time, without a choice of harmonic basis.
-/

namespace Max.Hypotheses.Electrostatics.SpherePolynomial.Band

set_option autoImplicit false
noncomputable section

open MeasureTheory Module

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V]
  {m n L D : ℕ}

def pair (f g : V → ℝ) : ℝ :=
  ⨍ x, f x.val * g x.val ∂(volume : Measure V).toSphere

theorem pair_comm (f g : V → ℝ) : pair f g = pair g f := by
  simp only [pair, mul_comm]

/-- The degree n+1 spherical layer consists of restrictions orthogonal
to all restrictions of degree at most n. -/
def Layer (n : ℕ) (f : V → ℝ) : Prop :=
  f ∈ space V (n+1) ∧ ∀ g ∈ space V n, pair f g = 0

def Vanishes {ι : Type*} [Fintype ι] (p : ι → V) (w : ι → ℝ) (L D : ℕ) : Prop :=
  ∀ n, L ≤ n → n < D → ∀ f, Layer n f → ∑ i, w i * f (p i) = 0

def product (f : restrictions V m) (g : restrictions V n) : restrictions V (m+n) :=
  ⟨f.val * g.val, by
    obtain ⟨_, a, ha, rfl⟩ := f
    obtain ⟨_, b, hb, rfl⟩ := g
    exact ⟨a * b, mul_mem ha hb, rfl⟩⟩

def pairing : restrictions V m →ₗ[ℝ] Dual ℝ (restrictions V n) :=
  LinearMap.mk₂ ℝ (fun f g => areaMoment V (m+n) (product f g))
    (fun f g h => by rw [← map_add]; congr 1; exact Subtype.ext (add_mul f.val g.val h.val))
    (fun r f g => by rw [← map_smul]; congr 1; exact Subtype.ext (smul_mul_assoc r f.val g.val))
    (fun f g h => by rw [← map_add]; congr 1; exact Subtype.ext (mul_add f.val g.val h.val))
    (fun r f g => by rw [← map_smul]; congr 1; exact Subtype.ext (mul_smul_comm r f.val g.val))

private theorem pair_sub {f g h : V → ℝ}
    (hf : f ∈ space V m) (hg : g ∈ space V m) (hh : h ∈ space V n) :
    pair (f - g) h = pair f h - pair g h := by
  change pairing (restrict hf - restrict hg) (restrict hh) =
    pairing (restrict hf) (restrict hh) - pairing (restrict hg) (restrict hh)
  rw [map_sub, LinearMap.sub_apply]

private theorem represent (dim : finrank ℝ V = 3) (μ : Dual ℝ (restrictions V n)) :
    ∃ f ∈ space V n, ∀ g, ∀ hg : g ∈ space V n, μ (restrict hg) = pair f g := by
  haveI := (restrictions_dimension dim n).1
  let T : restrictions V n →ₗ[ℝ] Dual ℝ (restrictions V n) := pairing
  have inj : Function.Injective T := by
    apply LinearMap.ker_eq_bot.mp
    refine LinearMap.ker_eq_bot'.mpr ?_
    rintro ⟨_, g, hg, rfl⟩ hz
    have h : pair g g = 0 := LinearMap.congr_fun hz (restrict hg)
    exact Subtype.ext (funext (square_detects hg (by simpa only [pair, sq] using h)))
  obtain ⟨⟨_, f, hf, rfl⟩, eq⟩ :=
    (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
      Subspace.dual_finrank_eq.symm).mp inj μ
  exact ⟨f, hf, fun _ hg => LinearMap.congr_fun eq.symm (restrict hg)⟩

variable {ι : Type*} [Fintype ι] {p : ι → V} {w : ι → ℝ}

theorem density (dim : finrank ℝ V = 3) (unit : ∀ i, ‖p i‖ = 1)
    (band : Vanishes p w L D) :
    ∃ f ∈ space V L, ∀ g ∈ space V D, ∑ i, w i * g (p i) = pair g f := by
  let μ : Dual ℝ (restrictions V L) :=
    ∑ i, w i • (LinearMap.proj ⟨p i, unit i⟩).domRestrict (restrictions V L)
  obtain ⟨f, hf, rep⟩ := represent dim μ
  refine ⟨f, hf, ?_⟩
  have extend (n : ℕ) (hn : n ≤ D) : ∀ g ∈ space V n, ∑ i, w i * g (p i) = pair g f := by
    induction n using Nat.strong_induction_on with
    | h n ih =>
      intro g hg
      by_cases low : n ≤ L
      · rw [pair_comm]
        simpa [μ, LinearMap.sum_apply, restrict] using rep g (mono low hg)
      obtain _ | n := n
      · omega
      obtain ⟨q, hq, proj⟩ := represent (n := n) dim (pairing (restrict hg))
      have hq' := mono (Nat.le_succ n) hq
      have layer : Layer n (g - q) := by
        refine ⟨(space V (n+1)).sub_mem hg hq', fun h hh => ?_⟩
        rw [pair_sub hg hq' hh]
        exact sub_eq_zero.mpr (proj h hh)
      have eq := band n (by omega) hn (g - q) layer
      simp only [Pi.sub_apply, mul_sub, Finset.sum_sub_distrib] at eq
      rw [sub_eq_zero.mp eq, ih n (by omega) (by omega) q hq]
      exact (show pair g f = pair q f from proj f (mono (by omega) hf)).symm
  exact extend D le_rfl

end
end Max.Hypotheses.Electrostatics.SpherePolynomial.Band

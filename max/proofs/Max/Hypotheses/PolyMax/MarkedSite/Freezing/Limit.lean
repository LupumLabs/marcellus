import Max.Hypotheses.PolyMax.MarkedSite.Freezing.Weights

/-! # Joint limits of distance forms and residues

The zero set of a limiting gap form agrees with the nonzero support of
the limiting residues whenever at least one gap vanishes. The reverse
inclusion uses that three nearby gaps determine the whole section.
-/

namespace Max.Hypotheses.PolyMax.MarkedSite.Freezing

open Electrostatics Electrostatics.SevenSystem Filter Topology

set_option autoImplicit false
noncomputable section

variable {ι κ : Type*} [Fintype ι] [Fintype κ]
  {e : OrthonormalBasis κ ℝ Space} {p : ι → Space} {q : ι → ℝ}

/-- Compact representatives without the pointwise nonvanishing conditions. -/
structure State (e : OrthonormalBasis κ ℝ Space) (p : ι → Space) (q : ι → ℝ)
    (r : Key κ → ℂ) (z : ι → ℂ) : Prop where
  unit : ‖r‖ = 1
  norm : ‖z‖ = 1
  null : Null r
  balance : (fun i => z i ^ 3 / (q i : ℂ)^2) ∈ relations p
  zero : ∑ i, z i = 0
  cross : ∀ i j, (q i : ℂ)^2 * z j ^ 2 * gap e r (p j) =
    (q j : ℂ)^2 * z i ^ 2 * gap e r (p i)

private theorem rescale {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {x : E} (nx : x ≠ 0) : ∃ a : ℂ, a ≠ 0 ∧ ‖a • x‖ = 1 := by
  have pos := norm_pos_iff.mpr nx
  refine ⟨(‖x‖ : ℂ)⁻¹,inv_ne_zero (Complex.ofReal_ne_zero.mpr pos.ne'),?_⟩
  rw [norm_smul,norm_inv,Complex.norm_real,Real.norm_eq_abs,abs_of_pos pos,
    inv_mul_cancel₀ pos.ne']

variable {r : Key κ → ℂ} {u z : ι → ℂ}

theorem Sheet.normalize [Nonempty ι] (h : Sheet e p q r u) (hq : ∀ i, q i ≠ 0) :
    ∃ (a : ℂ) (z : ι → ℂ), a ≠ 0 ∧ State e p q (a • r) z ∧ ∀ i, z i ≠ 0 := by
  have nr : r ≠ 0 := fun eq => zero_ne_one ((congrFun eq none).symm.trans h.1.unit)
  have nz : residues e p r u ≠ 0 := by
    obtain ⟨i⟩ := ‹Nonempty ι›
    exact fun eq => h.residues_ne hq i (congrFun eq i)
  obtain ⟨a,na,ha⟩ := rescale nr
  obtain ⟨b,nb,hb⟩ := rescale nz
  refine ⟨a,b • residues e p r u,na,⟨ha,hb,(h.2.scale a 1).1 trivial,h.recover hq b,?_,?_⟩,
    fun i => mul_ne_zero nb (h.residues_ne hq i)⟩
  · simp only [Pi.smul_apply,← Finset.smul_sum,h.sum,smul_zero]
  intro i j
  simp only [Pi.smul_apply,smul_eq_mul,gap_smul]
  linear_combination a * (q i : ℂ)^2 * h.scale b j - a * (q j : ℂ)^2 * h.scale b i

variable {R : ℕ → Key κ → ℂ} {Z : ℕ → ι → ℂ}

theorem State.limit (seq : ∀ n, State e p q (R n) (Z n))
    (hr : Tendsto R atTop (𝓝 r)) (hz : Tendsto Z atTop (𝓝 z)) : State e p q r z := by
  have both := hr.prodMk_nhds hz
  have closed : IsClosed {v : (Key κ → ℂ) × (ι → ℂ) | State e p q v.1 v.2} := by
    have rewrite : ∀ r z, State e p q r z ↔
        ‖r‖ = 1 ∧ ‖z‖ = 1 ∧ Null r ∧
        (fun i => z i ^ 3 / (q i : ℂ)^2) ∈ relations p ∧
        ∑ i, z i = 0 ∧ ∀ i j, (q i : ℂ)^2 * z j ^ 2 * gap e r (p j) =
          (q j : ℂ)^2 * z i ^ 2 * gap e r (p i) :=
      fun _ _ => ⟨fun h => ⟨h.unit,h.norm,h.null,h.balance,h.zero,h.cross⟩,
        fun ⟨a,b,c,d,f,g⟩ => ⟨a,b,c,d,f,g⟩⟩
    simp only [rewrite,Null,gap,Set.setOf_and,Set.setOf_forall]
    refine IsClosed.inter ?_ (IsClosed.inter ?_ (IsClosed.inter ?_ (IsClosed.inter ?_
      (IsClosed.inter ?_ (isClosed_iInter fun i => isClosed_iInter fun j => ?_)))))
    · exact isClosed_eq (by fun_prop) continuous_const
    · exact isClosed_eq (by fun_prop) continuous_const
    · apply isClosed_eq <;> fun_prop
    · exact (relations p).closed_of_finiteDimensional.preimage
        (f := fun v : (Key κ → ℂ) × (ι → ℂ) => fun i => v.2 i ^ 3 / (q i : ℂ)^2)
        (by fun_prop)
    · apply isClosed_eq <;> fun_prop
    · apply isClosed_eq <;> fun_prop
  exact closed.mem_of_tendsto both (Eventually.of_forall seq)

theorem State.extract (seq : ∀ n, State e p q (R n) (Z n)) :
    ∃ (φ : ℕ → ℕ), ∃ r z, StrictMono φ ∧ Tendsto (R ∘ φ) atTop (𝓝 r) ∧
      Tendsto (Z ∘ φ) atTop (𝓝 z) ∧ State e p q r z := by
  have compact := (isCompact_sphere (0 : Key κ → ℂ) 1).prod (isCompact_sphere (0 : ι → ℂ) 1)
  obtain ⟨⟨r,z⟩,_,φ,inc,h⟩ := compact.tendsto_subseq (x := fun n => (R n,Z n))
    fun n => ⟨by simpa [Metric.mem_sphere] using (seq n).unit,
      by simpa [Metric.mem_sphere] using (seq n).norm⟩
  exact ⟨φ,r,z,inc,h.fst_nhds,h.snd_nhds,State.limit (R := R ∘ φ) (Z := Z ∘ φ)
    (fun n => seq (φ n)) h.fst_nhds h.snd_nhds⟩

theorem State.ratio (h : State e p q r z) (hq : ∀ i, q i ≠ 0)
    (nz : ∀ i, z i ≠ 0) {i j : ι} (ne : gap e r (p j) ≠ 0) :
    gap e r (p i) / gap e r (p j) =
      ((q i : ℂ)^2 * z j ^ 2) / ((q j : ℂ)^2 * z i ^ 2) := by
  rw [div_eq_div_iff ne (mul_ne_zero (pow_ne_zero _ (Complex.ofReal_ne_zero.mpr (hq j)))
    (pow_ne_zero _ (nz i))),mul_comm]
  exact h.cross j i

end
end Max.Hypotheses.PolyMax.MarkedSite.Freezing

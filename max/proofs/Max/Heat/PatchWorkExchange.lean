import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.Prod

/-! Work allocation across a binary patch cut with fixed tangential traces. -/

namespace Max.PatchWorkExchange

set_option autoImplicit false

variable {R W : Type*} [Field R] [AddCommGroup W] [Module R W]

/-- Work variations realizable by a local field with zero trace. -/
def zeroTraceWork {V T : Type*} [AddCommGroup V] [Module R V]
    [AddCommGroup T] [Module R T] (trace : V →ₗ[R] T) (work : V →ₗ[R] W) :
    Submodule R W :=
  (LinearMap.ker trace).map work

/-- Add the two partial work variations in their common work frame. -/
def workSum (left right : Submodule R W) : (left × right) →ₗ[R] W :=
  left.subtype.coprod right.subtype

@[simp] theorem range_workSum (left right : Submodule R W) :
    LinearMap.range (workSum left right) = left ⊔ right := by
  simp only [workSum, LinearMap.range_coprod, Submodule.range_subtype]

/-- The zero-total allocation space is the overlap of the two work images.
The two components of the allocation are `s` and `-s`. -/
def exchangeEquiv (left right : Submodule R W) :
    (left ⊓ right : Submodule R W) ≃ₗ[R] LinearMap.ker (workSum left right) where
  toFun s := ⟨(⟨s, s.property.1⟩, ⟨-(s : W), right.neg_mem s.property.2⟩), by
    apply LinearMap.mem_ker.mpr
    exact add_neg_cancel (s : W)⟩
  invFun d := ⟨d.1.1, d.1.1.property, by
    have total : (d.1.1 : W) + (d.1.2 : W) = 0 := LinearMap.mem_ker.mp d.property
    rw [eq_neg_of_add_eq_zero_left total]
    exact right.neg_mem d.1.2.property⟩
  left_inv s := Subtype.ext rfl
  right_inv d := by
    apply Subtype.ext
    apply Prod.ext
    · exact Subtype.ext rfl
    · have total : (d.1.1 : W) + (d.1.2 : W) = 0 := LinearMap.mem_ker.mp d.property
      exact Subtype.ext (eq_neg_of_add_eq_zero_right total).symm
  map_add' s t := by
    apply Subtype.ext
    exact Prod.ext (Subtype.ext rfl) (Subtype.ext (neg_add _ _))
  map_smul' c s := by
    apply Subtype.ext
    exact Prod.ext (Subtype.ext rfl) (Subtype.ext (smul_neg c (s : W)).symm)

theorem exchangeEquiv_apply (left right : Submodule R W) (s : (left ⊓ right : Submodule R W)) :
    (((exchangeEquiv left right s).1.1 : W), ((exchangeEquiv left right s).1.2 : W)) =
      (↑s, -↑s) := rfl

/-- A complete linear parameterization of the exchange needs the dimension of the overlap. -/
theorem exchange_finrank (left right : Submodule R W) [FiniteDimensional R left]
    [FiniteDimensional R right] :
    Module.finrank R (LinearMap.ker (workSum left right)) =
      Module.finrank R left + Module.finrank R right - Module.finrank R (left ⊔ right : Submodule R W) := by
  rw [← (exchangeEquiv left right).finrank_eq,
    ← Submodule.finrank_sup_add_finrank_inf_eq left right, Nat.add_sub_cancel_left]

section FixedTraces

variable {V₁ T₁ V₂ T₂ : Type*}
  [AddCommGroup V₁] [Module R V₁] [AddCommGroup T₁] [Module R T₁]
  [AddCommGroup V₂] [Module R V₂] [AddCommGroup T₂] [Module R T₂]

private theorem work_at_trace_iff (trace : V₁ →ₗ[R] T₁) (work : V₁ →ₗ[R] W)
    (anchor : V₁) (b : W) :
    (∃ x, trace x = trace anchor ∧ work x = b) ↔ b - work anchor ∈ zeroTraceWork trace work := by
  constructor
  · rintro ⟨x, htrace, rfl⟩
    exact ⟨x - anchor, LinearMap.mem_ker.mpr (by rw [map_sub, htrace, sub_self]), map_sub _ _ _⟩
  · rintro ⟨k, hk, hwork⟩
    refine ⟨anchor + k, ?_, ?_⟩
    · rw [map_add, LinearMap.mem_ker.mp hk, add_zero]
    · rw [map_add, hwork, add_sub_cancel]

variable (trace₁ : V₁ →ₗ[R] T₁) (trace₂ : V₂ →ₗ[R] T₂)
  (work₁ : V₁ →ₗ[R] W) (work₂ : V₂ →ₗ[R] W) (anchor₁ : V₁) (anchor₂ : V₂) (b : W)

/-- At the traces of the anchors, feasibility is equivalent to membership of the
residual in the sum of the two zero-trace work images. Matching anchor traces
remain matched under every lift in this equivalence. -/
theorem feasible_at_traces_iff :
    (∃ x₁ x₂, trace₁ x₁ = trace₁ anchor₁ ∧ trace₂ x₂ = trace₂ anchor₂ ∧
      work₁ x₁ + work₂ x₂ = b) ↔
    b - (work₁ anchor₁ + work₂ anchor₂) ∈
      zeroTraceWork trace₁ work₁ ⊔ zeroTraceWork trace₂ work₂ := by
  constructor
  · rintro ⟨x₁, x₂, htrace₁, htrace₂, htotal⟩
    refine Submodule.mem_sup.mpr ⟨work₁ x₁ - work₁ anchor₁,
      (work_at_trace_iff trace₁ work₁ anchor₁ _).mp ⟨x₁, htrace₁, rfl⟩,
      work₂ x₂ - work₂ anchor₂,
      (work_at_trace_iff trace₂ work₂ anchor₂ _).mp ⟨x₂, htrace₂, rfl⟩, ?_⟩
    rw [← htotal]
    abel
  · intro h
    obtain ⟨d₁, hd₁, d₂, hd₂, htotal⟩ := Submodule.mem_sup.mp h
    obtain ⟨x₁, htrace₁, hwork₁⟩ :=
      (work_at_trace_iff trace₁ work₁ anchor₁ (work₁ anchor₁ + d₁)).mpr
        (by simpa only [add_sub_cancel_left] using hd₁)
    obtain ⟨x₂, htrace₂, hwork₂⟩ :=
      (work_at_trace_iff trace₂ work₂ anchor₂ (work₂ anchor₂ + d₂)).mpr
        (by simpa only [add_sub_cancel_left] using hd₂)
    exact ⟨x₁, x₂, htrace₁, htrace₂, by
      rw [hwork₁, hwork₂, add_add_add_comm, htotal, add_sub_cancel]⟩

/-- Every fixed-trace allocation about feasible anchors comes from the kernel
of the work sum, and every element of that kernel has local field lifts. -/
theorem allocation_deviations_iff (hanchor : work₁ anchor₁ + work₂ anchor₂ = b) (d₁ d₂ : W) :
    ((∃ x₁, trace₁ x₁ = trace₁ anchor₁ ∧ work₁ x₁ = work₁ anchor₁ + d₁) ∧
      (∃ x₂, trace₂ x₂ = trace₂ anchor₂ ∧ work₂ x₂ = work₂ anchor₂ + d₂) ∧
      (work₁ anchor₁ + d₁) + (work₂ anchor₂ + d₂) = b) ↔
    ∃ d : LinearMap.ker (workSum (zeroTraceWork trace₁ work₁) (zeroTraceWork trace₂ work₂)),
      (d.1.1 : W) = d₁ ∧ (d.1.2 : W) = d₂ := by
  have total_iff : (work₁ anchor₁ + d₁) + (work₂ anchor₂ + d₂) = b ↔ d₁ + d₂ = 0 := by
    rw [add_add_add_comm, hanchor]
    exact ⟨fun h => add_left_cancel (h.trans (add_zero b).symm), fun h => by rw [h, add_zero]⟩
  rw [work_at_trace_iff, work_at_trace_iff, total_iff]
  simp only [add_sub_cancel_left]
  constructor
  · rintro ⟨h₁, h₂, htotal⟩
    exact ⟨⟨(⟨d₁, h₁⟩, ⟨d₂, h₂⟩), LinearMap.mem_ker.mpr htotal⟩, rfl, rfl⟩
  · rintro ⟨d, rfl, rfl⟩
    exact ⟨d.1.1.property, d.1.2.property, LinearMap.mem_ker.mp d.property⟩

end FixedTraces

/-- Even with zero traces and zero total work, each side can carry nonzero work. -/
theorem zero_trace_nonzero_exchange :
    ∃ x₁ x₂ : ℚ,
      (0 : ℚ →ₗ[ℚ] ℚ) x₁ = 0 ∧ (0 : ℚ →ₗ[ℚ] ℚ) x₂ = 0 ∧
      (LinearMap.id : ℚ →ₗ[ℚ] ℚ) x₁ + (LinearMap.id : ℚ →ₗ[ℚ] ℚ) x₂ = 0 ∧
      (LinearMap.id : ℚ →ₗ[ℚ] ℚ) x₁ ≠ 0 :=
  ⟨1, -1, by simp⟩

/-- Identity work on each side leaves an `n`-dimensional exchange at zero trace. -/
theorem zero_trace_exchange_finrank (n : ℕ) :
    let work : (Fin n → ℚ) →ₗ[ℚ] (Fin n → ℚ) := LinearMap.id
    let trace : (Fin n → ℚ) →ₗ[ℚ] ℚ := 0
    let U := zeroTraceWork trace work
    Module.finrank ℚ (LinearMap.ker (workSum U U)) = n := by
  intro work trace U
  have hU : U = ⊤ := by simp [U, zeroTraceWork, trace, work]
  rw [← (exchangeEquiv U U).finrank_eq, inf_idem, hU, finrank_top, Module.finrank_fin_fun]

end Max.PatchWorkExchange

/-- info: 'Max.PatchWorkExchange.feasible_at_traces_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Max.PatchWorkExchange.feasible_at_traces_iff

/-- info: 'Max.PatchWorkExchange.allocation_deviations_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Max.PatchWorkExchange.allocation_deviations_iff

/-- info: 'Max.PatchWorkExchange.zero_trace_exchange_finrank' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Max.PatchWorkExchange.zero_trace_exchange_finrank

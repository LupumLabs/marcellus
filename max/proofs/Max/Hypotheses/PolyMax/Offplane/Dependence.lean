import Max.Hypotheses.PolyMax.Planar.Geometry

/-! # Affine dependencies of sites

An affine dependency of sites is a weight vector with zero sum and zero
moment. One supported on three sites off a line vanishes, and on four
sites off a line it is unique up to a factor. Five sites of a plane
carry one that also kills their squared norms.
-/

namespace Max.Hypotheses.PolyMax.Offplane

open Finset
open scoped RealInnerProductSpace

set_option autoImplicit false

/-- A sum that vanishes off three distinct indices is the sum of their terms. -/
private theorem sum_three {n : ℕ} {M : Type*} [AddCommMonoid M] {f : Fin n → M}
    {i j l : Fin n} (ij : i ≠ j) (il : i ≠ l) (jl : j ≠ l)
    (off : ∀ m, m ≠ i → m ≠ j → m ≠ l → f m = 0) : ∑ m, f m = f i + f j + f l := by
  have sub := sum_subset (subset_univ {i,j,l}) (f := f) fun m _ hm => by
    simp only [mem_insert,mem_singleton,not_or] at hm
    exact off m hm.1 hm.2.1 hm.2.2
  rw [← sub,sum_insert (by simp [ij,il]),sum_pair jl,add_assoc]

/-- An affine dependency supported on three sites that are not on one line is zero. -/
theorem vanish {n : ℕ} {p : Fin n → Space} {w : Fin n → ℝ} (mass : ∑ j, w j = 0)
    (moment : ∑ j, w j • p j = 0) {i j l : Fin n} (line : ¬Collinear ℝ {p i, p j, p l})
    (off : ∀ m, m ≠ i → m ≠ j → m ≠ l → w m = 0) : w = 0 := by
  have ij : i ≠ j := fun h => ne₁₂_of_not_collinear line (congrArg p h)
  have il : i ≠ l := fun h => ne₁₃_of_not_collinear line (congrArg p h)
  have jl : j ≠ l := fun h => ne₂₃_of_not_collinear line (congrArg p h)
  rw [sum_three ij il jl off] at mass
  rw [sum_three ij il jl fun m a b c => by rw [off m a b c,zero_smul]] at moment
  have zero := affineIndependent_iff.mp (affineIndependent_iff_not_collinear_set.mpr line) univ
    ![w i, w j, w l] (by simpa [Fin.sum_univ_three] using mass)
    (by simpa [Fin.sum_univ_three] using moment)
  funext m
  rcases eq_or_ne m i with rfl | mi
  · simpa using zero 0 (mem_univ _)
  rcases eq_or_ne m j with rfl | mj
  · simpa using zero 1 (mem_univ _)
  rcases eq_or_ne m l with rfl | ml
  · simpa using zero 2 (mem_univ _)
  exact off m mi mj ml

/-- With five sites, no three on one line, an affine dependency that vanishes
at two sites is zero. -/
theorem thin {p : Fin 5 → Space}
    (three : ∀ i j l, i ≠ j → i ≠ l → j ≠ l → ¬Collinear ℝ {p i, p j, p l})
    {w : Fin 5 → ℝ} (mass : ∑ j, w j = 0) (moment : ∑ j, w j • p j = 0) {j l : Fin 5}
    (jl : j ≠ l) (zj : w j = 0) (zl : w l = 0) : w = 0 := by
  have card : ((univ.erase j).erase l).card = 3 := by
    rw [card_erase_of_mem (mem_erase.mpr ⟨jl.symm,mem_univ l⟩),card_erase_of_mem (mem_univ j),
      card_univ,Fintype.card_fin]
  obtain ⟨a,b,c,ab,ac,bc,eq⟩ := card_eq_three.mp card
  refine vanish mass moment (three a b c ab ac bc) fun m ma mb mc => ?_
  rcases eq_or_ne m j with rfl | mj
  · exact zj
  rcases eq_or_ne m l with rfl | ml
  · exact zl
  have mem : m ∈ (univ.erase j).erase l := mem_erase.mpr ⟨ml,mem_erase.mpr ⟨mj,mem_univ m⟩⟩
  rw [eq] at mem
  simp [ma,mb,mc] at mem

/-- Two affine dependencies of four sites that are not on one line are
proportional through their values at one site. -/
theorem proportional {p : Fin 4 → Space} (line : ¬Collinear ℝ (Set.range p))
    {w w' : Fin 4 → ℝ} (mass : ∑ j, w j = 0) (moment : ∑ j, w j • p j = 0)
    (mass' : ∑ j, w' j = 0) (moment' : ∑ j, w' j • p j = 0) :
    ∃ m, ∀ j, w' m * w j = w m * w' j := by
  obtain ⟨a,b,ne⟩ : ∃ a b, p a ≠ p b := by
    by_contra! same
    exact line ((collinear_singleton ℝ (p 0)).subset (Set.range_subset_iff.mpr fun c => same c 0))
  obtain ⟨c,hc⟩ : ∃ c, p c ∉ line[ℝ, p a, p b] := by
    by_contra! all
    refine line ((collinear_iff_of_mem (Set.mem_range_self a)).mpr ⟨p b -ᵥ p a,?_⟩)
    rintro _ ⟨c,rfl⟩
    have h := all c
    rw [← vsub_vadd (p c) (p a),vadd_left_mem_affineSpan_pair] at h
    obtain ⟨r,hr⟩ := h
    exact ⟨r,by rw [hr,vsub_vadd]⟩
  have tri : ¬Collinear ℝ {p a, p b, p c} := fun h =>
    hc (h.mem_affineSpan_of_mem_of_ne (by simp) (by simp) (by simp) ne)
  have ab : a ≠ b := fun h => ne (congrArg p h)
  have ac : a ≠ c := fun h => ne₁₃_of_not_collinear tri (congrArg p h)
  have bc : b ≠ c := fun h => ne₂₃_of_not_collinear tri (congrArg p h)
  have card : (((univ.erase a).erase b).erase c).card = 1 := by
    rw [card_erase_of_mem (mem_erase.mpr ⟨bc.symm,mem_erase.mpr ⟨ac.symm,mem_univ c⟩⟩),
      card_erase_of_mem (mem_erase.mpr ⟨ab.symm,mem_univ b⟩),card_erase_of_mem (mem_univ a),
      card_univ,Fintype.card_fin]
  obtain ⟨m,hm⟩ := card_eq_one.mp card
  have zero := vanish (w := fun j => w' m * w j - w m * w' j) ?_ ?_ tri fun x xa xb xc => ?_
  · exact ⟨m,fun j => sub_eq_zero.mp (congrFun zero j)⟩
  · rw [sum_sub_distrib,← mul_sum,← mul_sum,mass,mass',mul_zero,mul_zero,sub_zero]
  · simp only [sub_smul,mul_smul,sum_sub_distrib,← smul_sum,moment,moment',smul_zero,sub_zero]
  · have mem : x ∈ ((univ.erase a).erase b).erase c :=
      mem_erase.mpr ⟨xc,mem_erase.mpr ⟨xb,mem_erase.mpr ⟨xa,mem_univ x⟩⟩⟩
    rw [hm,mem_singleton] at mem
    rw [mem,mul_comm,sub_self]

/-- Five sites of a plane carry a nonzero affine dependency that also kills
their squared norms. -/
theorem dependent {p : Fin 5 → Space} {v : Space} {b : ℝ} (hv : ‖v‖ = 1)
    (level : ∀ j, ⟪v, p j⟫ = b) :
    ∃ A : Fin 5 → ℝ, A ≠ 0 ∧ ∑ j, A j = 0 ∧ ∑ j, A j • p j = 0 ∧
      ∑ j, A j * ‖p j‖ ^ 2 = 0 := by
  let L := Fintype.linearCombination ℝ fun j => ((1 : ℝ),p j,‖p j‖ ^ 2)
  have apply (A : Fin 5 → ℝ) : L A = (∑ j, A j, ∑ j, A j • p j, ∑ j, A j * ‖p j‖ ^ 2) := by
    simp [L,Fintype.linearCombination_apply,Prod.ext_iff,Prod.fst_sum,Prod.snd_sum]
  have dim : Module.finrank ℝ (Fin 5 → ℝ) = Module.finrank ℝ (ℝ × Space × ℝ) := by
    simp [Space]
  have miss : ¬Function.Surjective L := fun onto => by
    obtain ⟨A,hA⟩ := onto (0,v,0)
    rw [apply,Prod.mk.injEq,Prod.mk.injEq] at hA
    have h := congrArg (⟪v,·⟫) hA.2.1
    simp [inner_sum,real_inner_smul_right,level,← sum_mul,hA.1,hv] at h
  obtain ⟨A,hA,ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot fun h =>
    miss ((LinearMap.injective_iff_surjective_of_finrank_eq_finrank dim).mp
      (LinearMap.ker_eq_bot.mp h))
  rw [LinearMap.mem_ker,apply,Prod.mk_eq_zero,Prod.mk_eq_zero] at hA
  exact ⟨A,ne,hA.1,hA.2.1,hA.2.2⟩

end Max.Hypotheses.PolyMax.Offplane

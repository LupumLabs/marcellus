import Max.Hypotheses.PolyMax.Scratch.Maxima.Duality.ModeTurn

/-! # Similarity invariance of the failure and rank conditions

The transformation first translates by the negative of the chosen origin.
It is a bijection for every nonzero scale. A physical certificate pulls
back along the linear jet map. The rank argument uses all four source
derivatives with their transformed directions.
-/

namespace Max.Hypotheses.PolyMax.Scratch.Maxima.Duality.ModeNormalize

open Jet Rank Dipole Far Cone ModeTurn DependRays DependGeneric DependOpen Exclusion Module

set_option autoImplicit false
noncomputable section

variable {a b x y d : V} (o : V)

/-- A translation followed by the similarity w ↦ d̄ w in planar coordinates. -/
def move (d o z : V) : V := turn d (z - o)

theorem inj (hd : d ≠ 0) : Function.Injective (move d o) :=
  fun _ _ e => by simpa using injective hd e

theorem diff (d z w : V) : move d o z - move d o w = turn d (z - w) := by
  rw [move,move,← map_sub,sub_sub_sub_cancel_right]

theorem side (hd : d ≠ 0) (ab : a ≠ b) (h : Opposite a b x y) :
    Opposite (move d o a) (move d o b) (move d o x) (move d o y) := by
  rw [opposite_iff ((inj o hd).ne ab)]
  simp only [diff,det]
  rw [mul_mul_mul_comm]
  have hn := pow_pos (radius_pos hd) 2
  exact mul_neg_of_pos_of_neg (mul_pos hn hn) ((opposite_iff ab).mp h)

theorem source_image (hd : d ≠ 0) (x y p : V) :
    both d (source x y p) = radius d ^ 5 • source (move d o x) (move d o y) (move d o p) := by
  simp only [both, LinearMap.prodMap_apply, source, atom_eq hd, diff, Prod.smul_mk]

theorem transport (hd : d ≠ 0) (f : Failure a b x y) :
    Failure (move d o a) (move d o b) (move d o x) (move d o y) := by
  have mono := inj o hd
  refine ⟨mono.ne f.ne,side o hd f.ne f.opp,?_⟩
  rintro ⟨L,h⟩
  have hn : L.comp (both d) ≠ 0 := by
    have sur := LinearMap.injective_iff_surjective.mp (pair_injective hd)
    intro eq
    apply h.ne
    apply LinearMap.ext
    intro z
    obtain ⟨u,rfl⟩ := sur z
    exact LinearMap.congr_fun eq u
  have c (p : V) : L.comp (both d) (source x y p) =
      radius d ^ 5 * L (source (move d o x) (move d o y) (move d o p)) := by
    rw [LinearMap.comp_apply, source_image o hd, map_smul, smul_eq_mul]
  have r := (pow_pos (radius_pos hd) 5).le
  refine f.fail ⟨_,hn,?_,?_,?_⟩
  · rw [c]
    exact mul_nonpos_of_nonneg_of_nonpos r h.left
  · rw [c]
    exact mul_nonpos_of_nonneg_of_nonpos r h.right
  intro p px py pa pb
  rw [c]
  exact mul_nonneg r (h.other _ (mono.ne px) (mono.ne py) (mono.ne pa) (mono.ne pb))

theorem uniform_image (d w : V) : both d (uniform w) = uniform (radius d ^ 2 • turn d w) := by
  simp [both,action,uniform]

theorem dipole_image (hd : d ≠ 0) {p : V} (px : p ≠ x) (py : p ≠ y) (w : V) :
    both d (dipole x y p w) =
      radius d ^ 5 • dipole (move d o x) (move d o y) (move d o p) (turn d w) := by
  simp only [both, LinearMap.prodMap_apply, dipole, tangent_eq hd (sub_ne_zero.mpr px),
    tangent_eq hd (sub_ne_zero.mpr py), diff, Prod.smul_mk]

theorem uniform_mem (w : V) : uniform w ∈ corner x y a b := by
  have row (i : Fin 8) : rows x y a b i ∈ corner x y a b :=
    Submodule.subset_span (Set.mem_range_self i)
  have e : uniform w = w.1 • uniform (1,0) + w.2 • uniform (0,1) := by
    ext <;> simp [uniform]
  rw [e]
  exact Submodule.add_mem _ (Submodule.smul_mem _ _ (row 2)) (Submodule.smul_mem _ _ (row 3))

theorem dipole_mem (w : V) {p : V} (h : p = a ∨ p = b) : dipole x y p w ∈ corner x y a b := by
  have row (i : Fin 8) : rows x y a b i ∈ corner x y a b :=
    Submodule.subset_span (Set.mem_range_self i)
  have e : dipole x y p w =
      w.1 • dipole x y p (1,0) + w.2 • dipole x y p (0,1) := by
    ext <;> simp [dipole,tangent,dot,cross,outer] <;> ring
  rw [e]
  rcases h with rfl | rfl
  · exact Submodule.add_mem _ (Submodule.smul_mem _ _ (row 4)) (Submodule.smul_mem _ _ (row 5))
  exact Submodule.add_mem _ (Submodule.smul_mem _ _ (row 6)) (Submodule.smul_mem _ _ (row 7))

theorem full (hd : d ≠ 0) (opp : Opposite a b x y) (hf : Full a b x y) :
    Full (move d o a) (move d o b) (move d o x) (move d o y) := by
  obtain ⟨_,ax,ay,bx,by'⟩ := distinct opp
  let S := corner (move d o x) (move d o y) (move d o a) (move d o b)
  have row (i : Fin 8) : rows (move d o x) (move d o y) (move d o a) (move d o b) i ∈ S :=
    Submodule.subset_span (Set.mem_range_self i)
  have sub : (corner x y a b).map (both d) ≤ S := by
    rw [Submodule.map_le_iff_le_comap,corner,Submodule.span_le]
    rintro _ ⟨i,rfl⟩
    change both d (rows x y a b i) ∈ S
    have un (w : V) : both d (uniform w) ∈ S := by
      rw [uniform_image]
      exact uniform_mem _
    have da (w : V) : both d (dipole x y a w) ∈ S := by
      rw [dipole_image o hd ax ay]
      exact S.smul_mem _ (dipole_mem _ (Or.inl rfl))
    have db (w : V) : both d (dipole x y b w) ∈ S := by
      rw [dipole_image o hd bx by']
      exact S.smul_mem _ (dipole_mem _ (Or.inr rfl))
    fin_cases i
    · change both d (source x y a) ∈ S
      rw [source_image o hd]
      exact S.smul_mem _ (row 0)
    · change both d (source x y b) ∈ S
      rw [source_image o hd]
      exact S.smul_mem _ (row 1)
    exacts [un (1,0), un (0,1), da (1,0), da (0,1), db (1,0), db (0,1)]
  have le := Submodule.finrank_mono sub
  rw [← (Submodule.equivMapOfInjective _ (pair_injective hd) _).finrank_eq] at le
  have base := rank_sum x y a b
  rw [full_iff.mp hf] at base
  rw [full_iff]
  have target := rank_sum (move d o x) (move d o y) (move d o a) (move d o b)
  have lo := two_le (move d o x) (move d o y) (move d o a) (move d o b)
  unfold S at le
  omega

end
end Max.Hypotheses.PolyMax.Scratch.Maxima.Duality.ModeNormalize

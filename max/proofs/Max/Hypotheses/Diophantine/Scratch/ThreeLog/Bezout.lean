import Max.Hypotheses.Diophantine.Scratch.ThreeLog.Interpolate
import Mathlib.RingTheory.Polynomial.UniqueFactorization

/-! # Rational plane Bézout by dimension counting

For n sample points and coprime polynomials F,G of degrees d,e, work in degree at
most n+d+e. The evaluation kernel contains the sum of the spaces of multiples of F
and of G. Their intersection consists of multiples of FG with quotient of degree
at most n. The triangular dimension identity gives the exact d e bound. This proof
works for any finite test set and needs no assumptions on projection or fibres.
-/

namespace Max.Hypotheses.Diophantine.Scratch.ThreeLog.Bezout

open MvPolynomial Module Filtration Triangle Interpolate

set_option autoImplicit false
noncomputable section

variable {s : Finset Point} {f g : Plane} {m n N : ℕ}

/-- Multiplication regarded as a linear map between bounded-degree spaces. -/
def times (f : Plane) (hd : f.totalDegree + m ≤ N) : Low m →ₗ[ℚ] Low N where
  toFun x := ⟨f * x.1, (mem_restrictTotalDegree ..).mpr ((totalDegree_mul _ _).trans
    ((Nat.add_le_add_left ((mem_restrictTotalDegree ..).mp x.2) _).trans hd))⟩
  map_add' x y := Subtype.ext (mul_add f x.1 y.1)
  map_smul' _ _ := Subtype.ext (mul_smul_comm _ _ _)

theorem injective (hf : f ≠ 0) (hd : f.totalDegree + m ≤ N) :
    Function.Injective (times f hd) := by
  intro u v e
  exact Subtype.ext (mul_left_cancel₀ hf (congrArg Subtype.val e))

theorem range_rank (hf : f ≠ 0) (hd : f.totalDegree + m ≤ N) :
    finrank ℚ (LinearMap.range (times f hd)) = finrank ℚ (Low m) :=
  LinearMap.finrank_range_of_inj (injective hf hd)

theorem range_le_ker (hz : ∀ a ∈ s, atPoint a f = 0) (hd : f.totalDegree + m ≤ N) :
    LinearMap.range (times f hd) ≤ LinearMap.ker (evaluation s N) := by
  rintro _ ⟨u, rfl⟩
  apply LinearMap.mem_ker.mpr
  ext x
  change atPoint x (f * u.1) = 0
  rw [map_mul, hz x x.2, zero_mul]

theorem intersection_le (hf : f ≠ 0) (cop : IsRelPrime f g)
    (df : f.totalDegree + (n + g.totalDegree) ≤ N)
    (dg : g.totalDegree + (n + f.totalDegree) ≤ N)
    (dh : (f * g).totalDegree + n ≤ N) :
    LinearMap.range (times f df) ⊓ LinearMap.range (times g dg) ≤
      LinearMap.range (times (f * g) dh) := by
  intro y hy
  obtain ⟨⟨u, hu⟩, ⟨v, hv⟩⟩ := Submodule.mem_inf.mp hy
  have e : f * u.1 = g * v.1 := congrArg Subtype.val (hu.trans hv.symm)
  have dvd : f ∣ g * v.1 := ⟨u.1, e.symm⟩
  obtain ⟨w, hw⟩ := cop.dvd_of_dvd_mul_left dvd
  have h : w.totalDegree ≤ n := by
    by_cases z : w = 0
    · simp [z]
    have dv := (mem_restrictTotalDegree ..).mp v.2
    rw [hw, totalDegree_mul_of_isDomain hf z] at dv
    omega
  refine ⟨⟨w, (mem_restrictTotalDegree ..).mpr h⟩, ?_⟩
  rw [← hv]
  apply Subtype.ext
  change f * g * w = g * v.1
  rw [hw]
  ring

/-- Every finite set of distinct rational common zeros has size at most the
product of total degrees. Relative primality here means no common nonunit factor. -/
theorem plane (hf : f ≠ 0) (hg : g ≠ 0) (cop : IsRelPrime f g)
    (zf : ∀ a ∈ s, atPoint a f = 0) (zg : ∀ a ∈ s, atPoint a g = 0) :
    s.card ≤ f.totalDegree * g.totalDegree := by
  let n := s.card
  let d := f.totalDegree
  let e := g.totalDegree
  let N := n + d + e
  have df : f.totalDegree + (n + g.totalDegree) ≤ N := by dsimp [N, d, e]; omega
  have dg : g.totalDegree + (n + f.totalDegree) ≤ N := by dsimp [N, d, e]; omega
  have dh : (f * g).totalDegree + n ≤ N := by
    rw [totalDegree_mul_of_isDomain hf hg]
    dsimp [N, d, e]
    omega
  have hs : s.card ≤ N := by dsimp [N, n]; omega
  have r := rank hs
  have k := Submodule.finrank_mono (sup_le (range_le_ker zf df) (range_le_ker zg dg))
  have l := Submodule.finrank_mono (intersection_le hf cop df dg dh)
  have u := Submodule.finrank_sup_add_finrank_inf_eq (LinearMap.range (times f df))
    (LinearMap.range (times g dg))
  rw [range_rank (mul_ne_zero hf hg)] at l
  rw [range_rank hf, range_rank hg] at u
  have h : finrank ℚ (Low N) + finrank ℚ (Low n) =
      finrank ℚ (Low (n + f.totalDegree)) + finrank ℚ (Low (n + g.totalDegree)) +
        f.totalDegree * g.totalDegree := Triangle.count n d e
  omega

/-- The entire rational intersection is a finite set and has the same bound.
No finiteness or separation hypothesis on the common zeros is needed. -/
theorem intersection (hf : f ≠ 0) (hg : g ≠ 0) (cop : IsRelPrime f g) :
    ∃ s : Finset Point, (∀ x, x ∈ s ↔ atPoint x f = 0 ∧ atPoint x g = 0) ∧
      s.card ≤ f.totalDegree * g.totalDegree := by
  let Z := {x : Point | atPoint x f = 0 ∧ atPoint x g = 0}
  have le (s : Finset Point) (h : (s : Set Point) ⊆ Z) :
      s.card ≤ f.totalDegree * g.totalDegree :=
    plane hf hg cop (fun _ hx => (h hx).1) (fun _ hx => (h hx).2)
  have fin : Z.Finite := by
    by_contra hinf
    obtain ⟨s,sub,h⟩ := Set.Infinite.exists_subset_card_eq hinf
      (f.totalDegree * g.totalDegree + 1)
    exact (Nat.lt_succ_self _).not_ge (h ▸ le s sub)
  exact ⟨fin.toFinset, fun _ => fin.mem_toFinset, le _ (by simp)⟩

end
end Max.Hypotheses.Diophantine.Scratch.ThreeLog.Bezout

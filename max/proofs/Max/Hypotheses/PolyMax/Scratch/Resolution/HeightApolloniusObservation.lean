import Max.Hypotheses.PolyMax.Scratch.Resolution.HeightApolloniusCount
import Max.Hypotheses.PolyMax.Scratch.Resolution.HeightApolloniusSquare
import Max.Hypotheses.PolyMax.SignSpread.ArcCount

/-! # Physical observations on a real sheet

The guard is the product of all squared distances. Its positivity
holds throughout the graph. One nonzero coordinate test anywhere
on that graph suffices to count the common zeros, without paying
separately for the other coordinates.
-/

namespace Max.Hypotheses.PolyMax.Scratch.Resolution.HeightApolloniusObservation

open HeightApolloniusJet HeightApolloniusSheet HeightApolloniusVelocity
open HeightApolloniusCount HeightApolloniusSquare MvPolynomial Set Filter Topology

set_option autoImplicit false
noncomputable section

variable {P Q : Poly} {k : Fin 3} {I : Set ℝ} {f : ℝ → Point} {t : ℝ}
  {n d : ℕ} {p : Fin n → Space}

def point : Point ≃L[ℝ] Space :=
  (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 3 => ℝ)).symm

def guard (p : Fin n → Space) : Poly := ∏ j, radial (p j)

def radii (p : Fin n → Space) := fun i => radial (p i)

def delta (z : Space) (u : Fin 3) : Poly := X u - C (z u)

theorem delta_degree (z : Space) (u : Fin 3) : (delta z u).totalDegree ≤ 1 :=
  (totalDegree_sub ..).trans (by simp)

theorem radii_degree (p : Fin n → Space) (i : Fin n) : (radii p i).totalDegree ≤ 2 :=
  totalDegree_finsetSum_le fun u _ =>
    (totalDegree_pow ..).trans (Nat.mul_le_mul_left 2 (delta_degree (p i) u))

theorem guard_degree (p : Fin n → Space) : (guard p).totalDegree ≤ 2*n := by
  apply (totalDegree_finsetProd ..).trans
  simpa [radii,mul_comm] using Finset.sum_le_sum (s := Finset.univ) fun i _ => radii_degree p i

theorem radius (p : Fin n → Space) (f : ℝ → Point) (t : ℝ) (i : Fin n) :
    observe f (radii p i) t = dist (point (f t)) (p i)^2 :=
  radial_eval (p i) (point (f t))

theorem valid (p : Fin n → Space) (x : Point) :
    eval x (guard p) ≠ 0 ↔ ∀ j, point x ≠ p j := by
  simp only [guard,map_prod,Finset.prod_ne_zero_iff,Finset.mem_univ,forall_true_left]
  have h (i : Fin n) : eval x (radial (p i)) = dist (point x) (p i)^2 :=
    radial_eval (p i) (point x)
  simp [h,dist_eq_zero]

theorem positive (live : ∀ t ∈ I, eval (f t) (guard p) ≠ 0) :
    ∀ s ∈ I, ∀ i, 0 < observe f (radii p i) s := by
  intro s hs i
  rw [radius]
  exact sq_pos_of_ne_zero (dist_ne_zero.mpr ((valid _ _).mp (live _ hs) i))

theorem smooth (G : Chart P Q k I f) (ht : t ∈ I) :
    DifferentiableAt ℝ (fun s => point (f s)) t :=
  point.differentiableAt.comp _ (G.analytic _ ht).differentiableAt

theorem avoid (G : Chart P Q k I f) (ht : t ∈ I) :
    ∀ᶠ s in 𝓝[≠] t, point (f s) ≠ point (f t) := by
  rw [eventually_nhdsWithin_iff]
  filter_upwards [G.op.eventually_mem ht] with s hs ne e
  exact ne ((G.right _ hs).symm.trans ((congrFun (point.injective e) k).trans (G.right _ ht)))

theorem alternative (G : Chart P Q k I f) (hd : 0 < d) (hp : P.totalDegree ≤ d)
    (hq : Q.totalDegree ≤ d) (hb : 2 ≤ d) (live : ∀ t ∈ I, eval (f t) (guard p) ≠ 0)
    {A : Fin 3 → Fin n → Poly} (ha : ∀ u i, (A u i).totalDegree ≤ d)
    (e : Fin n → ℝ) {Y : ℝ → Prop}
    (law : ∀ t ∈ I, Y t ↔ ∀ u, value f (A u) (radii p) e t = 0)
    (T : Finset ℝ) (hit : ∀ t ∈ T, t ∈ I ∧ Y t) :
    (∀ t ∈ I, Y t) ∨ T.card ≤ price d n := by
  by_cases done : ∀ t ∈ I, Y t
  · exact Or.inl done
  right
  push Not at done
  obtain ⟨x,hx,bad⟩ := done
  rw [law x hx] at bad
  push Not at bad
  obtain ⟨u,nz⟩ := bad
  rw [← Fintype.card_fin n]
  refine scalar G hd hp hq (ha u) (fun i => (radii_degree _ i).trans hb)
    e (positive live) T ?_
  intro t h
  obtain ⟨ht,ok⟩ := hit t h
  exact ⟨ht,Curve.single_of_nonzero G.con
    (fun _ hs => analytic_value G hs _ _ _ (positive live _ hs)) ht
    ((law _ ht).mp ok u) ⟨x,hx,nz⟩⟩

end
end Max.Hypotheses.PolyMax.Scratch.Resolution.HeightApolloniusObservation

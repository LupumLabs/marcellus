import Max.Hypotheses.PolyMax.Conditioned.Parabolic

/-! # Polynomial degree in three chart parameters -/

namespace Max.Hypotheses.PolyMax.Conditioned

open MvPolynomial

set_option autoImplicit false
noncomputable section

def Degree (d : ℕ) (f : Parameter → ℝ) : Prop :=
  ∃ P : MvPolynomial (Fin 3) ℝ, P.totalDegree ≤ d ∧ ∀ z, eval z P = f z

namespace Degree

variable {d e : ℕ} {f g : Parameter → ℝ}

theorem mono (h : Degree d f) (le : d ≤ e) : Degree e f := by
  obtain ⟨P,hP,ev⟩ := h
  exact ⟨P,hP.trans le,ev⟩

theorem congr (h : Degree d f) (eq : ∀ z, f z = g z) : Degree d g := funext eq ▸ h

theorem const (a : ℝ) : Degree 0 (fun _ => a) :=
  ⟨C a, by simp, fun _ => eval_C _⟩

theorem coord (i : Fin 3) : Degree 1 (fun z => z i) :=
  ⟨X i, (totalDegree_X i).le, fun _ => eval_X _⟩

theorem add (hf : Degree d f) (hg : Degree d g) : Degree d (fun z => f z + g z) := by
  obtain ⟨P,hP,a⟩ := hf
  obtain ⟨Q,hQ,b⟩ := hg
  exact ⟨P+Q, (totalDegree_add ..).trans (max_le hP hQ), fun z => by rw [map_add,a,b]⟩

theorem sub (hf : Degree d f) (hg : Degree d g) : Degree d (fun z => f z - g z) := by
  obtain ⟨P,hP,a⟩ := hf
  obtain ⟨Q,hQ,b⟩ := hg
  exact ⟨P-Q, (totalDegree_sub ..).trans (max_le hP hQ), fun z => by rw [map_sub,a,b]⟩

theorem mul (hf : Degree d f) (hg : Degree e g) : Degree (d+e) (fun z => f z * g z) := by
  obtain ⟨P,hP,a⟩ := hf
  obtain ⟨Q,hQ,b⟩ := hg
  exact ⟨P*Q, (totalDegree_mul ..).trans (Nat.add_le_add hP hQ), fun z => by rw [map_mul,a,b]⟩

theorem scale (a : ℝ) (hf : Degree d f) : Degree d (fun z => a * f z) := by
  simpa only [zero_add] using (const a).mul hf

theorem pow (hf : Degree d f) (k : ℕ) : Degree (k*d) (fun z => f z ^ k) := by
  obtain ⟨P,hP,a⟩ := hf
  exact ⟨P^k, (totalDegree_pow ..).trans (Nat.mul_le_mul_left _ hP), fun z => by rw [map_pow,a]⟩

theorem sum {ι : Type*} (s : Finset ι) {g : ι → Parameter → ℝ}
    (h : ∀ i ∈ s, Degree d (g i)) : Degree d (fun z => ∑ i ∈ s, g i z) := by
  classical
  unfold Degree at h
  choose! P deg ev using h
  refine ⟨∑ i ∈ s, P i,totalDegree_finsetSum_le deg,fun z => ?_⟩
  rw [map_sum]
  exact Finset.sum_congr rfl fun i hi => ev i hi z

open Parabolic

theorem point_coord (c : Space) (i : Fin 3) : Degree 2 (fun z => point c z i) := by
  refine ((const (c i)).mono (Nat.zero_le _)).add ?_
  change Degree 2 (fun z => square z i)
  fin_cases i
  · exact (((coord 0).pow 2).sub ((coord 1).pow 2)).sub ((coord 2).pow 2)
  · exact ((coord 0).scale 2).mul (coord 1)
  · exact ((coord 0).scale 2).mul (coord 2)

theorem radial (c : Space) : Degree 2 (fun z => dist (point c z) c) := by
  simp only [distance]
  exact sum (g := fun i z => z i^2) _ fun i _ => (coord i).pow 2

theorem dist_sq (c p : Space) : Degree 4 (fun z => dist (point c z) p ^ 2) := by
  simp only [EuclideanSpace.dist_sq_eq, Real.dist_eq, sq_abs]
  exact sum (g := fun i z => (point c z i - p i)^2) _ fun i _ =>
    ((point_coord c i).sub ((const _).mono (by decide))).pow 2

end Degree

end
end Max.Hypotheses.PolyMax.Conditioned

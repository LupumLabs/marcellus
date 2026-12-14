import Mhd.Kyp.Hall.Locality.Response

/-!
# Realization of the inverse construction

Only live data enters the identities. A linear extension represents the
action by an actual ambient matrix without charging it a local radius.
-/

namespace Mhd.Kyp.Hall.Model.Cycle
noncomputable section

open Matrix Mhd.HallCycle

variable {m : ℕ} [NeZero (2*m)] {Z : Field m →ₗ[ℝ] Field m} {r : ℝ} {x y : State m}

theorem Green.symmetric (g : Green Z r) (hx : Live x) (hy : Live y) :
    response Z x ⬝ᵥ y = x ⬝ᵥ response Z y := by
  obtain ⟨a,b,c,d⟩ := response_channels Z x
  obtain ⟨e,f,j,k⟩ := response_channels Z y
  rw [dot_channels,dot_channels x,a,b,c,d,e,f,j,k]
  simp only [add_dotProduct,sub_dotProduct,dotProduct_add,dotProduct_sub,
    smul_dotProduct,dotProduct_smul,smul_eq_mul,
    g.symm (balanced_channel hx _) (balanced_channel hy _),
    g.skew (balanced_channel hx _) (balanced_channel hy _)]
  ring

theorem Green.cancel_channel (g : Green Z r) (hx : Live x) (i : Fin 4) (v : Field m) :
    C (Z (channel x i)) ⬝ᵥ C v = channel x i ⬝ᵥ v := by
  rw [C_skew,g.solve (balanced_channel hx i),neg_dotProduct,neg_neg]

theorem Green.exchange (g : Green Z r) (hx : Live x) :
    4 * (response Z x ⬝ᵥ G 0 x) =
      2 * (energy x 0 + energy x 1 - (energy x 2 + energy x 3)) := by
  obtain ⟨a,b,c,d⟩ := response_channels Z x
  have action :
      channel (G 0 x) 0 = C (channel x 1) + C (C (channel x 2)) ∧
      channel (G 0 x) 1 = C (channel x 0) ∧
      channel (G 0 x) 2 = C (channel x 3) - C (C (channel x 0)) ∧
      channel (G 0 x) 3 = C (channel x 2) := by
    rw [G_zero]
    exact ⟨rfl,rfl,rfl,rfl⟩
  obtain ⟨e,f,j,k⟩ := action
  have cancel := g.cancel_channel hx
  have twice (i : Fin 4) (v : Field m) :
      Z (channel x i) ⬝ᵥ C (C v) = -(channel x i ⬝ᵥ v) := by
    rw [C_skew,cancel]
  have flip (i j : Fin 4) : Z (channel x i) ⬝ᵥ C (channel x j) =
      -(Z (channel x j) ⬝ᵥ C (channel x i)) := by
    rw [C_skew,g.skew (balanced_channel hx i) (balanced_channel hx j),neg_neg,
      dotProduct_comm,← neg_inj,neg_neg,← C_skew]
  rw [dot_channels,a,b,c,d,e,f,j,k]
  simp only [energy,add_dotProduct,sub_dotProduct,dotProduct_add,dotProduct_sub,
    smul_dotProduct,smul_eq_mul, cancel, twice, flip 2 1, flip 3 0]
  rw [C_skew (channel x 1) (channel x 2), dotProduct_comm (C (channel x 1)) (channel x 2),
      C_skew (channel x 3) (channel x 0),dotProduct_comm (C (channel x 3)) (channel x 0)]
  ring

private def responseMap (Z : Field m →ₗ[ℝ] Field m) : State m →ₗ[ℝ] State m where
  toFun := response Z
  map_add' u v := by
    have ha (k : Fin 4) : channel (u+v) k = channel u k + channel v k := rfl
    funext ⟨k,i⟩
    fin_cases k <;> simp [response,ha,C,Matrix.cons_val] <;> ring
  map_smul' a u := by
    have ha (k : Fin 4) : channel (a • u) k = a • channel u k := rfl
    funext ⟨k,i⟩
    fin_cases k <;> simp [response,ha,C,Matrix.cons_val] <;> ring

/-- A matrix on the original sites with the prescribed action. -/
def realization (Z : Field m →ₗ[ℝ] Field m) (t : ℝ) : Storage m :=
  LinearMap.toMatrix' ((6/5:ℝ) • LinearMap.id + t • responseMap Z)

theorem realization_apply (Z : Field m →ₗ[ℝ] Field m) (t : ℝ) (x : State m) :
    realization Z t *ᵥ x = (6/5:ℝ) • x + t • response Z x := by
  rw [realization,← Matrix.toLin'_apply]
  simp [responseMap]

theorem Green.liveSymm (g : Green Z r) (t : ℝ) : LiveSymm (realization Z t) := by
  intro x y hx hy
  simp only [realization_apply,add_dotProduct,smul_dotProduct,dotProduct_add,dotProduct_smul,
    g.symmetric hx hy]

omit [NeZero (2*m)] in
private theorem balanced_iff (f : Field m) :
    Balanced f ↔ ∀ p : ℕ, (fun i => if i.val % 2 = p then (1:ℝ) else 0) ⬝ᵥ f = 0 := by
  simp [Balanced,dotProduct,ite_mul]

theorem Green.preserves_live (g : Green Z r) (t : ℝ) : Preserves (realization Z t) := by
  intro x hx
  rw [realization_apply]
  have hu (k) := balanced_channel hx k
  have hz (k) := (balanced_iff _).mp (g.preserves (hu k))
  have hc (k) := (balanced_iff _).mp (g.gradient_live (hu k))
  obtain ⟨a,b,c,d⟩ := response_channels Z x
  apply live_of_channels
  intro k
  change Balanced ((6/5:ℝ) • channel x k + t • channel (response Z x) k)
  apply (balanced_iff _).mpr
  intro p
  have he (j) := (balanced_iff _).mp (hu j) p
  have hk : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 := by omega
  rcases hk with rfl|rfl|rfl|rfl <;>
    simp only [a,b,c,d,dotProduct_add,dotProduct_sub,dotProduct_smul,smul_eq_mul,he,hz,hc,
      mul_zero,add_zero,sub_zero]

end
end Mhd.Kyp.Hall.Model.Cycle

import Max.Remeshing.RemeshingWhitneyWriteHaloStripResidual

/-! Exact coarsening, its two native detail coordinates, and the physical Schur defect. -/

namespace Max.RemeshingWhitneyWriteHaloStrip

open Matrix
open RemeshingWhitneyControls (Mat realMat realVec realMat_mul)
open LinearMap (BilinForm)

set_option autoImplicit false
noncomputable section

variable {n : ℕ}

def coarseSource (x : Coarse n) : Fin 3 → ℝ :=
  ![x (.inl (.leftSpoke true)), x (.inl (.leftSpoke false)), x (.inr ())]
def fineSource (x : Fine n) : Fin 5 → ℝ :=
  ![x (.inl (.leftSpoke true)), x (.inl (.leftSpoke false)), x (.inr 0), x (.inr 1), x (.inr 2)]

private def parentChart : Mat 3 3 := !![1,0,0;0,0,-1;0,-1,0]
private def upperChart : Mat 3 5 := !![1,0,0,0,0;0,0,0,1,0;0,0,-1,0,0]
private def lowerChart : Mat 3 5 := !![0,0,1,0,0;0,0,0,0,-1;0,-1,0,0,0]

private theorem parent_gram : parentChartᵀ * gram .source * parentChart =
    WhitneyWriteHaloControlsSource.coarseMass := by
  rw [WhitneyWriteHaloControlsSource.coarse_mass_entries]
  decide +kernel

private theorem child_gram : upperChartᵀ * gram .childTop * upperChart +
    lowerChartᵀ * gram .childBottom * lowerChart = WhitneyWriteHaloControlsSource.fineMass := by
  rw [WhitneyWriteHaloControlsSource.fine_mass_entries]
  decide +kernel

private def pair {a b : ℕ} (M : Mat a b) (x : Fin a → ℝ) (y : Fin b → ℝ) : ℝ :=
  x ⬝ᵥ (realMat M *ᵥ y)

private theorem pair_pull {a b c d : ℕ} (A : Mat a c) (M : Mat a b) (B : Mat b d)
    (x : Fin c → ℝ) (y : Fin d → ℝ) :
    pair M (realMat A *ᵥ x) (realMat B *ᵥ y) = pair (Aᵀ * M * B) x y := by
  unfold pair
  rw [realMat_mul, realMat_mul, ← mulVec_mulVec, ← mulVec_mulVec, dotProduct_mulVec x,
    show realMat Aᵀ = (realMat A)ᵀ from rfl, vecMul_transpose]

private theorem pair_add {a b : ℕ} (A B : Mat a b) (x : Fin a → ℝ) (y : Fin b → ℝ) :
    pair A x y + pair B x y = pair (A+B) x y := by
  have h : realMat (A+B) = realMat A + realMat B := by ext; simp [realMat]
  rw [pair, pair, pair, h, add_mulVec, dotProduct_add]

private theorem parent_local (x : Coarse n) :
    coarseLocal x none = realMat parentChart *ᵥ coarseSource x := by
  ext k
  fin_cases k <;> norm_num [coarseLocal, signed, coarseIncidence, coarseSource, realMat, parentChart,
    mulVec, dotProduct, Fin.sum_univ_three, Matrix.cons_val_two]

private theorem upper_local (x : Fine n) :
    fineLocal x (.inr true) = realMat upperChart *ᵥ fineSource x := by
  ext k
  fin_cases k <;> norm_num [fineLocal, signed, fineIncidence, fineSource, realMat, upperChart,
    mulVec, dotProduct, Fin.sum_univ_succ]

private theorem lower_local (x : Fine n) :
    fineLocal x (.inr false) = realMat lowerChart *ᵥ fineSource x := by
  ext k
  fin_cases k <;> norm_num [fineLocal, signed, fineIncidence, fineSource, realMat, lowerChart,
    mulVec, dotProduct, Fin.sum_univ_succ]

private def unchanged (x y : Common n → ℝ) : ℝ :=
  ∑ c, localForm (shape c) (fun k => signed x (ordinaryIncidence c k)) (fun k => signed y (ordinaryIncidence c k))

private theorem common_coarse (x y : Coarse n) :
    (∑ c : Ordinary n, localForm (coarseShape (some c)) (coarseLocal x (some c)) (coarseLocal y (some c))) =
      unchanged (x ∘ Sum.inl) (y ∘ Sum.inl) := rfl

private theorem common_fine (x y : Fine n) :
    (∑ c : Ordinary n, localForm (fineShape (.inl c)) (fineLocal x (.inl c)) (fineLocal y (.inl c))) =
      unchanged (x ∘ Sum.inl) (y ∘ Sum.inl) := rfl

private theorem local_pair (s : Shape) (x y : Fin 3 → ℝ) : localForm s x y = pair (gram s) x y :=
  toBilin'_apply' _ _ _

private theorem coarse_partition (x y : Coarse n) : coarseMass n x y =
    unchanged (x ∘ Sum.inl) (y ∘ Sum.inl) +
      pair WhitneyWriteHaloControlsSource.coarseMass (coarseSource x) (coarseSource y) := by
  rw [coarseMass_apply, Fintype.sum_option, parent_local, parent_local, add_comm, common_coarse, local_pair, pair_pull]
  rw [show coarseShape (none : Cell n) = .source from rfl, parent_gram]

private theorem fine_partition (x y : Fine n) : fineMass n x y =
    unchanged (x ∘ Sum.inl) (y ∘ Sum.inl) +
      pair WhitneyWriteHaloControlsSource.fineMass (fineSource x) (fineSource y) := by
  rw [fineMass_apply, Fintype.sum_sum_type, Fintype.sum_bool, upper_local, upper_local, lower_local, lower_local, common_fine, local_pair, local_pair, pair_pull, pair_pull, pair_add]
  rw [show fineShape (.inr true : FineCell n) = .childTop from rfl,
    show fineShape (.inr false : FineCell n) = .childBottom from rfl, child_gram]

/-- The canonical Whitney injection copies the connected exterior. On the one split parent
it is the segment integration matrix of the source triangle. -/
def inject (n : ℕ) : Coarse n →ₗ[ℝ] Fine n :=
  LinearMap.pi (Sum.elim (fun j => LinearMap.proj (.inl j))
    ![(1/2 : ℝ) • (LinearMap.proj (.inl (.leftSpoke true)) + LinearMap.proj (.inl (.leftSpoke false))),
      (-(1/2) : ℝ) • LinearMap.proj (.inr ()), (1/2 : ℝ) • LinearMap.proj (.inr ())])

def agglomerate (n : ℕ) : Fine n →ₗ[ℝ] Coarse n :=
  LinearMap.pi (Sum.elim (fun j => LinearMap.proj (.inl j))
    (fun _ => LinearMap.proj (.inr 2) - LinearMap.proj (.inr 1)))

def detail (n : ℕ) (a b : ℝ) : Fine n := Sum.elim (fun _ => 0) ![a,b,b]

def eta₁ (n : ℕ) : Fine n →ₗ[ℝ] ℝ := LinearMap.proj (.inr 0) -
  (1/2 : ℝ) • (LinearMap.proj (.inl (.leftSpoke true)) + LinearMap.proj (.inl (.leftSpoke false)))

def eta₂ (n : ℕ) : Fine n →ₗ[ℝ] ℝ := (1/2 : ℝ) • (LinearMap.proj (.inr 1) + LinearMap.proj (.inr 2))

def beta (n : ℕ) : Fine n →ₗ[ℝ] ℝ := (2/3 : ℝ) • eta₁ n + (1/3 : ℝ) • eta₂ n

def project (n : ℕ) : Fine n →ₗ[ℝ] Coarse n :=
  agglomerate n + (beta n).smulRight (p n)

theorem project_apply (x : Fine n) : project n x = agglomerate n x + beta n x • p n := rfl

theorem inject_source (c : Coarse n) :
    fineSource (inject n c) = realMat WhitneyWriteHaloControlsSource.inject *ᵥ coarseSource c := by
  rw [WhitneyWriteHaloControlsSource.inject_entries]
  ext k
  fin_cases k <;> norm_num [fineSource, coarseSource, realMat, inject, mulVec, dotProduct,
    Fin.sum_univ_succ, Matrix.cons_val_two]

private theorem detail_source (a b : ℝ) :
    fineSource (detail n a b) = realMat WhitneyWriteHaloControlsSource.detail *ᵥ ![a,b] := by
  ext k
  fin_cases k <;> norm_num [fineSource, detail, realMat, WhitneyWriteHaloControlsSource.detail,
    mulVec, dotProduct, Fin.sum_univ_succ, Matrix.cons_val_two]

private theorem unchanged_zero (x : Common n → ℝ) : unchanged x 0 = 0 := by
  have hz (c : Ordinary n) : (fun k => signed (0 : Common n → ℝ) (ordinaryIncidence c k)) = 0 := by
    funext k
    simp [signed]
  simp [unchanged, hz]

theorem inject_isometry (c d : Coarse n) : fineMass n (inject n c) (inject n d) = coarseMass n c d := by
  rw [fine_partition, coarse_partition, inject_source, inject_source, pair_pull, WhitneyWriteHaloControlsSource.inject_gram]
  rfl

theorem mixed_detail (c : Coarse n) (a b : ℝ) :
    fineMass n (inject n c) (detail n a b) = load c * ((2/3)*a + (1/3)*b) := by
  rw [fine_partition, inject_source, detail_source, pair_pull, WhitneyWriteHaloControlsSource.detail_load]
  change unchanged _ 0 + _ = _
  rw [unchanged_zero, zero_add, WhitneyWriteHaloControlsSource.load_entries]
  norm_num [pair, realMat, WhitneyWriteHaloControlsSource.alpha, coarseSource, load,
    mulVec, dotProduct, Matrix.mul_apply, Fin.sum_univ_succ]
  ring

theorem detail_pair (a b c d : ℝ) :
    fineMass n (detail n a b) (detail n c d) =
      (7*a*c + 5*(a*d+b*c) + 13*b*d)/6 := by
  rw [fine_partition, detail_source, detail_source, pair_pull, WhitneyWriteHaloControlsSource.detail_gram]
  change unchanged _ 0 + _ = _
  rw [unchanged_zero, zero_add]
  norm_num [pair, realMat, mulVec, dotProduct, Fin.sum_univ_succ]
  ring

theorem fine_decomposition (x : Fine n) :
    x = inject n (agglomerate n x) + detail n (eta₁ n x) (eta₂ n x) := by
  ext e
  cases e with
  | inl j => simp [inject, agglomerate, detail]
  | inr j =>
    fin_cases j <;> norm_num [inject, agglomerate, detail, eta₁, eta₂, Matrix.cons_val_two] <;> ring_nf
    rfl

theorem agglomerate_inject (x : Coarse n) : agglomerate n (inject n x) = x := by
  ext e
  cases e with
  | inl j => rfl
  | inr j => cases j; norm_num [inject, agglomerate, Matrix.cons_val_two]; ring

theorem beta_eq (x : Fine n) : beta n x = (2/3)*eta₁ n x + (1/3)*eta₂ n x := rfl

theorem mass_adjoint (c : Coarse n) (x : Fine n) :
    fineMass n (inject n c) x = coarseMass n c (project n x) := by
  conv_lhs => rw [fine_decomposition x]
  rw [map_add, inject_isometry, mixed_detail, project_apply, map_add, map_smul, coarse_mass_p, beta_eq]
  simp [mul_comm]

theorem project_detail (a b : ℝ) : project n (detail n a b) = ((2/3)*a + (1/3)*b) • p n := by
  rw [project_apply]
  have agg : agglomerate n (detail n a b) = 0 := by
    ext e
    cases e with
    | inl j => rfl
    | inr _ => simp [agglomerate, detail, Matrix.cons_val_two]
  rw [agg, zero_add]
  congr 1
  norm_num [beta, eta₁, eta₂, detail, Matrix.cons_val_two]
  ring

/-- The component of a fine detail orthogonal to the entire coarse space. -/
def normal (n : ℕ) (a b : ℝ) : Fine n :=
  detail n a b - inject n (((2/3)*a + (1/3)*b) • p n)

theorem normal_orthogonal (a b : ℝ) (c : Coarse n) : fineMass n (inject n c) (normal n a b) = 0 := by
  rw [normal, map_sub, mass_adjoint, project_detail, inject_isometry, sub_self]

theorem project_decomposition (x : Fine n) :
    x = inject n (project n x) + normal n (eta₁ n x) (eta₂ n x) := by
  rw [project_apply, map_add, normal, beta_eq, add_add_sub_cancel]
  exact fine_decomposition x

def fluxSum (n : ℕ) : (FineCell n → ℝ) →ₗ[ℝ] (Cell n → ℝ) :=
  LinearMap.pi fun c => match c with
  | some o => LinearMap.proj (.inl o)
  | none => LinearMap.proj (.inr true) + LinearMap.proj (.inr false)

theorem curl_agglomerate (x : Fine n) (c : Cell n) :
    curl (agglomerate n x) c = fluxSum n (fineCurl x) c := by
  cases c with
  | some o => rfl
  | none =>
    norm_num [curl, fineCurl, agglomerate, fluxSum, coarseLocal, fineLocal,
      coarseIncidence, fineIncidence, signed, Fin.sum_univ_three, Matrix.cons_val_two]
    ring

private theorem curl_add_smul (x y : Coarse n) (a : ℝ) (c : Cell n) :
    curl (x + a • y) c = curl x c + a * curl y c := by
  have h (k : Fin 3) : coarseLocal (x + a • y) c k = coarseLocal x c k + a * coarseLocal y c k := by
    unfold coarseLocal signed
    split <;> simp [add_comm]
  simp only [curl, h, Finset.sum_add_distrib, Finset.mul_sum]

/-- Every individual old-cell circulation is conserved on the full fine native space. -/
theorem curl_project (x : Fine n) (c : Cell n) :
    curl (project n x) c = fluxSum n (fineCurl x) c := by
  rw [project_apply, curl_add_smul, curl_p, mul_zero, add_zero, curl_agglomerate]

def fluxWeight (s : Shape) : ℚ := (1/2) / WhitneyWriteHaloControlsGeometry.area (corners s)

private theorem ordinary_weight (o : Ordinary n) : fluxWeight (shape o) = 1 := by
  cases o with
  | left t | right t => cases t <;> simp only [shape] <;> decide +kernel
  | column i t f => cases t <;> cases f <;> simp only [shape] <;> decide +kernel
  | tip => exact (by decide +kernel : fluxWeight .rightMiddle = 1)

theorem coarse_flux_weight (c : Cell n) : fluxWeight (coarseShape c) = 1 := by
  cases c with
  | none => exact (by decide +kernel : fluxWeight .source = 1)
  | some o => exact ordinary_weight o

theorem fine_flux_weight (c : FineCell n) : fluxWeight (fineShape c) =
    c.elim (fun _ => 1) (fun _ => 2) := by
  cases c with
  | inl o => exact ordinary_weight o
  | inr t =>
    cases t
    · exact (by decide +kernel : fluxWeight .childBottom = 2)
    · exact (by decide +kernel : fluxWeight .childTop = 2)

def coarseFluxEnergy (b : Cell n → ℝ) : ℝ := ∑ c, (fluxWeight (coarseShape c) : ℝ) * b c ^ 2
def fineFluxEnergy (b : FineCell n → ℝ) : ℝ := ∑ c, (fluxWeight (fineShape c) : ℝ) * b c ^ 2

theorem magnetic_defect (b : FineCell n → ℝ) :
    fineFluxEnergy b - coarseFluxEnergy (fluxSum n b) = (b (.inr true) - b (.inr false))^2 := by
  simp [fineFluxEnergy, coarseFluxEnergy, fine_flux_weight, coarse_flux_weight,
    Fintype.sum_option, Fintype.sum_sum_type, fluxSum]
  ring

end
end Max.RemeshingWhitneyWriteHaloStrip

/-- info: 'Max.RemeshingWhitneyWriteHaloStrip.mass_adjoint' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.RemeshingWhitneyWriteHaloStrip.mass_adjoint

/-- info: 'Max.RemeshingWhitneyWriteHaloStrip.curl_project' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.RemeshingWhitneyWriteHaloStrip.curl_project

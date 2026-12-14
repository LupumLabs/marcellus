import Navier.FreeSurface.ResidualContext

/-! Exact source curvature and momentum-density assembly. All twelve stored coefficients
are retained; the native source candidate and requested target load remain distinct. -/

open Aeneas Aeneas.Std Result WP ControlFlow
open NavierFreeSurfaceResidualSource
open Navier.FreeSurface.ResidualArithmetic Navier.FreeSurface.ResidualPolynomial
  Navier.FreeSurface.ResidualContext
open Navier.Semantics.FreeSurfacePolynomialDenotation (forwardRat backwardRat forwardRat_add forwardRat_smul)

namespace Navier.FreeSurface.ResidualDensity

set_option maxHeartbeats 2000000
set_option maxRecDepth 8192

noncomputable section

attribute [local irreducible] natValue signedValue coefficient rational stored primitivePolynomial

theorem backwardRat_add (p q : Polynomial ℚ) :
    backwardRat (p + q) = backwardRat p + backwardRat q := by
  simp only [backwardRat, forwardRat_add, Polynomial.eval_add, map_add]
  abel

theorem backwardRat_smul (a : ℚ) (p : Polynomial ℚ) :
    backwardRat (a • p) = a • backwardRat p := by
  apply Polynomial.ext
  intro i
  simp only [backwardRat, forwardRat_smul, Polynomial.coeff_sub,
    Polynomial.coeff_C, Polynomial.coeff_smul, Polynomial.eval_smul, smul_eq_mul]
  split_ifs <;> ring

def curvatureExpression (context : free_surface.residual.Context) (p : Polynomial ℚ) : Polynomial ℚ :=
  ((primitiveLcm : ℚ) ^ 4 * natValue context.depth_denominator_fourth) • p +
    ((primitiveLcm : ℚ) ^ 2 * natValue context.depth_square_numerator *
      natValue context.depth_square_denominator) •
      primitivePolynomial false (primitivePolynomial false p) +
    ((primitiveLcm : ℚ) ^ 2 * natValue context.depth_square_numerator *
      natValue context.depth_square_denominator) •
      primitivePolynomial true (primitivePolynomial true p) +
    (4 * ((primitiveLcm : ℚ) ^ 2 * natValue context.depth_square_numerator *
      natValue context.depth_square_denominator)) •
      primitivePolynomial true (primitivePolynomial false p) +
    ((natValue context.depth_square_numerator : ℚ) ^ 2) •
      primitivePolynomial true (primitivePolynomial true
        (primitivePolynomial false (primitivePolynomial false p)))

def CurvatureReply (context : free_surface.residual.Context) (input : Stored)
    (reply : core.result.Result Stored Refusal) : Prop :=
  match reply with
  | .Ok out => AllCanonical out ∧ ∀ d, rational out d = curvatureExpression context (rational input d)
  | .Err error => error = .ArithmeticCapacity .Primitive ∨ error = .ArithmeticCapacity .Curvature

private theorem curvature_shape (forward backward : Polynomial ℚ → Polynomial ℚ)
    (p f ff bp bb bf bff bbff initial v1 v2 v3 v4 v5 : Polynomial ℚ)
    (identity middle shear last : ℚ)
    (f_eq : f = forward p) (ff_eq : ff = forward f)
    (bp_eq : bp = backward p) (bb_eq : bb = backward bp)
    (bf_eq : bf = backward f) (bff_eq : bff = backward ff) (bbff_eq : bbff = backward bff)
    (initial_eq : initial = 0)
    (v1_eq : v1 = initial + identity • p) (v2_eq : v2 = v1 + middle • ff)
    (v3_eq : v3 = v2 + middle • bb) (v4_eq : v4 = v3 + shear • bf)
    (v5_eq : v5 = v4 + last • bbff) :
    v5 = identity • p + middle • forward (forward p) + middle • backward (backward p) +
      shear • backward (forward p) + last • backward (backward (forward (forward p))) := by
  rw [v5_eq, v4_eq, v3_eq, v2_eq, v1_eq, initial_eq, zero_add,
    bbff_eq, bff_eq, bb_eq, bp_eq, bf_eq, ff_eq, f_eq]

private theorem scalar_product_two (a b out : Nat) (meaning : out = [a, b].prod) :
    (out : ℚ) = (a : ℚ) * b := by
  rw [meaning]
  simp only [List.prod_cons, List.prod_nil, Nat.mul_one, Nat.cast_mul]

private theorem scalar_product_three (a b c out : Nat) (meaning : out = [a, b, c].prod) :
    (out : ℚ) = (a : ℚ) * b * c := by
  rw [meaning]
  simp only [List.prod_cons, List.prod_nil, Nat.mul_one, Nat.cast_mul, mul_assoc]

private theorem scalar_square (a out : Nat) (meaning : out = a * a) :
    (out : ℚ) = (a : ℚ) ^ 2 := by
  rw [meaning, Nat.cast_mul, pow_two]

private theorem scalar_word (a out : Nat) (meaning : out = a * 4) :
    (out : ℚ) = 4 * (a : ℚ) := by
  rw [meaning, Nat.cast_mul, Nat.cast_ofNat, mul_comm]

private theorem scalar_lcm_square (out : Nat) (meaning : out = primitiveLcm ^ 2) :
    (out : ℚ) = (primitiveLcm : ℚ) ^ 2 := by
  rw [meaning, Nat.cast_pow]


/-- Every successful source curvature call denotes the full retained polynomial. -/
theorem curvature_success (context : free_surface.residual.Context) (input out : Stored)
    (actual : free_surface.residual.Context.curvature context input = ok (.Ok out)) :
    AllCanonical out ∧ ∀ d, rational out d = curvatureExpression context (rational input d) := by
  unfold free_surface.residual.Context.curvature at actual
  obtain ⟨reply, f_call, f_meaning⟩ := spec_imp_exists (primitive_spec input false)
  rw [f_call, bind_tc_ok] at actual
  cases reply
  case Err error =>
    simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_tc_ok,
      core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual,
      core.convert.FromSame.from] at actual
    cases actual
  rename_i f
  simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_tc_ok] at actual
  try dsimp! only at actual
  obtain ⟨reply, ff_call, ff_meaning⟩ := spec_imp_exists (primitive_spec f false)
  rw [ff_call, bind_tc_ok] at actual
  cases reply
  case Err error =>
    simp only [bind_tc_ok,
      core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual,
      core.convert.FromSame.from] at actual
    cases actual
  rename_i ff
  simp only [bind_tc_ok] at actual
  try dsimp! only at actual
  obtain ⟨reply, bp_call, bp_meaning⟩ := spec_imp_exists (primitive_spec input true)
  rw [bp_call, bind_tc_ok] at actual
  cases reply
  case Err error =>
    simp only [bind_tc_ok,
      core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual,
      core.convert.FromSame.from] at actual
    cases actual
  rename_i bp
  simp only [bind_tc_ok] at actual
  try dsimp! only at actual
  obtain ⟨reply, bb_call, bb_meaning⟩ := spec_imp_exists (primitive_spec bp true)
  rw [bb_call, bind_tc_ok] at actual
  cases reply
  case Err error =>
    simp only [bind_tc_ok,
      core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual,
      core.convert.FromSame.from] at actual
    cases actual
  rename_i bb
  simp only [bind_tc_ok] at actual
  try dsimp! only at actual
  obtain ⟨reply, bf_call, bf_meaning⟩ := spec_imp_exists (primitive_spec f true)
  rw [bf_call, bind_tc_ok] at actual
  cases reply
  case Err error =>
    simp only [bind_tc_ok,
      core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual,
      core.convert.FromSame.from] at actual
    cases actual
  rename_i bf
  simp only [bind_tc_ok] at actual
  try dsimp! only at actual
  obtain ⟨reply, bff_call, bff_meaning⟩ := spec_imp_exists (primitive_spec ff true)
  rw [bff_call, bind_tc_ok] at actual
  cases reply
  case Err error =>
    simp only [bind_tc_ok,
      core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual,
      core.convert.FromSame.from] at actual
    cases actual
  rename_i bff
  simp only [bind_tc_ok] at actual
  try dsimp! only at actual
  obtain ⟨reply, bbff_call, bbff_meaning⟩ := spec_imp_exists (primitive_spec bff true)
  rw [bbff_call, bind_tc_ok] at actual
  cases reply
  case Err error =>
    simp only [bind_tc_ok,
      core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual,
      core.convert.FromSame.from] at actual
    cases actual
  rename_i bbff
  simp only [bind_tc_ok] at actual
  try dsimp! only at actual
  have l2word : free_surface.residual.PRIMITIVE_LCM * free_surface.residual.PRIMITIVE_LCM = ok 768398400#u64 := by
    unfold free_surface.residual.PRIMITIVE_LCM
    rfl
  rw [l2word, bind_tc_ok] at actual
  obtain ⟨l2, l2_call, l2_meaning⟩ := spec_imp_exists (natural_spec 768398400#u64)
  rw [l2_call, bind_tc_ok] at actual
  obtain ⟨reply, l4_call, l4_meaning⟩ := spec_imp_exists (square_spec l2 .Curvature)
  rw [l4_call, bind_tc_ok] at actual
  cases reply
  case Err error =>
    simp only [bind_tc_ok,
      core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual,
      core.convert.FromSame.from] at actual
    cases actual
  rename_i l4
  simp only [bind_tc_ok] at actual
  try dsimp! only at actual
  obtain ⟨reply, identity_call, identity_meaning⟩ := spec_imp_exists (product2_spec l4 context.depth_denominator_fourth .Curvature)
  rw [identity_call, bind_tc_ok] at actual
  cases reply
  case Err error =>
    simp only [bind_tc_ok,
      core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual,
      core.convert.FromSame.from] at actual
    cases actual
  rename_i identity
  simp only [bind_tc_ok] at actual
  try dsimp! only at actual
  obtain ⟨reply, middle_call, middle_meaning⟩ := spec_imp_exists (product3_spec l2 context.depth_square_numerator context.depth_square_denominator .Curvature)
  rw [middle_call, bind_tc_ok] at actual
  cases reply
  case Err error =>
    simp only [bind_tc_ok,
      core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual,
      core.convert.FromSame.from] at actual
    cases actual
  rename_i middle
  simp only [bind_tc_ok] at actual
  try dsimp! only at actual
  obtain ⟨reply, shear_call, shear_meaning⟩ := spec_imp_exists (mul_word_spec middle 4#u64)
  rw [shear_call, bind_tc_ok] at actual
  cases reply
  case Err error =>
    simp only [free_surface.residual.checked, bind_tc_ok,
      core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual,
      core.convert.FromSame.from] at actual
    cases actual
  rename_i shear
  simp only [free_surface.residual.checked, bind_tc_ok] at actual
  try dsimp! only at actual
  obtain ⟨reply, last_call, last_meaning⟩ := spec_imp_exists (square_spec context.depth_square_numerator .Curvature)
  rw [last_call, bind_tc_ok] at actual
  cases reply
  case Err error =>
    simp only [bind_tc_ok,
      core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual,
      core.convert.FromSame.from] at actual
    cases actual
  rename_i last
  simp only [bind_tc_ok] at actual
  try dsimp! only at actual
  rw [zero_equation, bind_tc_ok] at actual
  obtain ⟨⟨reply, v1⟩, v1_call, v1_meaning⟩ := spec_imp_exists
    (add_scaled_spec zero input identity false .Curvature)
  rw [v1_call, bind_tc_ok] at actual
  try dsimp! only [Aeneas.Std.uncurry] at actual
  cases reply
  case Err error =>
    simp only [bind_tc_ok,
      core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual,
      core.convert.FromSame.from] at actual
    cases actual
  rename_i payload
  cases payload
  simp only [bind_tc_ok] at actual
  try dsimp! only at actual
  obtain ⟨⟨reply, v2⟩, v2_call, v2_meaning⟩ := spec_imp_exists
    (add_scaled_spec v1 ff middle false .Curvature)
  rw [v2_call, bind_tc_ok] at actual
  try dsimp! only [Aeneas.Std.uncurry] at actual
  cases reply
  case Err error =>
    simp only [bind_tc_ok,
      core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual,
      core.convert.FromSame.from] at actual
    cases actual
  rename_i payload
  cases payload
  simp only [bind_tc_ok] at actual
  try dsimp! only at actual
  obtain ⟨⟨reply, v3⟩, v3_call, v3_meaning⟩ := spec_imp_exists
    (add_scaled_spec v2 bb middle false .Curvature)
  rw [v3_call, bind_tc_ok] at actual
  try dsimp! only [Aeneas.Std.uncurry] at actual
  cases reply
  case Err error =>
    simp only [bind_tc_ok,
      core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual,
      core.convert.FromSame.from] at actual
    cases actual
  rename_i payload
  cases payload
  simp only [bind_tc_ok] at actual
  try dsimp! only at actual
  obtain ⟨⟨reply, v4⟩, v4_call, v4_meaning⟩ := spec_imp_exists
    (add_scaled_spec v3 bf shear false .Curvature)
  rw [v4_call, bind_tc_ok] at actual
  try dsimp! only [Aeneas.Std.uncurry] at actual
  cases reply
  case Err error =>
    simp only [bind_tc_ok,
      core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual,
      core.convert.FromSame.from] at actual
    cases actual
  rename_i payload
  cases payload
  simp only [bind_tc_ok] at actual
  try dsimp! only at actual
  obtain ⟨⟨reply, v5⟩, v5_call, v5_meaning⟩ := spec_imp_exists
    (add_scaled_spec v4 bbff last false .Curvature)
  rw [v5_call, bind_tc_ok] at actual
  try dsimp! only [Aeneas.Std.uncurry] at actual
  cases reply
  case Err error =>
    simp only [bind_tc_ok,
      core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual,
      core.convert.FromSame.from] at actual
    cases actual
  rename_i payload
  cases payload
  simp only [bind_tc_ok] at actual
  try dsimp! only at actual
  simp only [Result.ok.injEq, core.result.Result.Ok.injEq] at actual
  cases actual
  refine ⟨(prefix_complete v4 bbff last false out v5_meaning).1, ?_⟩
  intro d
  have f_value := primitive_same_denominator_success input f false d f_call
  have ff_value := primitive_same_denominator_success f ff false d ff_call
  have bp_value := primitive_same_denominator_success input bp true d bp_call
  have bb_value := primitive_same_denominator_success bp bb true d bb_call
  have bf_value := primitive_same_denominator_success f bf true d bf_call
  have bff_value := primitive_same_denominator_success ff bff true d bff_call
  have bbff_value := primitive_same_denominator_success bff bbff true d bbff_call
  have v1_value := completed_rational zero input v1 identity false d v1_meaning
  have v2_value := completed_rational v1 ff v2 middle false d v2_meaning
  have v3_value := completed_rational v2 bb v3 middle false d v3_meaning
  have v4_value := completed_rational v3 bf v4 shear false d v4_meaning
  have v5_value := completed_rational v4 bbff out last false d v5_meaning
  simp only [Bool.false_eq_true, ↓reduceIte] at v1_value v2_value v3_value v4_value v5_value
  have shape := curvature_shape (primitivePolynomial false) (primitivePolynomial true)
    (rational input d) (rational f d) (rational ff d) (rational bp d) (rational bb d)
    (rational bf d) (rational bff d) (rational bbff d) (rational zero d)
    (rational v1 d) (rational v2 d) (rational v3 d) (rational v4 d) (rational out d)
    (natValue identity : ℚ) (natValue middle : ℚ) (natValue shear : ℚ) (natValue last : ℚ)
    f_value ff_value bp_value bb_value bf_value bff_value bbff_value (zero_rational d)
    v1_value v2_value v3_value v4_value v5_value
  have l2_rat := scalar_lcm_square (natValue l2) l2_meaning
  have l4_rat := scalar_square (natValue l2) (natValue l4) l4_meaning
  have identity_rat : (natValue identity : ℚ) =
      (primitiveLcm : ℚ) ^ 4 * natValue context.depth_denominator_fourth := by
    rw [scalar_product_two _ _ _ identity_meaning, l4_rat, l2_rat]
    ring
  have middle_rat : (natValue middle : ℚ) = (primitiveLcm : ℚ) ^ 2 *
      natValue context.depth_square_numerator * natValue context.depth_square_denominator := by
    rw [scalar_product_three _ _ _ _ middle_meaning, l2_rat]
  have shear_rat : (natValue shear : ℚ) = 4 * ((primitiveLcm : ℚ) ^ 2 *
      natValue context.depth_square_numerator * natValue context.depth_square_denominator) := by
    rw [scalar_word _ _ shear_meaning, middle_rat]
  have last_rat := scalar_square (natValue context.depth_square_numerator) (natValue last) last_meaning
  rw [identity_rat, middle_rat, shear_rat, last_rat] at shape
  exact shape


private def CurvatureTotalReply (reply : core.result.Result Stored Refusal) : Prop :=
  match reply with
  | .Ok _ => True
  | .Err error => error = .ArithmeticCapacity .Primitive ∨ error = .ArithmeticCapacity .Curvature

private theorem curvature_total (context : free_surface.residual.Context) (input : Stored) :
    free_surface.residual.Context.curvature context input ⦃ reply => CurvatureTotalReply reply ⦄ := by
  unfold free_surface.residual.Context.curvature
  obtain ⟨reply, f_call, f_meaning⟩ := spec_imp_exists (primitive_spec input false)
  rw [f_call, bind_tc_ok]
  cases reply
  case Err error =>
    simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_tc_ok,
      core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual,
      core.convert.FromSame.from, spec_ok]
    exact Or.inl f_meaning.1
  rename_i f
  simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_tc_ok]
  try dsimp! only
  obtain ⟨reply, ff_call, ff_meaning⟩ := spec_imp_exists (primitive_spec f false)
  rw [ff_call, bind_tc_ok]
  cases reply
  case Err error =>
    simp only [bind_tc_ok,
      core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual,
      core.convert.FromSame.from, spec_ok]
    exact Or.inl ff_meaning.1
  rename_i ff
  simp only [bind_tc_ok]
  try dsimp! only
  obtain ⟨reply, bp_call, bp_meaning⟩ := spec_imp_exists (primitive_spec input true)
  rw [bp_call, bind_tc_ok]
  cases reply
  case Err error =>
    simp only [bind_tc_ok,
      core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual,
      core.convert.FromSame.from, spec_ok]
    exact Or.inl bp_meaning.1
  rename_i bp
  simp only [bind_tc_ok]
  try dsimp! only
  obtain ⟨reply, bb_call, bb_meaning⟩ := spec_imp_exists (primitive_spec bp true)
  rw [bb_call, bind_tc_ok]
  cases reply
  case Err error =>
    simp only [bind_tc_ok,
      core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual,
      core.convert.FromSame.from, spec_ok]
    exact Or.inl bb_meaning.1
  rename_i bb
  simp only [bind_tc_ok]
  try dsimp! only
  obtain ⟨reply, bf_call, bf_meaning⟩ := spec_imp_exists (primitive_spec f true)
  rw [bf_call, bind_tc_ok]
  cases reply
  case Err error =>
    simp only [bind_tc_ok,
      core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual,
      core.convert.FromSame.from, spec_ok]
    exact Or.inl bf_meaning.1
  rename_i bf
  simp only [bind_tc_ok]
  try dsimp! only
  obtain ⟨reply, bff_call, bff_meaning⟩ := spec_imp_exists (primitive_spec ff true)
  rw [bff_call, bind_tc_ok]
  cases reply
  case Err error =>
    simp only [bind_tc_ok,
      core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual,
      core.convert.FromSame.from, spec_ok]
    exact Or.inl bff_meaning.1
  rename_i bff
  simp only [bind_tc_ok]
  try dsimp! only
  obtain ⟨reply, bbff_call, bbff_meaning⟩ := spec_imp_exists (primitive_spec bff true)
  rw [bbff_call, bind_tc_ok]
  cases reply
  case Err error =>
    simp only [bind_tc_ok,
      core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual,
      core.convert.FromSame.from, spec_ok]
    exact Or.inl bbff_meaning.1
  rename_i bbff
  simp only [bind_tc_ok]
  try dsimp! only
  have l2word : free_surface.residual.PRIMITIVE_LCM * free_surface.residual.PRIMITIVE_LCM = ok 768398400#u64 := by
    unfold free_surface.residual.PRIMITIVE_LCM
    rfl
  rw [l2word, bind_tc_ok]
  obtain ⟨l2, l2_call, l2_meaning⟩ := spec_imp_exists (natural_spec 768398400#u64)
  rw [l2_call, bind_tc_ok]
  obtain ⟨reply, l4_call, l4_meaning⟩ := spec_imp_exists (square_spec l2 .Curvature)
  rw [l4_call, bind_tc_ok]
  cases reply
  case Err error =>
    simp only [bind_tc_ok,
      core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual,
      core.convert.FromSame.from, spec_ok]
    exact Or.inr l4_meaning.1
  rename_i l4
  simp only [bind_tc_ok]
  try dsimp! only
  obtain ⟨reply, identity_call, identity_meaning⟩ := spec_imp_exists (product2_spec l4 context.depth_denominator_fourth .Curvature)
  rw [identity_call, bind_tc_ok]
  cases reply
  case Err error =>
    simp only [bind_tc_ok,
      core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual,
      core.convert.FromSame.from, spec_ok]
    exact Or.inr identity_meaning.1
  rename_i identity
  simp only [bind_tc_ok]
  try dsimp! only
  obtain ⟨reply, middle_call, middle_meaning⟩ := spec_imp_exists (product3_spec l2 context.depth_square_numerator context.depth_square_denominator .Curvature)
  rw [middle_call, bind_tc_ok]
  cases reply
  case Err error =>
    simp only [bind_tc_ok,
      core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual,
      core.convert.FromSame.from, spec_ok]
    exact Or.inr middle_meaning.1
  rename_i middle
  simp only [bind_tc_ok]
  try dsimp! only
  obtain ⟨reply, shear_call, shear_meaning⟩ := spec_imp_exists (mul_word_spec middle 4#u64)
  rw [shear_call, bind_tc_ok]
  cases reply
  case Err error =>
    simp only [free_surface.residual.checked, bind_tc_ok,
      core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual,
      core.convert.FromSame.from, spec_ok]
    exact Or.inr rfl
  rename_i shear
  simp only [free_surface.residual.checked, bind_tc_ok]
  try dsimp! only
  obtain ⟨reply, last_call, last_meaning⟩ := spec_imp_exists (square_spec context.depth_square_numerator .Curvature)
  rw [last_call, bind_tc_ok]
  cases reply
  case Err error =>
    simp only [bind_tc_ok,
      core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual,
      core.convert.FromSame.from, spec_ok]
    exact Or.inr last_meaning.1
  rename_i last
  simp only [bind_tc_ok]
  try dsimp! only
  rw [zero_equation, bind_tc_ok]
  obtain ⟨⟨reply, v1⟩, v1_call, v1_meaning⟩ := spec_imp_exists
    (add_scaled_spec zero input identity false .Curvature)
  rw [v1_call, bind_tc_ok]
  try dsimp! only [Aeneas.Std.uncurry]
  cases reply
  case Err error =>
    simp only [bind_tc_ok,
      core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual,
      core.convert.FromSame.from, spec_ok]
    exact Or.inr v1_meaning.1
  rename_i payload
  cases payload
  simp only [bind_tc_ok]
  try dsimp! only
  obtain ⟨⟨reply, v2⟩, v2_call, v2_meaning⟩ := spec_imp_exists
    (add_scaled_spec v1 ff middle false .Curvature)
  rw [v2_call, bind_tc_ok]
  try dsimp! only [Aeneas.Std.uncurry]
  cases reply
  case Err error =>
    simp only [bind_tc_ok,
      core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual,
      core.convert.FromSame.from, spec_ok]
    exact Or.inr v2_meaning.1
  rename_i payload
  cases payload
  simp only [bind_tc_ok]
  try dsimp! only
  obtain ⟨⟨reply, v3⟩, v3_call, v3_meaning⟩ := spec_imp_exists
    (add_scaled_spec v2 bb middle false .Curvature)
  rw [v3_call, bind_tc_ok]
  try dsimp! only [Aeneas.Std.uncurry]
  cases reply
  case Err error =>
    simp only [bind_tc_ok,
      core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual,
      core.convert.FromSame.from, spec_ok]
    exact Or.inr v3_meaning.1
  rename_i payload
  cases payload
  simp only [bind_tc_ok]
  try dsimp! only
  obtain ⟨⟨reply, v4⟩, v4_call, v4_meaning⟩ := spec_imp_exists
    (add_scaled_spec v3 bf shear false .Curvature)
  rw [v4_call, bind_tc_ok]
  try dsimp! only [Aeneas.Std.uncurry]
  cases reply
  case Err error =>
    simp only [bind_tc_ok,
      core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual,
      core.convert.FromSame.from, spec_ok]
    exact Or.inr v4_meaning.1
  rename_i payload
  cases payload
  simp only [bind_tc_ok]
  try dsimp! only
  obtain ⟨⟨reply, v5⟩, v5_call, v5_meaning⟩ := spec_imp_exists
    (add_scaled_spec v4 bbff last false .Curvature)
  rw [v5_call, bind_tc_ok]
  try dsimp! only [Aeneas.Std.uncurry]
  cases reply
  case Err error =>
    simp only [bind_tc_ok,
      core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual,
      core.convert.FromSame.from, spec_ok]
    exact Or.inr v5_meaning.1
  rename_i payload
  cases payload
  simp only [bind_tc_ok]
  try dsimp! only
  rw [spec_ok]
  trivial

/-- The source call terminates externally for every bounded cache and polynomial. Inner checked
refusals are preserved; a successful call retains the entire polynomial, including degree eleven. -/
theorem curvature_spec (context : free_surface.residual.Context) (input : Stored) :
    free_surface.residual.Context.curvature context input ⦃ reply => CurvatureReply context input reply ⦄ := by
  obtain ⟨reply, called, meaning⟩ := spec_imp_exists (curvature_total context input)
  rw [called, spec_ok]
  cases reply with
  | Ok out => exact curvature_success context input out called
  | Err error => exact meaning


def strainTerm (curvature : Stored) (strain : Signed) (i : Nat) : Int :=
  coefficient curvature i * signedValue strain

def massTerm (massPolynomial : Stored) (mass : Signed) (i : Nat) : Int :=
  coefficient massPolynomial i * signedValue mass

def firstDifference (initial curvature : Stored) (strain : Signed) (i : Nat) : Int :=
  coefficient initial i - strainTerm curvature strain i

def densityTerm (initial curvature massPolynomial : Stored) (strain mass : Signed) (i : Nat) : Int :=
  firstDifference initial curvature strain i - massTerm massPolynomial mass i

/-- The first failed operation among the two products and two ordered subtractions. -/
def DensityFailure (initial curvature massPolynomial : Stored) (strain mass : Signed) (i : Nat) : Prop :=
  capacity ≤ (strainTerm curvature strain i).natAbs ∨
    ((strainTerm curvature strain i).natAbs < capacity ∧
      capacity ≤ (massTerm massPolynomial mass i).natAbs) ∨
    ((strainTerm curvature strain i).natAbs < capacity ∧
      (massTerm massPolynomial mass i).natAbs < capacity ∧
      capacity ≤ (firstDifference initial curvature strain i).natAbs) ∨
    ((strainTerm curvature strain i).natAbs < capacity ∧
      (massTerm massPolynomial mass i).natAbs < capacity ∧
      (firstDifference initial curvature strain i).natAbs < capacity ∧
      capacity ≤ (densityTerm initial curvature massPolynomial strain mass i).natAbs)

private theorem density_no_failure (initial curvature massPolynomial : Stored) (strain mass : Signed) (i : Nat)
    (strain_fits : (strainTerm curvature strain i).natAbs < capacity)
    (mass_fits : (massTerm massPolynomial mass i).natAbs < capacity)
    (middle_fits : (firstDifference initial curvature strain i).natAbs < capacity)
    (last_fits : (densityTerm initial curvature massPolynomial strain mass i).natAbs < capacity) :
    ¬ DensityFailure initial curvature massPolynomial strain mass i := by
  intro failed
  rcases failed with first | second | third | fourth
  · omega
  · omega
  · omega
  · omega

/-- A completed prefix and the exact unmodified suffix, before processing the current coefficient. -/
def DensityPrefix (initial curvature massPolynomial : Stored) (strain mass : Signed)
    (count : Nat) (out : Stored) : Prop :=
  ∀ j : Fin 12, if j.val < count then
    Canonical (stored out j) ∧
      coefficient out j.val = densityTerm initial curvature massPolynomial strain mass j.val ∧
      ¬ DensityFailure initial curvature massPolynomial strain mass j.val
  else stored out j = stored initial j

private theorem density_prefix_initial (initial curvature massPolynomial : Stored) (strain mass : Signed) :
    DensityPrefix initial curvature massPolynomial strain mass 0 initial := by
  intro j
  simp only [Nat.not_lt_zero, ↓reduceIte]

private theorem density_prefix_current (initial curvature massPolynomial current : Stored)
    (strain mass : Signed) (index : Std.Usize) (inside : index.val < 12)
    (prior : DensityPrefix initial curvature massPolynomial strain mass index.val current) :
    signedValue (stored current ⟨index.val, inside⟩) = coefficient initial index.val := by
  have same := prior ⟨index.val, inside⟩
  simp only [Nat.lt_irrefl, ↓reduceIte] at same
  rw [same, coefficient_inside initial index.val inside]

private theorem density_prefix_step (initial curvature massPolynomial current : Stored)
    (strain mass : Signed) (index : Std.Usize) (inside : index.val < 12) (middle last : Signed)
    (prior : DensityPrefix initial curvature massPolynomial strain mass index.val current)
    (canonical : Canonical last)
    (meaning : signedValue last = densityTerm initial curvature massPolynomial strain mass index.val)
    (no_failure : ¬ DensityFailure initial curvature massPolynomial strain mass index.val) :
    DensityPrefix initial curvature massPolynomial strain mass (index.val + 1)
      (replace (replace current index middle) index last) := by
  intro j
  by_cases same : index.val = j.val
  · have equal_index : (⟨index.val, inside⟩ : Fin 12) = j := Fin.ext same
    rw [← equal_index, if_pos (by omega)]
    rw [stored_replace_same _ _ _ inside, coefficient_replace_same _ _ _ inside]
    exact ⟨canonical, meaning, no_failure⟩
  · rw [stored_replace_ne _ _ _ j same, stored_replace_ne _ _ _ j same,
      coefficient_replace_ne _ _ _ j.val same, coefficient_replace_ne _ _ _ j.val same]
    have equivalent : j.val < index.val + 1 ↔ j.val < index.val := by omega
    simpa only [equivalent] using prior j

private theorem density_term_outside (initial curvature massPolynomial : Stored) (strain mass : Signed)
    (i : Nat) (outside : 12 ≤ i) : densityTerm initial curvature massPolynomial strain mass i = 0 := by
  simp only [densityTerm, firstDifference, strainTerm, massTerm,
    coefficient_outside _ _ outside, zero_mul, sub_zero]

private theorem density_prefix_complete (initial curvature massPolynomial out : Stored)
    (strain mass : Signed) (prior : DensityPrefix initial curvature massPolynomial strain mass 12 out) :
    AllCanonical out ∧ ∀ i, coefficient out i = densityTerm initial curvature massPolynomial strain mass i := by
  constructor
  · intro j
    have correct := prior j
    simp only [if_pos j.isLt] at correct
    exact correct.1
  · intro i
    by_cases inside : i < 12
    · have correct := prior ⟨i, inside⟩
      simp only [if_pos inside] at correct
      exact correct.2.1
    · rw [coefficient_outside _ _ (by omega), density_term_outside _ _ _ _ _ i (by omega)]

/-- There is no returned polynomial on refusal; no rollback of private updates is claimed. -/
def DensityCoefficientReply (initial curvature massPolynomial : Stored) (strain mass : Signed)
    (reply : core.result.Result Stored Refusal) : Prop :=
  match reply with
  | .Ok out => AllCanonical out ∧
      ∀ i, coefficient out i = densityTerm initial curvature massPolynomial strain mass i
  | .Err error => error = .ArithmeticCapacity .Density ∧
      ∃ i < 12, (∀ j < i, ¬ DensityFailure initial curvature massPolynomial strain mass j) ∧
        DensityFailure initial curvature massPolynomial strain mass i

private def DensityBodyReply (initial curvature massPolynomial : Stored) (strain mass : Signed)
    (index : Std.Usize)
    (reply : ControlFlow (Stored × Std.Usize) (core.result.Result Stored Refusal)) : Prop :=
  match reply with
  | .cont (out, next) => next.val ≤ 12 ∧
      DensityPrefix initial curvature massPolynomial strain mass next.val out ∧
      12 - next.val < 12 - index.val
  | .done (.Ok out) => DensityPrefix initial curvature massPolynomial strain mass 12 out
  | .done (.Err error) => error = .ArithmeticCapacity .Density ∧
      ∃ i < 12, (∀ j < i, ¬ DensityFailure initial curvature massPolynomial strain mass j) ∧
        DensityFailure initial curvature massPolynomial strain mass i

private theorem signed_fits (value : Signed) : (signedValue value).natAbs < capacity := by
  rw [signedValue_abs]
  exact natValue_bound value.magnitude

private theorem density_failure_prefix (initial curvature massPolynomial current : Stored) (strain mass : Signed)
    (index : Std.Usize) (inside : index.val < 12)
    (prior : DensityPrefix initial curvature massPolynomial strain mass index.val current)
    (failed : DensityFailure initial curvature massPolynomial strain mass index.val) :
    ∃ i < 12, (∀ j < i, ¬ DensityFailure initial curvature massPolynomial strain mass j) ∧
      DensityFailure initial curvature massPolynomial strain mass i := by
  refine ⟨index.val, inside, ?_, failed⟩
  intro j before
  have correct := prior ⟨j, by omega⟩
  simp only [if_pos before] at correct
  exact correct.2.2

set_option backward.isDefEq.respectTransparency false in
private theorem read_stored (p : Stored) (index : Std.Usize) (inside : index.val < 12) :
    Array.index_usize p.coefficients index = ok (stored p ⟨index.val, inside⟩) := by
  unfold stored
  exact array_read p.coefficients index inside

private theorem density_body_spec (initial curvature massPolynomial current : Stored) (strain mass : Signed)
    (index : Std.Usize) (bound : index.val ≤ 12)
    (prior : DensityPrefix initial curvature massPolynomial strain mass index.val current) :
    free_surface.residual.density_coefficients_loop.body strain mass curvature massPolynomial current index
      ⦃ reply => DensityBodyReply initial curvature massPolynomial strain mass index reply ⦄ := by
  by_cases inside : index.val < 12
  · have active : index < free_surface.residual.SPATIAL := by
      unfold free_surface.residual.SPATIAL; scalar_tac
    let curvature_word := stored curvature ⟨index.val, inside⟩
    let mass_word := stored massPolynomial ⟨index.val, inside⟩
    let current_word := stored current ⟨index.val, inside⟩
    have read_curvature : Array.index_usize curvature.coefficients index = ok curvature_word :=
      read_stored curvature index inside
    have read_mass : Array.index_usize massPolynomial.coefficients index = ok mass_word :=
      read_stored massPolynomial index inside
    have read_current : Array.index_usize current.coefficients index = ok current_word :=
      read_stored current index inside
    have curvature_value : signedValue curvature_word = coefficient curvature index.val := by
      rw [coefficient_inside curvature index.val inside]
    have mass_value : signedValue mass_word = coefficient massPolynomial index.val := by
      rw [coefficient_inside massPolynomial index.val inside]
    have current_value : signedValue current_word = coefficient initial index.val :=
      density_prefix_current initial curvature massPolynomial current strain mass index inside prior
    unfold free_surface.residual.density_coefficients_loop.body
    rw [if_pos active, read_curvature, bind_tc_ok]
    obtain ⟨reply, strain_call, strain_meaning⟩ := spec_imp_exists (signed_multiply_spec curvature_word strain)
    rw [strain_call, bind_tc_ok]
    cases reply
    case Err error =>
      simp only [free_surface.residual.checked, bind_tc_ok, core.result.Result.Insts.CoreOpsTry.branch,
        core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual,
        core.convert.FromSame.from, spec_ok, DensityBodyReply]
      refine ⟨True.intro, density_failure_prefix initial curvature massPolynomial current strain mass index inside prior (Or.inl ?_)⟩
      simpa only [SignedReply, strainTerm, curvature_value] using strain_meaning
    rename_i strain_product
    simp only [free_surface.residual.checked, bind_tc_ok, core.result.Result.Insts.CoreOpsTry.branch]
    try dsimp! only
    rw [read_mass, bind_tc_ok]
    have strain_value : signedValue strain_product = strainTerm curvature strain index.val := by
      simpa only [strainTerm, curvature_value] using strain_meaning.2
    have strain_fits : (strainTerm curvature strain index.val).natAbs < capacity := by
      rw [← strain_value]
      exact signed_fits strain_product
    obtain ⟨reply, mass_call, mass_meaning⟩ := spec_imp_exists (signed_multiply_spec mass_word mass)
    rw [mass_call, bind_tc_ok]
    cases reply
    case Err error =>
      simp only [bind_tc_ok,
        core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual,
        core.convert.FromSame.from, spec_ok, DensityBodyReply]
      refine ⟨True.intro, density_failure_prefix initial curvature massPolynomial current strain mass index inside prior
        (Or.inr (Or.inl ⟨strain_fits, ?_⟩))⟩
      simpa only [SignedReply, massTerm, mass_value] using mass_meaning
    rename_i mass_product
    simp only [bind_tc_ok]
    try dsimp! only
    rw [read_current, bind_tc_ok]
    have mass_product_value : signedValue mass_product = massTerm massPolynomial mass index.val := by
      simpa only [massTerm, mass_value] using mass_meaning.2
    have mass_fits : (massTerm massPolynomial mass index.val).natAbs < capacity := by
      rw [← mass_product_value]
      exact signed_fits mass_product
    obtain ⟨reply, difference_call, difference_meaning⟩ := spec_imp_exists
      (signed_subtract_spec current_word strain_product)
    rw [difference_call, bind_tc_ok]
    cases reply
    case Err error =>
      simp only [bind_tc_ok,
        core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual,
        core.convert.FromSame.from, spec_ok, DensityBodyReply]
      refine ⟨True.intro, density_failure_prefix initial curvature massPolynomial current strain mass index inside prior
        (Or.inr (Or.inr (Or.inl ⟨strain_fits, mass_fits, ?_⟩)))⟩
      simpa only [SignedReply, firstDifference, current_value, strain_value] using difference_meaning
    rename_i middle
    simp only [bind_tc_ok]
    try dsimp! only
    have middle_value : signedValue middle = firstDifference initial curvature strain index.val := by
      simpa only [firstDifference, current_value, strain_value] using difference_meaning.2
    have middle_fits : (firstDifference initial curvature strain index.val).natAbs < capacity := by
      rw [← middle_value]
      exact signed_fits middle
    have first_update := array_update current.coefficients index middle inside
    rw [first_update, bind_tc_ok]
    have read_middle : Array.index_usize (current.coefficients.set index middle) index = ok middle := by
      rw [array_read (current.coefficients.set index middle) index inside,
        array_set_same current.coefficients index middle inside]
    rw [read_middle, bind_tc_ok]
    obtain ⟨reply, last_call, last_meaning⟩ := spec_imp_exists (signed_subtract_spec middle mass_product)
    rw [last_call, bind_tc_ok]
    cases reply
    case Err error =>
      simp only [bind_tc_ok,
        core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual,
        core.convert.FromSame.from, spec_ok, DensityBodyReply]
      refine ⟨True.intro, density_failure_prefix initial curvature massPolynomial current strain mass index inside prior
        (Or.inr (Or.inr (Or.inr ⟨strain_fits, mass_fits, middle_fits, ?_⟩)))⟩
      simpa only [SignedReply, densityTerm, middle_value, mass_product_value] using last_meaning
    rename_i last
    simp only [bind_tc_ok]
    try dsimp! only
    have last_value : signedValue last = densityTerm initial curvature massPolynomial strain mass index.val := by
      simpa only [densityTerm, middle_value, mass_product_value] using last_meaning.2
    have last_update := array_update (current.coefficients.set index middle) index last inside
    rw [last_update, bind_tc_ok]
    obtain ⟨next, advanced, next_meaning⟩ := spec_imp_exists
      (Std.Usize.add_spec (x := index) (y := 1#usize) (by scalar_tac))
    have next_value : next.val = index.val + 1 := by scalar_tac
    rw [advanced, bind_tc_ok, spec_ok]
    change next.val ≤ 12 ∧
      DensityPrefix initial curvature massPolynomial strain mass next.val
        (replace (replace current index middle) index last) ∧ 12 - next.val < 12 - index.val
    refine ⟨by omega, ?_, by omega⟩
    rw [next_value]
    exact density_prefix_step initial curvature massPolynomial current strain mass index inside middle last prior last_meaning.1 last_value
      (density_no_failure initial curvature massPolynomial strain mass index.val strain_fits mass_fits middle_fits
        (by rw [← last_value]; exact signed_fits last))
  · have finished : index.val = 12 := by omega
    have inactive : ¬ index < free_surface.residual.SPATIAL := by
      unfold free_surface.residual.SPATIAL; scalar_tac
    simp only [free_surface.residual.density_coefficients_loop.body, if_neg inactive,
      spec_ok, DensityBodyReply]
    simpa only [finished] using prior


private theorem density_loop_spec (initial curvature massPolynomial current : Stored) (strain mass : Signed)
    (index : Std.Usize) (bound : index.val ≤ 12)
    (prior : DensityPrefix initial curvature massPolynomial strain mass index.val current) :
    free_surface.residual.density_coefficients_loop current strain mass curvature massPolynomial index
      ⦃ reply => DensityCoefficientReply initial curvature massPolynomial strain mass reply ⦄ := by
  unfold free_surface.residual.density_coefficients_loop
  apply loop.spec_decr_nat
    (measure := fun next : Stored × Std.Usize => 12 - next.2.val)
    (inv := fun next => next.2.val ≤ 12 ∧ DensityPrefix initial curvature massPolynomial strain mass next.2.val next.1)
    (post := fun reply => DensityCoefficientReply initial curvature massPolynomial strain mass reply)
    (body := fun next => free_surface.residual.density_coefficients_loop.body strain mass curvature massPolynomial next.1 next.2)
    (x := (current, index))
  · rintro ⟨value, position⟩ ⟨position_bound, invariant⟩
    apply spec_mono (density_body_spec initial curvature massPolynomial value strain mass position position_bound invariant)
    intro reply meaning
    cases reply with
    | cont next =>
      rcases next with ⟨out, next⟩
      exact ⟨⟨meaning.1, meaning.2.1⟩, meaning.2.2⟩
    | done reply =>
      cases reply with
      | Ok out => exact density_prefix_complete initial curvature massPolynomial out strain mass meaning
      | Err error => exact meaning
  · exact ⟨bound, prior⟩

/-- Every stored coefficient is processed. Capacity refusal reports the least failed
coefficient and the first failed operation within it, preserving source evaluation order. -/
theorem density_coefficients_spec (initial curvature massPolynomial : Stored) (strain mass : Signed) :
    free_surface.residual.density_coefficients initial strain mass curvature massPolynomial
      ⦃ reply => DensityCoefficientReply initial curvature massPolynomial strain mass reply ⦄ := by
  exact density_loop_spec initial curvature massPolynomial initial strain mass 0#usize (by decide)
    (density_prefix_initial initial curvature massPolynomial strain mass)

theorem density_coefficients_success (initial curvature massPolynomial out : Stored) (strain mass : Signed)
    (actual : free_surface.residual.density_coefficients initial strain mass curvature massPolynomial = ok (.Ok out)) :
    AllCanonical out ∧ ∀ i, coefficient out i = densityTerm initial curvature massPolynomial strain mass i := by
  have correct := density_coefficients_spec initial curvature massPolynomial strain mass
  simpa only [actual, spec_ok, DensityCoefficientReply] using correct

private theorem polynomial_density_shape (initial curvature massPolynomial out : Polynomial ℚ)
    (strain mass : ℚ)
    (exact_coefficient : ∀ i, out.coeff i = initial.coeff i - curvature.coeff i * strain - massPolynomial.coeff i * mass) :
    out = initial - strain • curvature - mass • massPolynomial := by
  apply Polynomial.ext
  intro i
  rw [exact_coefficient]
  simp only [Polynomial.coeff_sub, Polynomial.coeff_smul, smul_eq_mul]
  ring

/-- Shared denominators allow exact integer coefficient identities to become exact rational polynomials. -/
theorem density_coefficients_rational (initial curvature massPolynomial out : Stored) (strain mass : Signed)
    (d : Denominator)
    (actual : free_surface.residual.density_coefficients initial strain mass curvature massPolynomial = ok (.Ok out)) :
    rational out d = rational initial d - (signedValue strain : ℚ) • rational curvature d -
      (signedValue mass : ℚ) • rational massPolynomial d := by
  have meaning := (density_coefficients_success initial curvature massPolynomial out strain mass actual).2
  apply polynomial_density_shape
  intro i
  simp only [rational_coefficient]
  rw [meaning i]
  simp only [densityTerm, firstDifference, strainTerm, massTerm, Int.cast_sub, Int.cast_mul]
  ring

theorem native_denominator_positive {r : free_surface.CellReconstruction} {m : Nat}
    {context : free_surface.residual.Context} (meaning : ContextMeaning r m context) :
    0 < natValue context.native_denominator := by
  rw [meaning.native_denominator_eq]
  exact Nat.mul_pos (by decide) meaning.kappa_denominator_positive

theorem alpha_numerator_positive {r : free_surface.CellReconstruction} {m : Nat}
    {context : free_surface.residual.Context} (meaning : ContextMeaning r m context) :
    0 < natValue context.alpha_numerator := by
  rw [meaning.numbers.alpha_numerator]
  exact Nat.mul_pos (meaning.parameters.1 2 (by decide)).1
    (pow_pos (meaning.parameters.1 0 (by decide)).2.1 _)

theorem alpha_denominator_positive {r : free_surface.CellReconstruction} {m : Nat}
    {context : free_surface.residual.Context} (meaning : ContextMeaning r m context) (positive : 0 < m) :
    0 < natValue context.alpha_denominator := by
  rw [meaning.numbers.alpha_denominator]
  exact Nat.mul_pos (Nat.mul_pos (meaning.parameters.1 2 (by decide)).2.1 positive)
    (pow_pos (meaning.parameters.1 0 (by decide)).1 _)

theorem depth_denominator_fourth_positive {r : free_surface.CellReconstruction} {m : Nat}
    {context : free_surface.residual.Context} (meaning : ContextMeaning r m context) :
    0 < natValue context.depth_denominator_fourth := by
  rw [meaning.numbers.depth_denominator_fourth]
  exact pow_pos (meaning.parameters.1 0 (by decide)).2.1 _

private theorem curvature_denominator_positive {r : free_surface.CellReconstruction} {m : Nat}
    {context : free_surface.residual.Context} (meaning : ContextMeaning r m context) :
    0 < curvatureDenominator r.parameters.ratios := by
  have depth := (meaning.parameters.1 0 (by decide)).2.1
  have lcm : 0 < primitiveLcm := by decide
  dsimp only [curvatureDenominator]
  positivity

private theorem mass_denominator_positive {r : free_surface.CellReconstruction} {m : Nat}
    {context : free_surface.residual.Context} (meaning : ContextMeaning r m context) (positive : 0 < m) :
    0 < massDenominator r.parameters.ratios m := by
  exact Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (meaning.parameters.1 1 (by decide)).2.1
    (meaning.parameters.1 0 (by decide)).2.1) positive) (meaning.parameters.1 0 (by decide)).1

theorem density_denominator_positive {r : free_surface.CellReconstruction} {m : Nat}
    {context : free_surface.residual.Context} (meaning : ContextMeaning r m context) (positive : 0 < m) :
    0 < natValue context.density_denominator := by
  have native : 0 < nativeDenominator r.parameters.ratios := by
    simpa only [meaning.numbers.native_denominator] using native_denominator_positive meaning
  have alpha : 0 < alphaDenominator r.parameters.ratios m := by
    simpa only [meaning.numbers.alpha_denominator] using alpha_denominator_positive meaning positive
  rw [meaning.numbers.density_denominator]
  exact Nat.mul_pos (Nat.mul_pos (Nat.mul_pos native alpha) (curvature_denominator_positive meaning))
    (mass_denominator_positive meaning positive)

/-- This denominator is justified by the actual constructor meaning and the checked nonzero mode. -/
def sourceDensityDenominator {r : free_surface.CellReconstruction} {m : Nat}
    {context : free_surface.residual.Context} (meaning : ContextMeaning r m context) (positive : 0 < m) : Denominator :=
  ⟨natValue context.density_denominator, density_denominator_positive meaning positive⟩


private def loadPolynomial (load negative : Signed) : Stored :=
  replace (replace zero 0#usize load) 1#usize negative

private theorem load_index_shape (value negative : Int) (i : Nat) :
    (if 1 = i then (if i < 12 then negative else 0)
      else if 0 = i then (if i < 12 then value else 0) else 0) =
      if i = 0 then value else if i = 1 then negative else 0 := by
  by_cases at_zero : i = 0
  · subst i
    norm_num
  · by_cases at_one : i = 1
    · subst i
      norm_num
    · simp [at_zero, at_one, Ne.symm at_zero, Ne.symm at_one]

set_option backward.isDefEq.respectTransparency false in
private theorem loadPolynomial_coefficient (load negative : Signed) (i : Nat) :
    coefficient (loadPolynomial load negative) i =
      if i = 0 then signedValue load else if i = 1 then signedValue negative else 0 := by
  rw [loadPolynomial, coefficient_replace_formula, coefficient_replace_formula, zero_coefficient]
  change (if 1 = i then (if i < 12 then signedValue negative else 0)
      else if 0 = i then (if i < 12 then signedValue load else 0) else 0) = _
  exact load_index_shape (signedValue load) (signedValue negative) i

private theorem load_coefficient_shape (value negative : Int) (d i : Nat)
    (opposite : negative = -value) :
    ((if i = 0 then value else if i = 1 then negative else 0 : Int) : ℚ) / d =
      ((value : ℚ) / d) * ((1 : Polynomial ℚ) - Polynomial.X).coeff i := by
  simp only [Polynomial.coeff_sub, Polynomial.coeff_one, Polynomial.coeff_X]
  by_cases at_zero : i = 0
  · subst i
    norm_num
  · by_cases at_one : i = 1
    · subst i
      rw [opposite]
      norm_num
      ring
    · simp [at_zero, at_one, Ne.symm at_one]

private theorem loadPolynomial_rational (load negative : Signed) (d : Denominator)
    (opposite : signedValue negative = -signedValue load) :
    rational (loadPolynomial load negative) d = ((signedValue load : ℚ) / d.val) • (1 - Polynomial.X) := by
  apply Polynomial.ext
  intro i
  rw [rational_coefficient, loadPolynomial_coefficient, Polynomial.coeff_smul, smul_eq_mul]
  exact load_coefficient_shape (signedValue load) (signedValue negative) d.val i opposite

set_option backward.isDefEq.respectTransparency false in
private theorem borrow_equation (values : Array Signed 12#usize) (index : Std.Usize)
    (inside : index.val < 12) :
    Array.index_mut_usize values index = ok (arrayEntry values ⟨index.val, inside⟩, values.set index) := by
  rw [Array.index_mut_usize, array_read values index inside, bind_tc_ok]

private theorem cast_scaled (value out : Int) (factor : Nat) (meaning : out = value * (factor : Int)) :
    (out : ℚ) = (value : ℚ) * factor := by
  rw [meaning, Int.cast_mul, Int.cast_natCast]

def densityExpression (context : free_surface.residual.Context) (native target rate : Signed)
    (curvature : Stored) (d : Denominator) : Polynomial ℚ :=
  (((signedValue target : ℚ) * natValue context.density_load_scale) / d.val) • (1 - Polynomial.X) -
    ((signedValue native : ℚ) * natValue context.density_strain_scale) • rational curvature d -
    ((signedValue rate : ℚ) * natValue context.density_mass_scale) • rational context.mass d

def DensityReply (context : free_surface.residual.Context) (native target rate : Signed)
    (curvature : Stored) (reply : core.result.Result Stored Refusal) : Prop :=
  match reply with
  | .Ok out => AllCanonical out ∧ ∀ d, rational out d = densityExpression context native target rate curvature d
  | .Err error => error = .ArithmeticCapacity .Density

/-- The returned density is derived from the actual load, candidate, rate and retained curvature. -/
theorem density_success (context : free_surface.residual.Context) (native target rate : Signed)
    (curvature out : Stored)
    (actual : free_surface.residual.Context.density context native target rate curvature = ok (.Ok out)) :
    AllCanonical out ∧ ∀ d, rational out d = densityExpression context native target rate curvature d := by
  unfold free_surface.residual.Context.density at actual
  rw [zero_equation, bind_tc_ok] at actual
  obtain ⟨reply, load_call, load_meaning⟩ := spec_imp_exists (signed_scale_spec target context.density_load_scale)
  rw [load_call, bind_tc_ok] at actual
  cases reply
  case Err error =>
    simp only [free_surface.residual.checked, core.result.Result.Insts.CoreOpsTry.branch, bind_tc_ok,
      core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual,
      core.convert.FromSame.from] at actual
    cases actual
  rename_i load
  simp only [free_surface.residual.checked, core.result.Result.Insts.CoreOpsTry.branch, bind_tc_ok] at actual
  try dsimp! only at actual
  rw [signed_clone_spec load, bind_tc_ok, array_update zero.coefficients 0#usize load (by decide), bind_tc_ok] at actual
  obtain ⟨negative, negative_call, _negative_canonical, negative_value⟩ := spec_imp_exists (negate_spec load)
  rw [negative_call, bind_tc_ok, borrow_equation (zero.coefficients.set 0#usize load) 1#usize (by decide), bind_tc_ok] at actual
  try dsimp! only [Aeneas.Std.uncurry] at actual
  obtain ⟨reply, strain_call, strain_meaning⟩ := spec_imp_exists (signed_scale_spec native context.density_strain_scale)
  rw [strain_call, bind_tc_ok] at actual
  cases reply
  case Err error =>
    simp only [bind_tc_ok,
      core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual,
      core.convert.FromSame.from] at actual
    cases actual
  rename_i strain
  simp only [bind_tc_ok] at actual
  try dsimp! only at actual
  obtain ⟨reply, mass_call, mass_meaning⟩ := spec_imp_exists (signed_scale_spec rate context.density_mass_scale)
  rw [mass_call, bind_tc_ok] at actual
  cases reply
  case Err error =>
    simp only [bind_tc_ok,
      core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual,
      core.convert.FromSame.from] at actual
    cases actual
  rename_i mass
  simp only [bind_tc_ok] at actual
  try dsimp! only at actual
  change free_surface.residual.density_coefficients (loadPolynomial load negative) strain mass curvature context.mass = ok (.Ok out) at actual
  have canonical := (density_coefficients_success (loadPolynomial load negative) curvature context.mass out strain mass actual).1
  refine ⟨canonical, ?_⟩
  intro d
  have decoded := density_coefficients_rational (loadPolynomial load negative) curvature context.mass out strain mass d actual
  rw [loadPolynomial_rational load negative d negative_value] at decoded
  have load_value := cast_scaled (signedValue target) (signedValue load) (natValue context.density_load_scale) load_meaning.2
  have strain_value := cast_scaled (signedValue native) (signedValue strain) (natValue context.density_strain_scale) strain_meaning.2
  have mass_value := cast_scaled (signedValue rate) (signedValue mass) (natValue context.density_mass_scale) mass_meaning.2
  rw [load_value, strain_value, mass_value] at decoded
  exact decoded

private def DensityTotalReply (reply : core.result.Result Stored Refusal) : Prop :=
  match reply with
  | .Ok _ => True
  | .Err error => error = .ArithmeticCapacity .Density

private theorem density_total (context : free_surface.residual.Context) (native target rate : Signed)
    (curvature : Stored) :
    free_surface.residual.Context.density context native target rate curvature
      ⦃ reply => DensityTotalReply reply ⦄ := by
  unfold free_surface.residual.Context.density
  rw [zero_equation, bind_tc_ok]
  obtain ⟨reply, load_call, _load_meaning⟩ := spec_imp_exists (signed_scale_spec target context.density_load_scale)
  rw [load_call, bind_tc_ok]
  cases reply
  case Err error =>
    simp only [free_surface.residual.checked, core.result.Result.Insts.CoreOpsTry.branch, bind_tc_ok,
      core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual,
      core.convert.FromSame.from, spec_ok, DensityTotalReply]
  rename_i load
  simp only [free_surface.residual.checked, core.result.Result.Insts.CoreOpsTry.branch, bind_tc_ok]
  try dsimp! only
  rw [signed_clone_spec load, bind_tc_ok, array_update zero.coefficients 0#usize load (by decide), bind_tc_ok]
  obtain ⟨negative, negative_call, _negative_meaning⟩ := spec_imp_exists (negate_spec load)
  rw [negative_call, bind_tc_ok, borrow_equation (zero.coefficients.set 0#usize load) 1#usize (by decide), bind_tc_ok]
  try dsimp! only [Aeneas.Std.uncurry]
  obtain ⟨reply, strain_call, _strain_meaning⟩ := spec_imp_exists (signed_scale_spec native context.density_strain_scale)
  rw [strain_call, bind_tc_ok]
  cases reply
  case Err error =>
    simp only [bind_tc_ok,
      core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual,
      core.convert.FromSame.from, spec_ok, DensityTotalReply]
  rename_i strain
  simp only [bind_tc_ok]
  try dsimp! only
  obtain ⟨reply, mass_call, _mass_meaning⟩ := spec_imp_exists (signed_scale_spec rate context.density_mass_scale)
  rw [mass_call, bind_tc_ok]
  cases reply
  case Err error =>
    simp only [bind_tc_ok,
      core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual,
      core.convert.FromSame.from, spec_ok, DensityTotalReply]
  rename_i mass
  simp only [bind_tc_ok]
  try dsimp! only
  change free_surface.residual.density_coefficients (loadPolynomial load negative) strain mass curvature context.mass
    ⦃ reply => DensityTotalReply reply ⦄
  apply spec_mono (density_coefficients_spec (loadPolynomial load negative) curvature context.mass strain mass)
  intro reply meaning
  cases reply with
  | Ok _ => trivial
  | Err error => exact meaning.1

/-- Outer extraction totality is unconditional. An inner capacity refusal remains a
refusal; only successful calls assert the complete source density polynomial. -/
theorem density_spec (context : free_surface.residual.Context) (native target rate : Signed)
    (curvature : Stored) :
    free_surface.residual.Context.density context native target rate curvature
      ⦃ reply => DensityReply context native target rate curvature reply ⦄ := by
  obtain ⟨reply, called, meaning⟩ := spec_imp_exists (density_total context native target rate curvature)
  rw [called, spec_ok]
  cases reply with
  | Ok out => exact density_success context native target rate curvature out called
  | Err _ => exact meaning

open Navier.Semantics.FreeSurfaceSourcePolynomialResidualSlab

private theorem rational_rescale_coefficient (value : Int) (new old : Nat) (old_positive : 0 < old) :
    (value : ℚ) / new = ((old : ℚ) / new) * ((value : ℚ) / old) := by
  have old_ne : (old : ℚ) ≠ 0 := by exact_mod_cast Nat.ne_of_gt old_positive
  field_simp

/-- Changing a shared denominator rescales the exact same stored coefficient words. -/
theorem rational_rescale (p : Stored) (new old : Denominator) :
    rational p new = ((old.val : ℚ) / new.val) • rational p old := by
  apply Polynomial.ext
  intro i
  rw [rational_coefficient, Polynomial.coeff_smul, smul_eq_mul, rational_coefficient]
  exact rational_rescale_coefficient (coefficient p i) new.val old.val old.property

theorem curvatureRat_expanded (q : ℚ) (p : Polynomial ℚ) :
    curvatureRat q p = p + q • forwardRat (forwardRat p) + q • backwardRat (backwardRat p) +
      (4 * q) • backwardRat (forwardRat p) +
      q ^ 2 • backwardRat (backwardRat (forwardRat (forwardRat p))) := by
  simp only [curvatureRat, backwardRat_add, backwardRat_smul, smul_add, smul_smul]
  module

private theorem curvature_scaled_shape (l a b m : ℚ) (p : Polynomial ℚ) (b_ne : b ≠ 0) :
    (l ^ 4 * b ^ 4) • p +
      (l ^ 2 * (a ^ 2 * m) * b ^ 2) • (l • forwardRat (l • forwardRat p)) +
      (l ^ 2 * (a ^ 2 * m) * b ^ 2) • (l • backwardRat (l • backwardRat p)) +
      (4 * (l ^ 2 * (a ^ 2 * m) * b ^ 2)) • (l • backwardRat (l • forwardRat p)) +
      ((a ^ 2 * m) ^ 2) •
        (l • backwardRat (l • backwardRat (l • forwardRat (l • forwardRat p)))) =
      (l ^ 4 * b ^ 4) • curvatureRat (m * (a / b) ^ 2) p := by
  rw [curvatureRat_expanded]
  simp only [forwardRat_smul, backwardRat_smul, smul_smul]
  apply Polynomial.ext
  intro i
  simp only [Polynomial.coeff_add, Polynomial.coeff_smul, smul_eq_mul]
  field_simp

/-- The source curvature cache is an exact common-denominator implementation of K_Q. -/
theorem curvatureExpression_physical {r : free_surface.CellReconstruction} {m : Nat}
    {context : free_surface.residual.Context} (meaning : ContextMeaning r m context)
    (k : Navier.Semantics.FreeSurfaceModeFamily.Frequency)
    (same_mode : waveSquareRat k = (m : ℚ)) (p : Polynomial ℚ) :
    curvatureExpression context p =
      ((primitiveLcm : ℚ) ^ 4 * (Admission.denominator r.parameters.ratios 0 : ℚ) ^ 4) •
        curvatureRat (depthSquareRat r k) p := by
  have b_ne : (Admission.denominator r.parameters.ratios 0 : ℚ) ≠ 0 := by
    exact_mod_cast Nat.ne_of_gt (meaning.parameters.1 0 (by decide)).2.1
  have depth : depthSquareRat r k = (m : ℚ) *
      ((Admission.numerator r.parameters.ratios 0 : ℚ) / Admission.denominator r.parameters.ratios 0) ^ 2 := by
    simp only [depthSquareRat, ratio, Admission.ratioValue, same_mode]
  rw [curvatureExpression, meaning.numbers.depth_denominator_fourth,
    meaning.numbers.depth_square_numerator, meaning.numbers.depth_square_denominator, depth]
  simp only [Nat.cast_mul, Nat.cast_pow, primitivePolynomial, Bool.false_eq_true, ↓reduceIte]
  exact curvature_scaled_shape primitiveLcm (Admission.numerator r.parameters.ratios 0)
    (Admission.denominator r.parameters.ratios 0) m p b_ne

/-- This denominator and every physical normalization below come from actual admitted words. -/
def sourceCurvatureDenominator {r : free_surface.CellReconstruction} {m : Nat}
    {context : free_surface.residual.Context} (meaning : ContextMeaning r m context) : Denominator :=
  ⟨curvatureDenominator r.parameters.ratios, curvature_denominator_positive meaning⟩

private theorem normalize_curvature_scalar (l b : Nat) (l_positive : 0 < l) (b_positive : 0 < b) :
    ((2 ^ 48 : ℚ) / (2 ^ 48 * (l ^ 4 : Nat) * (b ^ 4 : Nat) : Nat)) *
      ((l : ℚ) ^ 4 * (b : ℚ) ^ 4) = 1 := by
  have l_ne : (l : ℚ) ≠ 0 := by exact_mod_cast Nat.ne_of_gt l_positive
  have b_ne : (b : ℚ) ≠ 0 := by exact_mod_cast Nat.ne_of_gt b_positive
  simp only [Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat]
  field_simp

/-- A successful source curvature call, decoded with its internal denominator, is exactly
K_Q on the same polynomial; this retains every coefficient through degree eleven. -/
theorem curvature_normalized_success {r : free_surface.CellReconstruction} {m : Nat}
    {context : free_surface.residual.Context} (meaning : ContextMeaning r m context)
    (k : Navier.Semantics.FreeSurfaceModeFamily.Frequency) (same_mode : waveSquareRat k = (m : ℚ))
    (input out : Stored)
    (actual : free_surface.residual.Context.curvature context input = ok (.Ok out)) :
    rational out (sourceCurvatureDenominator meaning) =
      curvatureRat (depthSquareRat r k) (rational input auxiliaryDenominator) := by
  have raw := (curvature_success context input out actual).2 auxiliaryDenominator
  have rescaled := rational_rescale out (sourceCurvatureDenominator meaning) auxiliaryDenominator
  rw [raw, curvatureExpression_physical meaning k same_mode, smul_smul] at rescaled
  have scalar := normalize_curvature_scalar primitiveLcm (Admission.denominator r.parameters.ratios 0)
    (by decide) (meaning.parameters.1 0 (by decide)).2.1
  change ((2 ^ 48 : ℚ) / curvatureDenominator r.parameters.ratios) *
    ((primitiveLcm : ℚ) ^ 4 * (Admission.denominator r.parameters.ratios 0 : ℚ) ^ 4) = 1 at scalar
  change rational out (sourceCurvatureDenominator meaning) =
    (((2 ^ 48 : ℚ) / curvatureDenominator r.parameters.ratios) *
      ((primitiveLcm : ℚ) ^ 4 * (Admission.denominator r.parameters.ratios 0 : ℚ) ^ 4)) •
        curvatureRat (depthSquareRat r k) (rational input auxiliaryDenominator) at rescaled
  simpa only [scalar, one_smul] using rescaled

private theorem alpha_scalar (mu_n mu_d a b m : Nat)
    (mu_d_positive : 0 < mu_d) (a_positive : 0 < a) (b_positive : 0 < b) (m_positive : 0 < m) :
    ((mu_n * b ^ 3 : Nat) : ℚ) / (mu_d * m * a ^ 3 : Nat) =
      ((mu_n : ℚ) / mu_d) / ((m : ℚ) * ((a : ℚ) / b) ^ 3) := by
  have mu_d_ne : (mu_d : ℚ) ≠ 0 := by exact_mod_cast Nat.ne_of_gt mu_d_positive
  have a_ne : (a : ℚ) ≠ 0 := by exact_mod_cast Nat.ne_of_gt a_positive
  have b_ne : (b : ℚ) ≠ 0 := by exact_mod_cast Nat.ne_of_gt b_positive
  have m_ne : (m : ℚ) ≠ 0 := by exact_mod_cast Nat.ne_of_gt m_positive
  simp only [Nat.cast_mul, Nat.cast_pow]
  field_simp

theorem alpha_rational {r : free_surface.CellReconstruction} {m : Nat}
    {context : free_surface.residual.Context} (meaning : ContextMeaning r m context) (positive : 0 < m)
    (k : Navier.Semantics.FreeSurfaceModeFamily.Frequency) (same_mode : waveSquareRat k = (m : ℚ)) :
    (natValue context.alpha_numerator : ℚ) / natValue context.alpha_denominator = alphaRat r k := by
  rw [meaning.numbers.alpha_numerator, meaning.numbers.alpha_denominator]
  simp only [alphaNumerator, alphaDenominator, alphaRat, ratio, Admission.ratioValue, same_mode]
  exact alpha_scalar _ _ _ _ _ (meaning.parameters.1 2 (by decide)).2.1
    (meaning.parameters.1 0 (by decide)).1 (meaning.parameters.1 0 (by decide)).2.1 positive

private theorem auxiliary_scalar (an ad da dc dm : Nat)
    (ad_positive : 0 < ad) (da_positive : 0 < da) (dc_positive : 0 < dc) (dm_positive : 0 < dm) :
    ((an * da * dm : Nat) : ℚ) * ((dc : ℚ) / (da * ad * dc * dm : Nat)) = (an : ℚ) / ad := by
  have ad_ne : (ad : ℚ) ≠ 0 := by exact_mod_cast Nat.ne_of_gt ad_positive
  have da_ne : (da : ℚ) ≠ 0 := by exact_mod_cast Nat.ne_of_gt da_positive
  have dc_ne : (dc : ℚ) ≠ 0 := by exact_mod_cast Nat.ne_of_gt dc_positive
  have dm_ne : (dm : ℚ) ≠ 0 := by exact_mod_cast Nat.ne_of_gt dm_positive
  simp only [Nat.cast_mul]
  field_simp

/-- Decoding source curvature with Dg instead of its own denominator preserves the exact scale. -/
theorem curvature_density_denominator_success {r : free_surface.CellReconstruction} {m : Nat}
    {context : free_surface.residual.Context} (meaning : ContextMeaning r m context) (positive : 0 < m)
    (k : Navier.Semantics.FreeSurfaceModeFamily.Frequency) (same_mode : waveSquareRat k = (m : ℚ))
    (input out : Stored) (actual : free_surface.residual.Context.curvature context input = ok (.Ok out)) :
    rational out (sourceDensityDenominator meaning positive) =
      ((curvatureDenominator r.parameters.ratios : ℚ) / natValue context.density_denominator) •
        curvatureRat (depthSquareRat r k) (rational input auxiliaryDenominator) := by
  have rescaled := rational_rescale out (sourceDensityDenominator meaning positive) (sourceCurvatureDenominator meaning)
  rw [curvature_normalized_success meaning k same_mode input out actual] at rescaled
  exact rescaled

/-- The actual auxiliary scale implements alpha*K_Q, with the same source denominator Dg. -/
theorem auxiliary_curvature_success {r : free_surface.CellReconstruction} {m : Nat}
    {context : free_surface.residual.Context} (meaning : ContextMeaning r m context) (positive : 0 < m)
    (k : Navier.Semantics.FreeSurfaceModeFamily.Frequency) (same_mode : waveSquareRat k = (m : ℚ))
    (input out : Stored) (actual : free_surface.residual.Context.curvature context input = ok (.Ok out)) :
    (natValue context.auxiliary_scale : ℚ) • rational out (sourceDensityDenominator meaning positive) =
      alphaRat r k • curvatureRat (depthSquareRat r k) (rational input auxiliaryDenominator) := by
  have scalar : (natValue context.auxiliary_scale : ℚ) *
      ((curvatureDenominator r.parameters.ratios : ℚ) / natValue context.density_denominator) = alphaRat r k := by
    rw [← alpha_rational meaning positive k same_mode, meaning.numbers.auxiliary_scale,
      meaning.numbers.density_denominator, meaning.numbers.alpha_numerator, meaning.numbers.alpha_denominator]
    apply auxiliary_scalar
    · simpa only [meaning.numbers.alpha_denominator] using alpha_denominator_positive meaning positive
    · simpa only [meaning.numbers.native_denominator] using native_denominator_positive meaning
    · exact curvature_denominator_positive meaning
    · exact mass_denominator_positive meaning positive
  rw [curvature_density_denominator_success meaning positive k same_mode input out actual, smul_smul, scalar]

private theorem mass_scaled_shape (l rho_n rho_d a b m : ℚ) (p : Polynomial ℚ)
    (rho_d_ne : rho_d ≠ 0) (a_ne : a ≠ 0) (b_ne : b ≠ 0) (m_ne : m ≠ 0) :
    (rho_n * m * a ^ 2) •
      (l • backwardRat (l • backwardRat (l • forwardRat (l • forwardRat p)))) +
      (rho_n * b ^ 2 * l ^ 2) • (l • backwardRat (l • forwardRat p)) =
      (l ^ 4 * (rho_d * b * m * a)) •
        (((rho_n / rho_d) * (a / b)) • backwardRat (backwardRat (forwardRat (forwardRat p))) +
          ((rho_n / rho_d) / (m * (a / b))) • backwardRat (forwardRat p)) := by
  simp only [forwardRat_smul, backwardRat_smul, smul_smul]
  apply Polynomial.ext
  intro i
  simp only [Polynomial.coeff_add, Polynomial.coeff_smul, smul_eq_mul]
  field_simp

/-- The constructor's mass polynomial is exactly the physical mass operator after
its common scalar is removed; it is not a source-authority assumption. -/
theorem sourceMassPolynomial_physical {r : free_surface.CellReconstruction} {m : Nat}
    {context : free_surface.residual.Context} (meaning : ContextMeaning r m context) (positive : 0 < m)
    (k : Navier.Semantics.FreeSurfaceModeFamily.Frequency) (same_mode : waveSquareRat k = (m : ℚ)) :
    sourceMassPolynomial r m =
      ((primitiveLcm : ℚ) ^ 4 * (massDenominator r.parameters.ratios m : ℚ)) • massRat r k (chartRat r) := by
  have rho_d_ne : (Admission.denominator r.parameters.ratios 1 : ℚ) ≠ 0 := by
    exact_mod_cast Nat.ne_of_gt (meaning.parameters.1 1 (by decide)).2.1
  have a_ne : (Admission.numerator r.parameters.ratios 0 : ℚ) ≠ 0 := by
    exact_mod_cast Nat.ne_of_gt (meaning.parameters.1 0 (by decide)).1
  have b_ne : (Admission.denominator r.parameters.ratios 0 : ℚ) ≠ 0 := by
    exact_mod_cast Nat.ne_of_gt (meaning.parameters.1 0 (by decide)).2.1
  have m_ne : (m : ℚ) ≠ 0 := by exact_mod_cast Nat.ne_of_gt positive
  simp only [sourceMassPolynomial, massDenominator, Nat.cast_mul, primitivePolynomial,
    Bool.false_eq_true, ↓reduceIte, massRat, ratio, Admission.ratioValue, same_mode]
  exact mass_scaled_shape primitiveLcm (Admission.numerator r.parameters.ratios 1)
    (Admission.denominator r.parameters.ratios 1) (Admission.numerator r.parameters.ratios 0)
    (Admission.denominator r.parameters.ratios 0) m (chartRat r) rho_d_ne a_ne b_ne m_ne

/-- All mass terms decode from the same constructor-derived Dg used by the density. -/
theorem mass_density_denominator {r : free_surface.CellReconstruction} {m : Nat}
    {context : free_surface.residual.Context} (meaning : ContextMeaning r m context) (positive : 0 < m)
    (k : Navier.Semantics.FreeSurfaceModeFamily.Frequency) (same_mode : waveSquareRat k = (m : ℚ)) :
    rational context.mass (sourceDensityDenominator meaning positive) =
      (((2 ^ 48 : ℚ) / natValue context.density_denominator) *
        ((primitiveLcm : ℚ) ^ 4 * (massDenominator r.parameters.ratios m : ℚ))) • massRat r k (chartRat r) := by
  have rescaled := rational_rescale context.mass (sourceDensityDenominator meaning positive) auxiliaryDenominator
  rw [meaning.mass_rational, sourceMassPolynomial_physical meaning positive k same_mode, smul_smul] at rescaled
  exact rescaled

private theorem density_scale_identities (target native rate : Int) (an ad da dc dm b4 l : Nat)
    (ad_positive : 0 < ad) (da_positive : 0 < da) (dm_positive : 0 < dm)
    (b4_positive : 0 < b4) (l_positive : 0 < l) (dc_eq : dc = 2 ^ 48 * l ^ 4 * b4) :
    ((target : ℚ) * (ad * dc * dm : Nat)) / (da * ad * dc * dm : Nat) = (target : ℚ) / da ∧
    ((native : ℚ) * (an * dm : Nat)) * ((dc : ℚ) / (da * ad * dc * dm : Nat)) =
      ((an : ℚ) / ad) * ((native : ℚ) / da) ∧
    ((rate : ℚ) * (ad * b4 : Nat)) *
        (((2 ^ 48 : ℚ) / (da * ad * dc * dm : Nat)) * ((l : ℚ) ^ 4 * dm)) = (rate : ℚ) / da := by
  have ad_ne : (ad : ℚ) ≠ 0 := by exact_mod_cast Nat.ne_of_gt ad_positive
  have da_ne : (da : ℚ) ≠ 0 := by exact_mod_cast Nat.ne_of_gt da_positive
  have dm_ne : (dm : ℚ) ≠ 0 := by exact_mod_cast Nat.ne_of_gt dm_positive
  have b4_ne : (b4 : ℚ) ≠ 0 := by exact_mod_cast Nat.ne_of_gt b4_positive
  have l_ne : (l : ℚ) ≠ 0 := by exact_mod_cast Nat.ne_of_gt l_positive
  rw [dc_eq]
  simp only [Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat]
  refine ⟨?_, ?_, ?_⟩
  · field_simp
  · field_simp
  · field_simp

private theorem source_density_scales {r : free_surface.CellReconstruction} {m : Nat}
    {context : free_surface.residual.Context} (meaning : ContextMeaning r m context) (positive : 0 < m)
    (native target rate : Signed) :
    ((signedValue target : ℚ) * natValue context.density_load_scale) / natValue context.density_denominator =
        (signedValue target : ℚ) / natValue context.native_denominator ∧
    ((signedValue native : ℚ) * natValue context.density_strain_scale) *
        ((curvatureDenominator r.parameters.ratios : ℚ) / natValue context.density_denominator) =
      ((natValue context.alpha_numerator : ℚ) / natValue context.alpha_denominator) *
        ((signedValue native : ℚ) / natValue context.native_denominator) ∧
    ((signedValue rate : ℚ) * natValue context.density_mass_scale) *
        (((2 ^ 48 : ℚ) / natValue context.density_denominator) *
          ((primitiveLcm : ℚ) ^ 4 * (massDenominator r.parameters.ratios m : ℚ))) =
      (signedValue rate : ℚ) / natValue context.native_denominator := by
  rw [meaning.numbers.density_load_scale, meaning.numbers.density_strain_scale,
    meaning.numbers.density_mass_scale, meaning.numbers.density_denominator,
    meaning.numbers.native_denominator, meaning.numbers.alpha_numerator, meaning.numbers.alpha_denominator]
  apply density_scale_identities
  · simpa only [meaning.numbers.alpha_denominator] using alpha_denominator_positive meaning positive
  · simpa only [meaning.numbers.native_denominator] using native_denominator_positive meaning
  · exact mass_denominator_positive meaning positive
  · exact pow_pos (meaning.parameters.1 0 (by decide)).2.1 _
  · decide
  · rfl

/-- The three raw source terms have their actual physical scale, with native candidate
amplitude and target load kept separate. The constructor meaning is proved from Context.new. -/
theorem density_normalized_success {r : free_surface.CellReconstruction} {m : Nat}
    {context : free_surface.residual.Context} (meaning : ContextMeaning r m context) (positive : 0 < m)
    (k : Navier.Semantics.FreeSurfaceModeFamily.Frequency) (same_mode : waveSquareRat k = (m : ℚ))
    (native target rate : Signed) (curvature out : Stored)
    (actual_curvature : free_surface.residual.Context.curvature context context.chart = ok (.Ok curvature))
    (actual_density : free_surface.residual.Context.density context native target rate curvature = ok (.Ok out)) :
    rational out (sourceDensityDenominator meaning positive) =
      ((signedValue target : ℚ) / natValue context.native_denominator) • (1 - Polynomial.X) -
      (alphaRat r k * ((signedValue native : ℚ) / natValue context.native_denominator)) •
        curvatureRat (depthSquareRat r k) (chartRat r) -
      ((signedValue rate : ℚ) / natValue context.native_denominator) • massRat r k (chartRat r) := by
  have raw := (density_success context native target rate curvature out actual_density).2
    (sourceDensityDenominator meaning positive)
  have curvature_value := curvature_density_denominator_success meaning positive k same_mode
    context.chart curvature actual_curvature
  rw [meaning.chart_rational] at curvature_value
  have mass_value := mass_density_denominator meaning positive k same_mode
  have scales := source_density_scales meaning positive native target rate
  change rational out (sourceDensityDenominator meaning positive) =
    (((signedValue target : ℚ) * natValue context.density_load_scale) / natValue context.density_denominator) •
        (1 - Polynomial.X) -
      ((signedValue native : ℚ) * natValue context.density_strain_scale) •
        rational curvature (sourceDensityDenominator meaning positive) -
      ((signedValue rate : ℚ) * natValue context.density_mass_scale) •
        rational context.mass (sourceDensityDenominator meaning positive) at raw
  rw [curvature_value, mass_value] at raw
  simp only [smul_smul] at raw
  rw [scales.1, scales.2.1, scales.2.2, alpha_rational meaning positive k same_mode] at raw
  exact raw

/-- This public physical auxiliary contract requires the actual constructor call, rather
than a supplied Context validity or polynomial representation assertion. -/
theorem auxiliary_curvature_source_success (receipt : free_surface.CellReceipt) (m : Std.U64)
    (context : free_surface.residual.Context) (k : Navier.Semantics.FreeSurfaceModeFamily.Frequency)
    (same_mode : waveSquareRat k = (m.val : ℚ)) (positive : 0 < m.val) (input out : Stored)
    (constructed : free_surface.residual.Context.new receipt m = ok (.Ok context))
    (actual : free_surface.residual.Context.curvature context input = ok (.Ok out)) :
    let meaning := context_new_meaning receipt m context constructed
    (natValue context.auxiliary_scale : ℚ) • rational out (sourceDensityDenominator meaning positive) =
      alphaRat receipt.reconstruction k • curvatureRat (depthSquareRat receipt.reconstruction k)
        (rational input auxiliaryDenominator) :=
  auxiliary_curvature_success (context_new_meaning receipt m context constructed) positive k same_mode input out actual

/-- Actual emitted calls for one endpoint density. These fields retain source custody:
no polynomial density, admission, residual bound or solver assertion is supplied. -/
structure DensitySourceCalls (context : free_surface.residual.Context)
    (r : free_surface.CellReconstruction) (later : Bool) (phase : Fin 2) (curvature out : Stored) where
  native0 : Signed
  native1 : Signed
  target : Signed
  difference : Signed
  rate : Signed
  native0_call : free_surface.residual.Context.endpoint context
    (Navier.FreeSurface.Evolution.phaseWord r.force_start phase)
    (Navier.FreeSurface.Evolution.phaseWord r.eta_start phase) false = ok (.Ok native0)
  native1_call : free_surface.residual.Context.endpoint context
    (Navier.FreeSurface.Evolution.phaseWord r.force_end phase)
    (Navier.FreeSurface.Evolution.phaseWord r.eta_end phase) false = ok (.Ok native1)
  target_call : free_surface.residual.Context.endpoint context
    (Navier.FreeSurface.Evolution.phaseWord (if later then r.force_end else r.force_start) phase)
    (Navier.FreeSurface.Evolution.phaseWord (if later then r.eta_end else r.eta_start) phase) true = ok (.Ok target)
  difference_call : free_surface.residual.arithmetic.Signed.subtract native1 native0 = ok (.Ok difference)
  rate_call : free_surface.residual.arithmetic.Signed.scale_word difference 32#u64 = ok (.Ok rate)
  density_call : free_surface.residual.Context.density context (if later then native1 else native0)
    target rate curvature = ok (.Ok out)

private theorem rate_fraction (first last difference rate : Int) (d : Nat)
    (difference_value : difference = last - first) (rate_value : rate = difference * 32) :
    (rate : ℚ) / d = 32 * ((last : ℚ) / d - (first : ℚ) / d) := by
  rw [rate_value, difference_value]
  simp only [Int.cast_mul, Int.cast_sub, Int.cast_ofNat]
  ring

/-- Source endpoint subtraction and the exact fixed 1/32 step derive the native rate. -/
theorem native_rate_source_success (receipt : free_surface.CellReceipt) (m : Std.U64)
    (context : free_surface.residual.Context) (later : Bool) (phase : Fin 2) (curvature out : Stored)
    (constructed : free_surface.residual.Context.new receipt m = ok (.Ok context))
    (calls : DensitySourceCalls context receipt.reconstruction later phase curvature out) :
    (signedValue calls.rate : ℚ) / natValue context.native_denominator = nativeRate receipt.reconstruction phase := by
  have difference_value := signed_subtract_spec calls.native1 calls.native0
  rw [calls.difference_call, spec_ok] at difference_value
  change Canonical calls.difference ∧ signedValue calls.difference =
    signedValue calls.native1 - signedValue calls.native0 at difference_value
  have rate_value := signed_scale_word_spec calls.difference 32#u64
  rw [calls.rate_call, spec_ok] at rate_value
  change Canonical calls.rate ∧ signedValue calls.rate = signedValue calls.difference * 32 at rate_value
  have fraction := rate_fraction (signedValue calls.native0) (signedValue calls.native1)
    (signedValue calls.difference) (signedValue calls.rate) (natValue context.native_denominator)
    difference_value.2 rate_value.2
  have first := endpoint_source_success receipt m context false phase calls.native0 constructed calls.native0_call
  have last := endpoint_source_success receipt m context true phase calls.native1 constructed calls.native1_call
  rw [first, last] at fraction
  exact fraction

private theorem selected_native_fraction (r : free_surface.CellReconstruction) (later : Bool) (phase : Fin 2)
    (first last : Signed) (d : Nat)
    (first_value : (signedValue first : ℚ) / d = nativeEndpoint r false phase)
    (last_value : (signedValue last : ℚ) / d = nativeEndpoint r true phase) :
    (signedValue (if later then last else first) : ℚ) / d = nativeEndpoint r later phase := by
  cases later with
  | false => exact first_value
  | true => exact last_value

private theorem backwardRat_top : backwardRat (Polynomial.C (1 : ℚ)) = 1 - Polynomial.X := by
  norm_num [backwardRat, Navier.Semantics.FreeSurfacePolynomialDenotation.forwardRat_one, Polynomial.monomial_one_one_eq_X]

/-- The endpoint density is exactly densityRat of the same actual receipt and requested
frequency. In particular the reconstructed candidate uses kappa1 and the target uses kappa_k. -/
theorem density_source_success (receipt : free_surface.CellReceipt) (m : Std.U64)
    (context : free_surface.residual.Context) (k : Navier.Semantics.FreeSurfaceModeFamily.Frequency)
    (same_mode : waveSquareRat k = (m.val : ℚ)) (positive : 0 < m.val)
    (later : Bool) (phase : Fin 2) (curvature out : Stored)
    (constructed : free_surface.residual.Context.new receipt m = ok (.Ok context))
    (actual_curvature : free_surface.residual.Context.curvature context context.chart = ok (.Ok curvature))
    (calls : DensitySourceCalls context receipt.reconstruction later phase curvature out) :
    let meaning := context_new_meaning receipt m context constructed
    rational out (sourceDensityDenominator meaning positive) = densityRat receipt.reconstruction k later phase := by
  have meaning := context_new_meaning receipt m context constructed
  have exact_density := density_normalized_success meaning positive k same_mode
    (if later then calls.native1 else calls.native0) calls.target calls.rate curvature out actual_curvature calls.density_call
  have first := endpoint_source_success receipt m context false phase calls.native0 constructed calls.native0_call
  have last := endpoint_source_success receipt m context true phase calls.native1 constructed calls.native1_call
  have native := selected_native_fraction receipt.reconstruction later phase calls.native0 calls.native1
    (natValue context.native_denominator) first last
  have target := endpoint_target_source_success receipt m context k same_mode later phase calls.target
    constructed calls.target_call
  have rate := native_rate_source_success receipt m context later phase curvature out constructed calls
  rw [native, target, rate] at exact_density
  simpa only [densityRat, backwardRat_top] using exact_density

/-- Two actual endpoint-density calls represent the full weak residual against every
vertical test, including the transverse channel. This adds no external traction authority. -/
theorem source_density_represents (receipt : free_surface.CellReceipt) (m : Std.U64)
    (context : free_surface.residual.Context) (k : Navier.Semantics.FreeSurfaceModeFamily.Frequency)
    (same_mode : waveSquareRat k = (m.val : ℚ)) (positive : 0 < m.val)
    (later : Bool) (curvature : Stored) (out : Fin 2 → Stored) (start : ℝ)
    (constructed : free_surface.residual.Context.new receipt m = ok (.Ok context))
    (actual_curvature : free_surface.residual.Context.curvature context context.chart = ok (.Ok curvature))
    (calls : ∀ phase, DensitySourceCalls context receipt.reconstruction later phase curvature (out phase)) :
    let meaning := context_new_meaning receipt m context constructed
    Navier.Semantics.FreeSurfaceResidualCompletion.RepresentsPhaseResidual
      (Navier.Semantics.FreeSurfaceSourceDual.actualPositivePoint receipt.reconstruction meaning.parameters) k
      (Navier.Semantics.FreeSurfaceModalCandidateResidual.residual receipt.reconstruction meaning.parameters k
        start (if later then start + Navier.Semantics.FreeSurfaceCellCertificate.step else start))
      (WithLp.toLp 2 (fun phase => Navier.Semantics.FreeSurfacePolynomialDenotation.toL2
        ((rational (out phase) (sourceDensityDenominator meaning positive)).map (algebraMap ℚ ℝ)))) := by
  let meaning := context_new_meaning receipt m context constructed
  have same : WithLp.toLp 2 (fun phase => Navier.Semantics.FreeSurfacePolynomialDenotation.toL2
      ((rational (out phase) (sourceDensityDenominator meaning positive)).map (algebraMap ℚ ℝ))) =
      Navier.Semantics.FreeSurfaceSourcePolynomialResidual.density receipt.reconstruction meaning.parameters k
        start (if later then start + Navier.Semantics.FreeSurfaceCellCertificate.step else start) := by
    apply PiLp.ext
    intro phase
    change Navier.Semantics.FreeSurfacePolynomialDenotation.toL2 _ =
      Navier.Semantics.FreeSurfacePolynomialDenotation.toL2 _
    rw [density_source_success receipt m context k same_mode positive later phase curvature (out phase)
      constructed actual_curvature (calls phase), densityRat_map _ meaning.parameters k later start phase]
  change Navier.Semantics.FreeSurfaceResidualCompletion.RepresentsPhaseResidual _ _ _ _
  rw [same]
  exact Navier.Semantics.FreeSurfaceSourcePolynomialResidual.represents_density _ meaning.parameters k start _

private def DensityNoFailureReply (initial curvature massPolynomial : Stored) (strain mass : Signed)
    (reply : core.result.Result Stored Refusal) : Prop :=
  match reply with
  | .Ok _ => ∀ i < 12, ¬DensityFailure initial curvature massPolynomial strain mass i
  | .Err _ => True

private theorem density_no_failure_loop_spec (initial curvature massPolynomial current : Stored) (strain mass : Signed)
    (index : Std.Usize) (bound : index.val ≤ 12)
    (prior : DensityPrefix initial curvature massPolynomial strain mass index.val current) :
    free_surface.residual.density_coefficients_loop current strain mass curvature massPolynomial index
      ⦃ reply => DensityNoFailureReply initial curvature massPolynomial strain mass reply ⦄ := by
  unfold free_surface.residual.density_coefficients_loop
  apply loop.spec_decr_nat
    (measure := fun next : Stored × Std.Usize => 12 - next.2.val)
    (inv := fun next => next.2.val ≤ 12 ∧ DensityPrefix initial curvature massPolynomial strain mass next.2.val next.1)
    (post := fun reply => DensityNoFailureReply initial curvature massPolynomial strain mass reply)
    (body := fun next => free_surface.residual.density_coefficients_loop.body strain mass curvature massPolynomial next.1 next.2)
    (x := (current, index))
  · rintro ⟨value, position⟩ ⟨position_bound, invariant⟩
    apply spec_mono (density_body_spec initial curvature massPolynomial value strain mass position position_bound invariant)
    intro reply meaning
    cases reply with
    | cont next =>
      rcases next with ⟨out, next⟩
      exact ⟨⟨meaning.1, meaning.2.1⟩, meaning.2.2⟩
    | done reply =>
      cases reply with
      | Ok out =>
        intro i inside
        have exact_i := meaning ⟨i, inside⟩
        simp only [if_pos inside] at exact_i
        exact exact_i.2.2
      | Err _ => trivial
  · exact ⟨bound, prior⟩

/-- A successful source loop has passed every ordered intermediate, even when the
final coefficient could have fit after an overflowing intermediate cancelled. -/
theorem density_coefficients_no_failure_success (initial curvature massPolynomial out : Stored) (strain mass : Signed)
    (actual : free_surface.residual.density_coefficients initial strain mass curvature massPolynomial = ok (.Ok out)) :
    ∀ i < 12, ¬DensityFailure initial curvature massPolynomial strain mass i := by
  have correct := density_no_failure_loop_spec initial curvature massPolynomial initial strain mass 0#usize
    (by decide) (density_prefix_initial initial curvature massPolynomial strain mass)
  change free_surface.residual.density_coefficients initial strain mass curvature massPolynomial
    ⦃ reply => DensityNoFailureReply initial curvature massPolynomial strain mass reply ⦄ at correct
  simpa only [actual, spec_ok, DensityNoFailureReply] using correct

/-- An overflowing ordered intermediate is a genuine source refusal, not merely a
possible error branch. The original input polynomials are borrowed unchanged. -/
theorem density_coefficients_failure_refusal (initial curvature massPolynomial : Stored) (strain mass : Signed)
    (failed : ∃ i < 12, DensityFailure initial curvature massPolynomial strain mass i) :
    free_surface.residual.density_coefficients initial strain mass curvature massPolynomial =
      ok (.Err (.ArithmeticCapacity .Density)) := by
  obtain ⟨reply, called, meaning⟩ := spec_imp_exists
    (density_coefficients_spec initial curvature massPolynomial strain mass)
  cases reply with
  | Ok out =>
    obtain ⟨i, inside, failed⟩ := failed
    exact False.elim (density_coefficients_no_failure_success initial curvature massPolynomial out strain mass called i inside failed)
  | Err error => simpa only [meaning.1] using called

end

end Navier.FreeSurface.ResidualDensity

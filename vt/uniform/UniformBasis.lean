import UniformOp

/-! Fourier monomials on the homogeneous primitive rotation space. We use
Tr Xᵢ = Xᵢ₋₁, so the first character is ζ in this convention. -/
noncomputable section
namespace VT.Uniform
open Finset MvPolynomial VT.Gap VT.Grade

variable {w N : ℕ} [NeZero w] {ζ : ℂ}

def fwdVar (ζ : ℂ) (i : Fin w) : Poly w :=
  ∑ j : Fin w, ζ ^ (j.val * i.val) • X j

def invVar (ζ : ℂ) (i : Fin w) : Poly w :=
  (w : ℂ)⁻¹ • ∑ j : Fin w, (ζ ^ (j.val * i.val))⁻¹ • X j

private theorem fwd_inv (hζ : IsPrimitiveRoot ζ w) :
    (aeval (fwdVar ζ : Fin w → Poly w)).comp (aeval (invVar ζ)) =
      AlgHom.id ℂ (Poly w) := by
  apply MvPolynomial.algHom_ext
  intro i
  have hw : (w : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne _)
  simp only [AlgHom.comp_apply, AlgHom.id_apply, aeval_X, invVar, map_sum, map_smul, fwdVar]
  simp_rw [Finset.smul_sum, smul_smul]
  rw [sum_comm]
  have he (k j : Fin w) :
      ((w : ℂ)⁻¹ * ((ζ ^ (j.val * i.val))⁻¹ * ζ ^ (k.val * j.val))) =
      (w : ℂ)⁻¹ * (ζ ^ (j.val * k.val) * (ζ ^ (j.val * i.val))⁻¹) := by
    rw [Nat.mul_comm k.val, mul_comm (ζ ^ (j.val * i.val))⁻¹]
  simp_rw [he, ← Finset.sum_smul, ← Finset.mul_sum, orth hζ]
  simp [hw]

private theorem inv_fwd (hζ : IsPrimitiveRoot ζ w) :
    (aeval (invVar ζ : Fin w → Poly w)).comp (aeval (fwdVar ζ)) =
      AlgHom.id ℂ (Poly w) := by
  apply MvPolynomial.algHom_ext
  intro i
  have hw : (w : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne _)
  simp only [AlgHom.comp_apply, AlgHom.id_apply, aeval_X, fwdVar, map_sum, map_smul, invVar]
  simp_rw [Finset.smul_sum, smul_smul]
  rw [sum_comm]
  have he (k j : Fin w) :
      ζ ^ (j.val * i.val) * ((w : ℂ)⁻¹ * (ζ ^ (k.val * j.val))⁻¹) =
      (w : ℂ)⁻¹ * (ζ ^ (j.val * i.val) * (ζ ^ (j.val * k.val))⁻¹) := by
    rw [Nat.mul_comm k.val, mul_left_comm]
  simp_rw [he, ← Finset.sum_smul, ← Finset.mul_sum, orth hζ]
  simp [hw]

/-- Change a monomial in mode coordinates into the corresponding product
of linear Fourier forms. -/
def fourierEquiv (hζ : IsPrimitiveRoot ζ w) : Poly w ≃ₐ[ℂ] Poly w :=
  AlgEquiv.ofAlgHom (aeval (fwdVar ζ)) (aeval (invVar ζ)) (fwd_inv hζ) (inv_fwd hζ)

@[simp] theorem fourierEquiv_X (hζ : IsPrimitiveRoot ζ w) (i : Fin w) :
    fourierEquiv hζ (X i) = ∑ j : Fin w, ζ ^ (j.val * i.val) • X j :=
  aeval_X (fwdVar ζ) i

@[simp] theorem fourierEquiv_symm_X (hζ : IsPrimitiveRoot ζ w) (i : Fin w) :
    (fourierEquiv hζ).symm (X i) = (w : ℂ)⁻¹ • ∑ j : Fin w, (ζ ^ (j.val * i.val))⁻¹ • X j :=
  aeval_X (invVar ζ) i

/-- The finite set of occupation vectors of total N and index 1 mod w. -/
def Modes (w N : ℕ) :=
  {a : Fin w →₀ ℕ // Finsupp.degree a = N ∧ idx a ≡ 1 [MOD w]}

instance : Fintype (Modes w N) :=
  (Set.Finite.subset (Finsupp.finite_of_degree_le (σ := Fin w) N)
    (t := {a : Fin w →₀ ℕ | Finsupp.degree a = N ∧ idx a ≡ 1 [MOD w]})
    (fun _ h => h.1.le)).fintype

def yMode (hζ : IsPrimitiveRoot ζ w) (a : Modes w N) : Poly w :=
  fourierEquiv hζ (monomial a.val 1)

def yCoeff (hζ : IsPrimitiveRoot ζ w) (a : Modes w N) : Poly w →ₗ[ℂ] ℂ where
  toFun f := coeff a.val ((fourierEquiv hζ).symm f)
  map_add' f g := by simp
  map_smul' c f := by simp [coeff_smul]

@[simp] theorem yCoeff_apply (hζ : IsPrimitiveRoot ζ w) (a : Modes w N) (f : Poly w) :
    yCoeff hζ a f = coeff a.val ((fourierEquiv hζ).symm f) := rfl

omit [NeZero w] in
private theorem homogeneous_smul (c : ℂ) {f : Poly w} (h : f.IsHomogeneous N) :
    (c • f).IsHomogeneous N :=
  (mem_homogeneousSubmodule N _).mp
    ((homogeneousSubmodule _ ℂ N).smul_mem c ((mem_homogeneousSubmodule N _).mpr h))

theorem fourier_homogeneous (hζ : IsPrimitiveRoot ζ w) {f : Poly w} (h : f.IsHomogeneous N) :
    (fourierEquiv hζ f).IsHomogeneous N := by
  have he : ∀ i : Fin w, (fwdVar ζ i).IsHomogeneous 1 :=
    fun i => IsHomogeneous.sum _ _ _ fun j _ => homogeneous_smul _ (isHomogeneous_X ℂ j)
  change (aeval (fwdVar ζ) f).IsHomogeneous N
  simpa only [one_mul] using h.aeval _ he

theorem inv_fourier_homogeneous (hζ : IsPrimitiveRoot ζ w) {f : Poly w} (h : f.IsHomogeneous N) :
    ((fourierEquiv hζ).symm f).IsHomogeneous N := by
  have he : ∀ i : Fin w, (invVar ζ i).IsHomogeneous 1 :=
    fun i => homogeneous_smul _ (IsHomogeneous.sum _ _ _ fun j _ =>
      homogeneous_smul _ (isHomogeneous_X ℂ j))
  change (aeval (invVar ζ) f).IsHomogeneous N
  simpa only [one_mul] using h.aeval _ he

theorem Tr_fourier_X (hζ : IsPrimitiveRoot ζ w) (i : Fin w) :
    Tr (fourierEquiv hζ (X i)) = ζ ^ i.val • fourierEquiv hζ (X i) := by
  simp only [fourierEquiv_X, Tr, map_sum, map_smul, rename_X]
  rw [← Equiv.sum_comp (Equiv.addRight (1 : Fin w))
        (fun j : Fin w => ζ ^ (j.val * i.val) • (X (j - 1) : Poly w)), Finset.smul_sum]
  apply sum_congr rfl
  intro j _
  change ζ ^ ((j + 1).val * i.val) • (X (j + 1 - 1) : Poly w) = _
  have hj : (j + 1).val ≡ j.val + 1 [MOD w] := by
    rw [Fin.val_add, Fin.val_one']
    exact (Nat.mod_modEq _ _).trans ((Nat.mod_modEq 1 w).add_left _)
  rw [add_sub_cancel_right, pow_congr hζ.pow_eq_one (hj.mul_right i.val), add_mul, one_mul,
      pow_add, smul_smul, mul_comm]

/-- Rotation is diagonal on all Fourier monomials, before any restriction
to a specified degree or character. -/
theorem Tr_fourier_monomial (hζ : IsPrimitiveRoot ζ w) (a : Fin w →₀ ℕ) (c : ℂ) :
    Tr (fourierEquiv hζ (monomial a c)) = ζ ^ idx a • fourierEquiv hζ (monomial a c) := by
  rw [monomial_eq, Finsupp.prod_pow]
  have hc : Tr (fourierEquiv hζ (C c)) = fourierEquiv hζ (C c) := by
    change Tr (fourierEquiv hζ (algebraMap ℂ (Poly w) c)) = _
    rw [AlgEquiv.commutes, AlgHom.commutes]
    exact ((fourierEquiv hζ).commutes c).symm
  simp only [map_mul, map_prod, map_pow, hc, Tr_fourier_X, smul_pow, Finset.prod_smul]
  have he : ∏ i : Fin w, (ζ ^ i.val) ^ a i = ζ ^ idx a := by
    simp_rw [← pow_mul, Nat.mul_comm _ (a _), Finset.prod_pow_eq_pow_sum]
    rfl
  rw [he, mul_smul_comm]

theorem yMode_inV (hζ : IsPrimitiveRoot ζ w) (a : Modes w N) : InV N ζ (yMode hζ a) := by
  refine ⟨fourier_homogeneous hζ (isHomogeneous_monomial 1 a.property.1), ?_⟩
  rw [yMode, Tr_fourier_monomial, pow_congr hζ.pow_eq_one a.property.2, pow_one]

theorem yMode_independent (hζ : IsPrimitiveRoot ζ w) (N : ℕ) :
    LinearIndependent ℂ (yMode (N := N) hζ) := by
  classical
  apply Fintype.linearIndependent_iff.mpr
  intro c hc a
  have he (b : Modes w N) : yCoeff hζ a (yMode hζ b) = if b = a then 1 else 0 := by
    rw [yCoeff_apply, yMode, AlgEquiv.symm_apply_apply, coeff_monomial]
    simp only [Subtype.val_inj]
    by_cases hh : b = a <;> simp [hh]
    exact hh
  have h := congrArg (yCoeff hζ a) hc
  simpa only [map_sum, map_smul, map_zero, he, smul_eq_mul, mul_ite, mul_one, mul_zero,
    sum_ite_eq', mem_univ, if_true] using h

theorem coeff_rotate (hζ : IsPrimitiveRoot ζ w) (g : Poly w) (a : Fin w →₀ ℕ) (ha : a ∈ g.support) :
    coeff a ((fourierEquiv hζ).symm (Tr (fourierEquiv hζ g))) = ζ ^ idx a * coeff a g := by
  conv_lhs => rw [g.as_sum]
  simp only [map_sum, Tr_fourier_monomial, map_smul, AlgEquiv.symm_apply_apply, coeff_sum,
    coeff_smul, smul_eq_mul, coeff_monomial]
  simp [mul_ite, ha]

theorem inv_fourier_modes (hζ : IsPrimitiveRoot ζ w) {f : Poly w} (hf : InV N ζ f)
    {a : Fin w →₀ ℕ} (ha : a ∈ ((fourierEquiv hζ).symm f).support) :
    Finsupp.degree a = N ∧ idx a ≡ 1 [MOD w] := by
  have hc := mem_support_iff.mp ha
  constructor
  · rw [Finsupp.degree_eq_weight_one]
    exact inv_fourier_homogeneous hζ hf.1 hc
  have hr := coeff_rotate hζ _ a ha
  rw [AlgEquiv.apply_symm_apply, hf.2, map_smul, coeff_smul, smul_eq_mul] at hr
  have he := mul_right_cancel₀ hc hr
  apply hζ.pow_inj (Nat.mod_lt _ (Nat.pos_of_neZero w)) (Nat.mod_lt 1 (Nat.pos_of_neZero w))
  rw [pow_mod_eq hζ.pow_eq_one, pow_mod_eq hζ.pow_eq_one, pow_one, ← he]

theorem yMode_spans (hζ : IsPrimitiveRoot ζ w) {f : Poly w} (hf : InV N ζ f) :
    f ∈ Submodule.span ℂ (Set.range (yMode (N := N) hζ)) := by
  let g := (fourierEquiv hζ).symm f
  have he : f = fourierEquiv hζ (∑ a ∈ g.support, monomial a (coeff a g)) := by
    rw [← g.as_sum]
    exact (AlgEquiv.apply_symm_apply _ _).symm
  rw [he, map_sum]
  refine Submodule.sum_mem _ fun a ha => ?_
  let b : Modes w N := ⟨a,inv_fourier_modes hζ hf ha⟩
  have hb : fourierEquiv hζ (monomial a (coeff a g)) = coeff a g • yMode hζ b := by
    change _ = coeff a g • fourierEquiv hζ (monomial a 1)
    rw [← map_smul, MvPolynomial.smul_eq_C_mul, C_mul_monomial, mul_one]
  rw [hb]
  exact Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_range_self b))

instance : DecidableEq (Modes w N) := Classical.decEq _

def yEntries (hζ : IsPrimitiveRoot ζ w) (N : ℕ) (Γ : GapOp w) :
    Matrix (Modes w N) (Modes w N) ℂ :=
  gapEntries (yMode hζ) (yCoeff hζ) Γ

theorem yEntries_apply (hζ : IsPrimitiveRoot ζ w) (Γ : GapOp w) (a b : Modes w N) :
    yEntries hζ N Γ a b =
      coeff a.val ((fourierEquiv hζ).symm (Γ (fourierEquiv hζ (monomial b.val 1)))) := rfl

/-- An invertible mode submatrix is already enough. No vanishing of
output coefficients outside this submatrix is required. -/
theorem inj_of_det (hζ : IsPrimitiveRoot ζ w) (Γ : GapOp w)
    (hdet : (yEntries hζ N Γ).det ≠ 0) {f : Poly w}
    (hf : InV N ζ f) (he : Γ f = 0) : f = 0 := by
  obtain ⟨c,rfl⟩ := (Submodule.mem_span_range_iff_exists_fun ℂ).mp (yMode_spans hζ hf)
  have hunit : IsUnit (yEntries hζ N Γ) :=
    (Matrix.isUnit_iff_isUnit_det _).mpr (isUnit_iff_ne_zero.mpr hdet)
  have hc : c = 0 := by
    apply Matrix.mulVec_injective_of_isUnit hunit
    rw [Matrix.mulVec_zero]
    ext a
    change ∑ b, yCoeff hζ a (Γ (yMode hζ b)) * c b = 0
    have hi := congrArg (yCoeff hζ a) he
    simp only [map_sum, map_smul, smul_eq_mul, map_zero] at hi
    simpa only [mul_comm] using hi
  simp [hc]

/-- The input to the orbit Hall argument, given a family of orders
separating all the modes and no low-order exchanges. -/
theorem exists_good_of_cover (hζ : IsPrimitiveRoot ζ w)
    (k : Modes w N → ℕ) (S : ℕ → Set (GapOp w))
    (hs : ∀ h, ∀ Γ ∈ S h, MoveSupported Γ ∧ ∀ f, Γ (Tr f) = Tr (Γ f))
    (hw : ∀ a, ∃ h, 1 ≤ h ∧ h ≤ k a ∧ ∃ Γ ∈ S h, yEntries hζ N Γ a a ≠ 0)
    (hoff : ∀ a b, a ≠ b → ∀ h, 1 ≤ h → h ≤ min (k a) (k b) →
      ∀ Γ ∈ S h, yEntries hζ N Γ a b = 0) :
    ∃ Γ : GapOp w, MoveSupported Γ ∧ (∀ f, Γ (Tr f) = Tr (Γ f)) ∧
      ∀ f, InV N ζ f → Γ f = 0 → f = 0 :=
  exists_inj_of_cover N ζ (yMode hζ) (yCoeff hζ) (fun _ => yMode_spans hζ) k S hs hw hoff

end VT.Uniform

#print axioms VT.Uniform.fourierEquiv
#print axioms VT.Uniform.yMode_spans
#print axioms VT.Uniform.yMode_independent
#print axioms VT.Uniform.yMode_inV
#print axioms VT.Uniform.inj_of_det
#print axioms VT.Uniform.exists_good_of_cover

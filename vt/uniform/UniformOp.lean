import UniformLevels

/-! A combination of move-supported, rotation-equivariant operators that
is injective on the primitive space. Only spanning of that space and
specific coefficients of the component operators are needed. -/

noncomputable section
namespace VT.Uniform
open Finset VT.Gap MvPolynomial

variable {w : ℕ} [NeZero w] {ι : Type*}

abbrev GapOp (w : ℕ) := Poly w →ₗ[ℂ] Poly w

/-- Move support and rotation equivariance are linear conditions. -/
def gapOps (w : ℕ) [NeZero w] : Submodule ℂ (GapOp w) where
  carrier := {Γ | MoveSupported Γ ∧ ∀ f, Γ (Tr f) = Tr (Γ f)}
  zero_mem' := by
    constructor
    · intro g h hh
      simp at hh
    · simp
  add_mem' := by
    rintro Γ Δ ⟨hΓ,hΓ'⟩ ⟨hΔ,hΔ'⟩
    constructor
    · intro g h hh
      by_cases hh' : h ∈ (Γ (monomial g 1)).support
      · exact hΓ g h hh'
      apply hΔ g h
      rw [mem_support_iff] at hh' ⊢
      rw [mem_support_iff, LinearMap.add_apply, coeff_add, not_ne_iff.mp hh', zero_add] at hh
      exact hh
    · intro f
      simp only [LinearMap.add_apply, hΓ', hΔ', map_add]
  smul_mem' := by
    rintro c Γ ⟨hΓ,hΓ'⟩
    constructor
    · intro g h hh
      apply hΓ g h
      rw [mem_support_iff] at hh ⊢
      rw [LinearMap.smul_apply, coeff_smul, smul_eq_mul] at hh
      exact right_ne_zero_of_mul hh
    · intro f
      simp only [LinearMap.smul_apply, hΓ', map_smul]

/-- Operator entries against a spanning family and a family of functionals. -/
def gapEntries (y : ι → Poly w) (p : ι → Poly w →ₗ[ℂ] ℂ) :
    GapOp w →ₗ[ℂ] Matrix ι ι ℂ where
  toFun Γ := Matrix.of (fun i j => p i (Γ (y j)))
  map_add' Γ Δ := by ext i j; simp
  map_smul' c Γ := by ext i j; simp

/-- Discharge the analytic part of the box argument without assuming that
the operators are simultaneously diagonalizable. -/
theorem exists_inj_of_cover [Fintype ι] (N : ℕ) (ζ : ℂ)
    (y : ι → Poly w) (p : ι → Poly w →ₗ[ℂ] ℂ)
    (hy : ∀ f, InV N ζ f → f ∈ Submodule.span ℂ (Set.range y))
    (k : ι → ℕ) (S : ℕ → Set (GapOp w))
    (hs : ∀ h, ∀ Γ ∈ S h, MoveSupported Γ ∧ ∀ f, Γ (Tr f) = Tr (Γ f))
    (hw : ∀ i, ∃ h, 1 ≤ h ∧ h ≤ k i ∧ ∃ Γ ∈ S h, p i (Γ (y i)) ≠ 0)
    (hoff : ∀ i j, i ≠ j → ∀ h, 1 ≤ h → h ≤ min (k i) (k j) →
      ∀ Γ ∈ S h, p i (Γ (y j)) = 0) :
    ∃ Γ : GapOp w, MoveSupported Γ ∧ (∀ f, Γ (Tr f) = Tr (Γ f)) ∧
      ∀ f, InV N ζ f → Γ f = 0 → f = 0 := by
  classical
  let E := gapEntries y p
  let U (h : ℕ) := E '' (S h)
  have ww (i : ι) : ∃ h, 1 ≤ h ∧ h ≤ k i ∧ ∃ A ∈ U h, A i i ≠ 0 := by
    obtain ⟨h,ha,hb,Γ,hΓ,hΓ'⟩ := hw i
    exact ⟨h,ha,hb,E Γ,⟨Γ,hΓ,rfl⟩,hΓ'⟩
  have off (i j : ι) (hne : i ≠ j) (h : ℕ) (ha : 1 ≤ h) (hb : h ≤ min (k i) (k j)) :
      ∀ A ∈ U h, A i j = 0 := by
    rintro _ ⟨Γ,hΓ,rfl⟩
    exact hoff i j hne h ha hb Γ hΓ
  obtain ⟨M,hM,hdet⟩ := cover_nonsingular k U ww off
  have hsub : Submodule.span ℂ (⋃ h, U h) ≤ (gapOps w).map E := by
    apply Submodule.span_le.mpr
    intro A hA
    obtain ⟨h,Γ,hΓ,rfl⟩ := Set.mem_iUnion.mp hA
    exact Submodule.mem_map.mpr ⟨Γ,hs h Γ hΓ,rfl⟩
  obtain ⟨Γ,hΓ,rfl⟩ := Submodule.mem_map.mp (hsub hM)
  refine ⟨Γ,hΓ.1,hΓ.2,?_⟩
  intro f hf he
  obtain ⟨c,rfl⟩ := (Submodule.mem_span_range_iff_exists_fun ℂ).mp (hy f hf)
  have hunit : IsUnit (E Γ) := (Matrix.isUnit_iff_isUnit_det _).mpr (isUnit_iff_ne_zero.mpr hdet)
  have hc : c = 0 := by
    apply Matrix.mulVec_injective_of_isUnit hunit
    rw [Matrix.mulVec_zero]
    ext i
    change ∑ j, p i (Γ (y j)) * c j = 0
    have hi := congrArg (p i) he
    simp only [map_sum, map_smul, smul_eq_mul, map_zero] at hi
    simpa only [mul_comm] using hi
  simp [hc]

end VT.Uniform

#print axioms VT.Uniform.exists_inj_of_cover

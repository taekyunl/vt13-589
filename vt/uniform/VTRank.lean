import Mathlib

/-! Two facts from linear algebra used for the rank bound (Lemma 7.9 and
Proposition 7.11 of the paper, in the form needed here).

* `exists_good_tau`: if A is diagonal with zero diagonal entries exactly on
  a set Z of indices, and B restricted to Z × Z is diagonal with nonzero
  diagonal, then det (A + τ B) ≠ 0 for some τ.
* `exists_generic`: finitely many nonzero linear forms have a common
  nonzero point. -/
noncomputable section
namespace VT.Comp
open Polynomial Matrix Finset

theorem det_ne_zero_of_inj {ι : Type*} [Fintype ι] [DecidableEq ι] (N : Matrix ι ι ℂ)
    (h : ∀ v : ι → ℂ, N *ᵥ v = 0 → v = 0) : N.det ≠ 0 := by
  intro h0
  obtain ⟨v, hv, hNv⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr h0
  exact hv (h v hNv)

theorem exists_good_tau {ι : Type*} [Fintype ι] [DecidableEq ι] (A B : Matrix ι ι ℂ)
    (Z : ι → Prop) [DecidablePred Z]
    (hA : ∀ i j, i ≠ j → A i j = 0) (hAn : ∀ i, ¬ Z i → A i i ≠ 0) (hAz : ∀ i, Z i → A i i = 0)
    (hB : ∀ i j, Z i → Z j → i ≠ j → B i j = 0) (hBd : ∀ i, Z i → B i i ≠ 0) :
    ∃ τ : ℂ, (A + τ • B).det ≠ 0 := by
  let P : Matrix ι ι ℂ[X] := Matrix.of fun i j =>
    if Z i then C (B i j) else C (A i j) + X * C (B i j)
  -- the value at 0 is nonsingular
  let N0 : Matrix ι ι ℂ := Matrix.of fun i j => if Z i then B i j else A i j
  have hN0 : N0.det ≠ 0 := by
    apply det_ne_zero_of_inj
    intro v hv
    have hrow : ∀ i, ∑ j, N0 i j * v j = 0 := fun i => by
      have := congrFun hv i
      simpa [Matrix.mulVec, dotProduct] using this
    have hout : ∀ i, ¬ Z i → v i = 0 := by
      intro i hi
      have h := hrow i
      rw [sum_eq_single i] at h
      · simp only [N0, Matrix.of_apply, if_neg hi] at h
        exact (mul_eq_zero.mp h).resolve_left (hAn i hi)
      · intro j _ hj
        simp [N0, hi, hA i j (Ne.symm hj)]
      · simp
    funext i
    by_cases hi : Z i
    · have h := hrow i
      rw [sum_eq_single i] at h
      · simp only [N0, Matrix.of_apply, if_pos hi] at h
        exact (mul_eq_zero.mp h).resolve_left (hBd i hi)
      · intro j _ hj
        simp only [N0, Matrix.of_apply, if_pos hi]
        by_cases hz : Z j
        · rw [hB i j hi hz (Ne.symm hj), zero_mul]
        · rw [hout j hz, mul_zero]
      · simp
    · exact hout i hi
  have hP0 : (P.det).eval 0 = N0.det := by
    rw [← Polynomial.coe_evalRingHom, RingHom.map_det]
    congr 1
    ext i j
    simp only [P, N0, RingHom.mapMatrix_apply, Matrix.map_apply, Matrix.of_apply,
      Polynomial.coe_evalRingHom]
    split_ifs <;> simp
  have hPne : X * P.det ≠ 0 := by
    refine mul_ne_zero X_ne_zero ?_
    intro h
    rw [h, eval_zero] at hP0
    exact hN0 hP0.symm
  obtain ⟨τ, hτ⟩ : ∃ τ : ℂ, (X * P.det).eval τ ≠ 0 := by
    by_contra hall
    push Not at hall
    exact hPne (Polynomial.funext fun τ => by simpa using hall τ)
  rw [eval_mul, eval_X] at hτ
  have hτ0 : τ ≠ 0 := left_ne_zero_of_mul hτ
  have hPτ : (P.det).eval τ ≠ 0 := right_ne_zero_of_mul hτ
  refine ⟨τ, ?_⟩
  have hfac : A + τ • B = Matrix.diagonal (fun i => if Z i then τ else 1) *
      (P.map (Polynomial.eval τ)) := by
    ext i j
    simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, Matrix.diagonal_mul,
      Matrix.map_apply, P, Matrix.of_apply]
    by_cases hi : Z i
    · have hAij : A i j = 0 := by
        by_cases hij : i = j
        · subst hij; exact hAz i hi
        · exact hA i j hij
      simp [hi, hAij]
    · rw [if_neg hi, if_neg hi, one_mul, eval_add, eval_mul, eval_X, eval_C, eval_C]
  have hmap : (P.map (Polynomial.eval τ)).det = (P.det).eval τ := by
    rw [← Polynomial.coe_evalRingHom, RingHom.map_det]
    rfl
  rw [hfac, Matrix.det_mul, Matrix.det_diagonal, hmap]
  refine mul_ne_zero ?_ hPτ
  rw [prod_ne_zero_iff]
  intro i _
  split_ifs
  · exact hτ0
  · exact one_ne_zero

theorem exists_generic {ι κ : Type*} [Fintype ι] [Fintype κ] (c : ι → κ → ℂ)
    (h : ∀ i, ∃ k, c i k ≠ 0) : ∃ l : κ → ℂ, ∀ i, ∑ k, l k * c i k ≠ 0 := by
  classical
  let e := Fintype.equivFin κ
  let Pi : ι → ℂ[X] := fun i => ∑ k, C (c i k) * X ^ (e k).val
  have hcoeff : ∀ i k, (Pi i).coeff (e k).val = c i k := by
    intro i k
    simp only [Pi, finsetSum_coeff, coeff_C_mul_X_pow]
    rw [sum_eq_single k]
    · simp
    · intro k' _ hk'
      rw [if_neg]
      intro hv
      exact hk' (e.injective (Fin.ext hv.symm))
    · simp
  have hne : ∀ i, Pi i ≠ 0 := by
    intro i h0
    obtain ⟨k, hk⟩ := h i
    have := hcoeff i k
    rw [h0, coeff_zero] at this
    exact hk this.symm
  have hQ : ∏ i, Pi i ≠ 0 := prod_ne_zero_iff.mpr fun i _ => hne i
  obtain ⟨s, hs⟩ : ∃ s : ℂ, (∏ i, Pi i).eval s ≠ 0 := by
    by_contra hall
    push Not at hall
    exact hQ (Polynomial.funext fun s => by simpa using hall s)
  refine ⟨fun k => s ^ (e k).val, fun i => ?_⟩
  rw [eval_prod, prod_ne_zero_iff] at hs
  have := hs i (mem_univ i)
  have he : (Pi i).eval s = ∑ k, s ^ (e k).val * c i k := by
    simp only [Pi, eval_finsetSum, eval_mul, eval_C, eval_pow, eval_X]
    exact sum_congr rfl fun k _ => mul_comm _ _
  rwa [he] at this

end VT.Comp

#print axioms VT.Comp.exists_good_tau
#print axioms VT.Comp.exists_generic

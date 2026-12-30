import UniformBasis
import UniformPhase
noncomputable section
namespace VT.Uniform
open MvPolynomial Finset VT.Gap
open scoped Fin.CommRing
variable {w k d : ℕ} [NeZero w] {ζ : ℂ}

theorem chain (hζ : IsPrimitiveRoot ζ w) (s : Fin w) (f : Poly w) :
    pderiv s (fourierEquiv hζ f) =
      ∑ j : Fin w, ζ ^ (s.val * j.val) • fourierEquiv hζ (pderiv j f) := by
  have hX (i : Fin w) : pderiv s (fourierEquiv hζ (X i)) = ζ ^ (s.val * i.val) • (1 : Poly w) := by
    rw [fourierEquiv_X,map_sum,sum_eq_single s]
    · simp
    · intro j _ hj
      simp [pderiv_X_of_ne hj]
    · simp
  induction f using MvPolynomial.induction_on with
  | C c =>
    rw [show fourierEquiv hζ (C c) = C c from (fourierEquiv hζ).commutes c]
    simp
  | add f g hf hg => simp only [map_add,hf,hg,smul_add,sum_add_distrib]
  | mul_X f i ih =>
    rw [map_mul,pderiv_mul,ih,hX,sum_mul]
    simp only [pderiv_mul,map_add,map_mul,smul_add,sum_add_distrib,smul_mul_assoc]
    congr 1
    rw [sum_eq_single i]
    · simp
    · intro j _ hj
      simp [pderiv_X_of_ne (Ne.symm hj)]
    · simp

def tw (ζ : ℂ) (p q u v : Word w k) : ℂ :=
  (w : ℂ)⁻¹ ^ k * ch ζ (∑ i, (q i * v i - p i * u i))

theorem tw_succ (hζ : IsPrimitiveRoot ζ w) (p q u v : Word w (d+1)) :
    tw ζ p q u v = (w : ℂ)⁻¹ * (ζ ^ ((u 0).val * (p 0).val))⁻¹ *
      ζ ^ ((q 0).val * (v 0).val) *
      tw ζ (p ∘ Fin.succ) (q ∘ Fin.succ) (u ∘ Fin.succ) (v ∘ Fin.succ) := by
  unfold tw
  rw [Fin.sum_univ_succ,ch_add hζ,ch_sub hζ,ch_mul hζ,ch_mul hζ,Nat.mul_comm (p 0).val,pow_succ]
  simp only [Function.comp_apply]
  ring

omit [NeZero w] in
theorem sum_words {M : Type} [AddCommMonoid M] (f : Word w (d+1) → M) :
    ∑ u, f u = ∑ i, ∑ u : Word w d, f (Fin.cons i u) := by
  rw [← Equiv.sum_comp (Fin.consEquiv (fun _ : Fin (d+1) => Fin w)) f,Fintype.sum_prod_type]
  rfl

theorem conjugate_body (hζ : IsPrimitiveRoot ζ w) (p q : Word w k) (f : Poly w) :
    (fourierEquiv hζ).symm (body p q (fourierEquiv hζ f)) =
      ∑ u : Word w k, ∑ v : Word w k, tw ζ p q u v • body u v f := by
  induction k generalizing f with
  | zero =>
    simp [body,tw,ch]
  | succ k ih =>
    rw [body_succ,map_mul,fourierEquiv_symm_X,chain hζ,map_sum,map_sum]
    simp only [map_smul,ih,Finset.smul_sum,smul_mul_assoc, Finset.sum_mul, Finset.mul_sum,
      mul_smul_comm, smul_smul]
    have perms {A B C D : Type} [Fintype A] [Fintype B] [Fintype C] [Fintype D]
        (f : A → B → C → D → Poly w) :
        ∑ j, ∑ u, ∑ v, ∑ i, f j u v i = ∑ i, ∑ u, ∑ j, ∑ v, f j u v i := by
      simp_rw [show ∀ j u, ∑ v, ∑ i, f j u v i = ∑ i, ∑ v, f j u v i from fun _ _ => sum_comm]
      rw [sum_comm]
      simp_rw [show ∀ u, ∑ j, ∑ i, ∑ v, f j u v i = ∑ i, ∑ j, ∑ v, f j u v i from fun _ => sum_comm]
      rw [sum_comm]
    rw [perms,sum_words]
    refine sum_congr rfl fun i _ => ?_
    refine sum_congr rfl fun u _ => ?_
    rw [sum_words]
    refine sum_congr rfl fun j _ => ?_
    refine sum_congr rfl fun v _ => ?_
    rw [tw_succ hζ,body_succ]
    simp only [Fin.cons_zero,Function.comp_def,Fin.cons_succ]
    congr 1
    ring

theorem coeff_body (hζ : IsPrimitiveRoot ζ w) (p q : Word w k) (a b : ExpVec w) :
    coeff b ((fourierEquiv hζ).symm (body p q (fourierEquiv hζ (monomial a 1)))) =
      ∑ u : Word w k, ∑ v : Word w k, tw ζ p q u v * entry a b u v := by
  simp only [conjugate_body hζ,coeff_sum,coeff_smul,smul_eq_mul,entry]


theorem hist_eq_sum {u v : Word w k} (hb : hist u = hist v) :
    ∑ i, u i = ∑ i, v i := by
  let T (a : ExpVec w) : Fin w := ∑ j, (a j : Fin w) * j
  have h (u : Word w k) : T (hist u) = ∑ i, u i := by
    simp only [T,hist,Finsupp.finsetSum_apply,Nat.cast_sum,Finset.sum_mul]
    rw [sum_comm]
    refine sum_congr rfl fun i _ => ?_
    rw [sum_eq_single (u i)]
    · simp
    · intro j _ hj
      simp [Ne.symm hj]
    · simp
  exact (h u).symm.trans ((congrArg T hb).trans (h v))

theorem phase_marked (s : Fin w) (x : Word w d) (u v : Word w (d+1)) (hb : hist u = hist v) :
    ∑ i, (marked s (s+1) x i * v i - marked s s x i * u i) = phase x u v := by
  have h := hist_eq_sum hb
  rw [Fin.sum_univ_succ, Fin.sum_univ_succ v] at h
  rw [Fin.sum_univ_succ]
  simp only [marked, Fin.cons_zero, Fin.cons_succ, phase]
  have e (i : Fin d) : (s+x i)*v i.succ - (s+x i)*u i.succ =
      (s*v i.succ - s*u i.succ) + x i * (v i.succ - u i.succ) := by ring
  simp_rw [e]
  rw [sum_add_distrib, sum_sub_distrib, ← mul_sum, ← mul_sum]
  linear_combination -s * h

variable {N : ℕ}

theorem family_entry (hζ : IsPrimitiveRoot ζ w) (a b : Modes w N) (x : Word w d) :
    yEntries hζ N (family x) b a =
    ∑ s : Fin w, ∑ u : Word w (d+1), ∑ v : Word w (d+1),
     tw ζ (marked s s x) (marked s (s+1) x) u v * entry a.val b.val u v := by
  change coeff b.val ((fourierEquiv hζ).symm ((family x)
    (fourierEquiv hζ (monomial a.val 1)))) = _
  simp only [family,LinearMap.sum_apply,map_sum,coeff_sum,coeff_body hζ]

theorem family_diag (hζ : IsPrimitiveRoot ζ w) (a : Modes w N) (x : Word w d) :
    yEntries hζ N (family x) a a = (w : ℂ) * ((w : ℂ)⁻¹ ^ (d+1) * diagTerm ζ a.val x) := by
  rw [family_entry]
  have e (s : Fin w) : ∑ u : Word w (d+1), ∑ v : Word w (d+1),
      tw ζ (marked s s x) (marked s (s+1) x) u v * entry a.val a.val u v =
      (w : ℂ)⁻¹ ^ (d+1) * diagTerm ζ a.val x := by
    rw [diagTerm, mul_sum]
    refine sum_congr rfl fun u _ => ?_
    rw [mul_sum]
    refine sum_congr rfl fun v _ => ?_
    by_cases hz : entry a.val a.val u v = 0
    · simp [hz]
    rw [tw, phase_marked _ _ _ _ (add_left_cancel (entry_balanced _ _ _ _ hz)), mul_assoc]
  simp_rw [e]
  simp

end VT.Uniform
#print axioms VT.Uniform.family_diag


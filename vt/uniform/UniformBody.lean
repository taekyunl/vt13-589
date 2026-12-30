import UniformOp
/-! A normally ordered operator given by the two lists of indices.
On injective derivative lists no falling-factorial correction is needed. -/
noncomputable section
namespace VT.Uniform
open MvPolynomial Finset VT.Gap
variable {w k d : ℕ}
abbrev Word (w k : ℕ) := Fin k → Fin w
abbrev ExpVec (w : ℕ) := Fin w →₀ ℕ

def hist (v : Word w k) : ExpVec w := ∑ i, Finsupp.single (v i) 1

def body : {k : ℕ} → Word w k → Word w k → GapOp w
  | 0, _, _ => LinearMap.id
  | k+1, u, v =>
    (LinearMap.mulLeft ℂ (X (u 0))).comp
      ((body (k := k) (u ∘ Fin.succ) (v ∘ Fin.succ)).comp (pderiv (v 0)).toLinearMap)

theorem body_succ (u v : Word w (d+1)) (f : Poly w) :
    body u v f = X (u 0) * body (u ∘ Fin.succ) (v ∘ Fin.succ) (pderiv (v 0) f) := by
  rfl

def entry (a b : ExpVec w) (u v : Word w k) : ℂ :=
  coeff b (body u v (monomial a 1))

theorem entry_succ (a b : ExpVec w) (u v : Word w (d+1)) :
    entry a b u v = if b (u 0) ≠ 0 then (a (v 0) : ℂ) *
      entry (a - Finsupp.single (v 0) 1) (b - Finsupp.single (u 0) 1)
        (u ∘ Fin.succ) (v ∘ Fin.succ) else 0 := by
  unfold entry
  rw [body_succ, pderiv_monomial, one_mul, coeff_X_mul']
  simp only [Finsupp.mem_support_iff]
  have h (m : ExpVec w) (c : ℂ) : monomial m c = c • monomial m (1:ℂ) := by
    rw [← map_smul, smul_eq_mul, mul_one]
  rw [h _ (a (v 0) : ℂ), map_smul, coeff_smul, smul_eq_mul]

theorem hist_succ (u : Word w (d+1)) :
    hist u = Finsupp.single (u 0) 1 + hist (u ∘ Fin.succ) := Fin.sum_univ_succ _

theorem entry_balanced (a b : ExpVec w) (u v : Word w k) (h : entry a b u v ≠ 0) :
    a + hist u = b + hist v := by
  induction k generalizing a b with
  | zero =>
    simp [entry, body, coeff_monomial] at h
    simp [h,hist]
  | succ k ih =>
    rw [entry_succ] at h
    split at h
    next hb =>
      have ha : a (v 0) ≠ 0 := by exact_mod_cast left_ne_zero_of_mul h
      have he := ih _ _ _ _ (right_ne_zero_of_mul h)
      rw [hist_succ, hist_succ v]
      calc
        _ = ((a - Finsupp.single (v 0) 1) + hist (u ∘ Fin.succ)) +
            (Finsupp.single (v 0) 1 + Finsupp.single (u 0) 1) := by
          conv => lhs; lhs; rw [← Finsupp.sub_add_single_one_cancel ha]
          ac_rfl
        _ = _ := by
          rw [he]
          conv => rhs; lhs; rw [← Finsupp.sub_add_single_one_cancel hb]
          ac_rfl
    next => contradiction

theorem entry_inj (a b : ExpVec w) (u v : Word w k) (hv : Function.Injective v)
    (he : a + hist u = b + hist v) :
    entry a b u v = ∏ i, (a (v i) : ℂ) := by
  induction k generalizing a b with
  | zero =>
    simp [hist] at he
    simp [entry,body,he]
  | succ k ih =>
    by_cases hb : b (u 0) = 0
    · rw [entry_succ, if_neg (by simp [hb])]
      have h := DFunLike.congr_fun he (u 0)
      rw [Finsupp.add_apply, Finsupp.add_apply, hb, hist_succ u, Finsupp.add_apply,
        Finsupp.single_eq_same] at h
      by_cases hu : ∃ i, v i = u 0
      · obtain ⟨i,hi⟩ := hu
        have hv' : hist v (u 0) = 1 := by
          simp [hist, Finsupp.finsetSum_apply, ← hi, Finsupp.single_apply,hv.eq_iff]
        have hz : a (v i) = 0 := by rw [hi]; omega
        exact (prod_eq_zero (mem_univ i) (by simp [hz])).symm
      · push Not at hu
        have hv' : hist v (u 0) = 0 := by simp [hist,Finsupp.finsetSum_apply,hu]
        omega
    rw [entry_succ, if_pos hb, Fin.prod_univ_succ]
    by_cases ha : a (v 0) = 0
    · simp [ha]
    rw [hist_succ, hist_succ v] at he
    have he' : a - Finsupp.single (v 0) 1 + hist (u ∘ Fin.succ) =
        b - Finsupp.single (u 0) 1 + hist (v ∘ Fin.succ) := by
      apply add_right_cancel (b := Finsupp.single (v 0) 1 + Finsupp.single (u 0) 1)
      calc
        _ = a + (Finsupp.single (u 0) 1 + hist (u ∘ Fin.succ)) := by
          conv => rhs; lhs; rw [← Finsupp.sub_add_single_one_cancel ha]
          ac_rfl
        _ = _ := by
          rw [he]
          conv => lhs; lhs; rw [← Finsupp.sub_add_single_one_cancel hb]
          ac_rfl
    rw [ih _ _ _ _ (hv.comp (Fin.succ_injective _)) he']
    congr 1
    apply prod_congr rfl
    intro i _
    simp [hv.eq_iff]


variable [NeZero w]
theorem body_rotate (u v : Word w k) (f : Poly w) :
    body (fun i => u i - 1) (fun i => v i - 1) (Tr f) = Tr (body u v f) := by
  induction k generalizing f with
  | zero => rfl
  | succ k ih =>
    rw [body_succ, body_succ u v, map_mul]
    have e : pderiv (v 0 - 1) (Tr f) = Tr (pderiv (v 0) f) :=
      pderiv_rename (f := fun i : Fin w => i - 1) (fun _ _ h => sub_left_inj.mp h) _ _
    rw [e]
    rw [show Tr (X (u 0)) = X (u 0 - 1) by simp [Tr]]
    exact congrArg (X (u 0 - 1) * ·) (ih _ _ _)

/-- First creation at s, first derivative at s+1.  The remaining sites
are marked by x, relative to s. -/
def marked (s b : Fin w) (x : Word w d) : Word w (d+1) := Fin.cons b (fun i => s + x i)

def family (x : Word w d) : GapOp w := ∑ s : Fin w, body (marked s s x) (marked s (s+1) x)

theorem family_good (x : Word w d) : family x ∈ gapOps w := by
  constructor
  · intro a b hb
    rw [mem_support_iff, family, LinearMap.sum_apply, coeff_sum] at hb
    obtain ⟨s,_,hs⟩ := exists_ne_zero_of_sum_ne_zero hb
    change entry a b (marked s s x) (marked s (s+1) x) ≠ 0 at hs
    have he := entry_balanced _ _ _ _ hs
    rw [hist_succ, hist_succ (marked s (s+1) x)] at he
    simp only [marked, Fin.cons_zero, Function.comp_def, Fin.cons_succ, ← add_assoc,
      add_right_cancel_iff] at he
    rw [entry_succ] at hs
    split at hs
    next =>
      have ha : a (s+1) ≠ 0 := by
        simpa [marked] using left_ne_zero_of_mul hs
      refine ⟨s+1,by omega,?_⟩
      funext i
      have ht := DFunLike.congr_fun he i
      simp only [mv, Finsupp.add_apply, Finsupp.single_apply, add_sub_cancel_right] at ht ⊢
      by_cases h : i = s+1
      · subst i; simp [eq_comm] at ht ⊢; omega
      · simp [h,Ne.symm h,eq_comm] at ht ⊢; omega
    next => contradiction
  · intro f
    rw [family, LinearMap.sum_apply, LinearMap.sum_apply, map_sum]
    refine (Fintype.sum_equiv (Equiv.subRight (1 : Fin w)) _ _ ?_).symm
    intro s
    rw [← body_rotate]
    have hp (a b : Fin w) (hab : a - 1 = b) :
        (fun i => marked s a x i - 1) = marked (s - 1) b x := by
      funext i
      cases i using Fin.cases with
      | zero => exact hab
      | succ i => simp [marked,sub_add_eq_add_sub]
    rw [hp s _ rfl, hp (s+1) (s-1+1) (by abel)]
    rfl

end VT.Uniform
#print axioms VT.Uniform.entry_inj
#print axioms VT.Uniform.family_good


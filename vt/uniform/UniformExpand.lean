import UniformPath
import UniformPhase

/-! Fourier expansion of the ordered path contribution. The derivative list v
starts with the last mode and the creation list u starts with the first. -/
noncomputable section
namespace VT.Uniform
open Finset Equiv
open scoped Fin.CommRing
variable {w d : ℕ} {ζ : ℂ}

def pathU (σ : Perm (Fin d)) (b : Word w (d+1)) : Word w (d+1) :=
  Fin.cons (α := fun _ => Fin w) (b 0) (fun i => b (σ.symm i).succ)

def pathV (σ : Perm (Fin d)) (b : Word w (d+1)) : Word w (d+1) :=
  Fin.cons (α := fun _ => Fin w) (b (Fin.last d)) (fun i => b (σ.symm i).castSucc)

@[simp] theorem pathU_zero (σ : Perm (Fin d)) (b : Word w (d+1)) : pathU σ b 0 = b 0 := rfl

@[simp] theorem pathV_zero (σ : Perm (Fin d)) (b : Word w (d+1)) :
    pathV σ b 0 = b (Fin.last d) := rfl

@[simp] theorem pathU_succ (σ : Perm (Fin d)) (b : Word w (d+1)) (i : Fin d) :
    pathU σ b (σ i).succ = b i.succ := by simp [pathU]

@[simp] theorem pathV_succ (σ : Perm (Fin d)) (b : Word w (d+1)) (i : Fin d) :
    pathV σ b (σ i).succ = b i.castSucc := by simp [pathV]

theorem hist_pathU (σ : Perm (Fin d)) (b : Word w (d+1)) : hist (pathU σ b) = hist b := by
  unfold hist
  rw [Fin.sum_univ_succ, Fin.sum_univ_succ (fun i => Finsupp.single (b i) 1),
    ← Equiv.sum_comp σ (fun i => Finsupp.single (pathU σ b i.succ) (1 : ℕ))]
  simp

theorem hist_pathV (σ : Perm (Fin d)) (b : Word w (d+1)) : hist (pathV σ b) = hist b := by
  unfold hist
  rw [Fin.sum_univ_succ, Fin.sum_univ_castSucc (fun i => Finsupp.single (b i) 1),
    ← Equiv.sum_comp σ (fun i => Finsupp.single (pathV σ b i.succ) (1 : ℕ))]
  simp [add_comm]

theorem path_hist (σ : Perm (Fin d)) (b : Word w (d+1)) :
    hist (pathU σ b) = hist (pathV σ b) := by rw [hist_pathU, hist_pathV]

theorem path_prod (σ : Perm (Fin d)) (b : Word w (d+1)) (a : ExpVec w) :
    (∏ i, (a (pathV σ b i) : ℂ)) = ∏ i, (a (b i) : ℂ) := by
  rw [Fin.prod_univ_succ, Fin.prod_univ_castSucc (fun i => (a (b i) : ℂ)),
    ← Equiv.prod_comp σ (fun i => (a (pathV σ b i.succ) : ℂ))]
  simp [mul_comm]

theorem pathV_inj (σ : Perm (Fin d)) {b : Word w (d+1)} (hb : Function.Injective b) :
    Function.Injective (pathV σ b) := by
  intro i j
  rcases Fin.eq_zero_or_eq_succ i with rfl | ⟨i,rfl⟩ <;>
    rcases Fin.eq_zero_or_eq_succ j with rfl | ⟨j,rfl⟩
  · exact fun _ => rfl
  · simp only [pathV,Fin.cons_zero,Fin.cons_succ,hb.eq_iff]
    exact fun h => False.elim (Fin.castSucc_ne_last _ h.symm)
  · simp only [pathV,Fin.cons_zero,Fin.cons_succ,hb.eq_iff]
    exact fun h => False.elim (Fin.castSucc_ne_last _ h)
  · simp only [pathV,Fin.cons_succ,hb.eq_iff,Fin.castSucc_inj,σ.symm.injective.eq_iff]
    exact congrArg Fin.succ

theorem path_entry (σ : Perm (Fin d)) {b : Word w (d+1)} (hb : Function.Injective b)
    (a : ExpVec w) : entry a a (pathU σ b) (pathV σ b) = ∏ i, (a (b i) : ℂ) := by
  rw [entry_inj _ _ _ _ (pathV_inj σ hb) (congrArg (a + ·) (path_hist σ b)), path_prod]

variable [NeZero w]

/-- Summation by parts on the path, including the last edge leading to 1. -/
theorem path_phase (σ : Perm (Fin d)) (b : Word w (d+1)) (x : Word w d) :
    phase x (pathU σ b) (pathV σ b) = ∑ i, inc σ x i * b i := by
  unfold phase inc
  rw [← Equiv.sum_comp σ (fun i => x i * (pathV σ b i.succ - pathU σ b i.succ))]
  simp only [pathV_zero, pathV_succ, pathU_succ, mul_sub, sub_mul, sum_sub_distrib]
  conv_rhs =>
    lhs
    rw [Fin.sum_univ_castSucc]
  conv_rhs =>
    rhs
    rw [Fin.sum_univ_succ]
  simp only [Fin.snoc_castSucc, Fin.snoc_last, Fin.cons_zero, Fin.cons_succ,
    Function.comp_apply, zero_mul, zero_add, one_mul]
  abel

/-- Fourier expansion in mode indices. This equality is before restriction
to generic frequencies, so it includes the choices with repeated modes. -/
theorem mainTerm_expand (hζ : IsPrimitiveRoot ζ w) (a : ExpVec w) (x : Word w d) :
    mainTerm (fun t => VT.Box.nu ζ a t.val) x =
      ∑ σ : Perm (Fin d), ∑ b : Word w (d+1),
        ch ζ (phase x (pathU σ b) (pathV σ b)) * ∏ i, (a (b i) : ℂ) := by
  unfold mainTerm prodPath VT.Box.nu
  apply sum_congr rfl
  intro σ _
  rw [Fintype.prod_sum (κ := fun _ => Fin w)
    (fun (i : Fin (d+1)) (j : Fin w) => (a j : ℂ) * ζ ^ ((inc σ x i).val * j.val))]
  apply sum_congr rfl
  intro b _
  rw [path_phase, ch_sum hζ, prod_mul_distrib, mul_comm]
  simp_rw [ch_mul hζ]

end VT.Uniform

#print axioms VT.Uniform.mainTerm_expand
#print axioms VT.Uniform.path_entry

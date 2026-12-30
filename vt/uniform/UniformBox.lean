import UniformOff
import UniformDiag
import UniformPerm

/-! Removing the prime-factor restriction altogether. -/
noncomputable section
namespace VT.Uniform
open VT.Gap Finset
variable {w N : ℕ} [NeZero w] {ζ : ℂ}

def ops (w : ℕ) [NeZero w] : ℕ → Set (GapOp w)
  | 0 => ∅
  | d+1 => Set.range (family (d := d) (w := w))

theorem good_operator (hw : 1 < w) (ho : Odd w) (hζ : IsPrimitiveRoot ζ w) (N : ℕ) :
    ∃ Γ : GapOp w, MoveSupported Γ ∧ (∀ f, Γ (Tr f) = Tr (Γ f)) ∧
      ∀ f, InV N ζ f → Γ f = 0 → f = 0 := by
  refine exists_good_of_cover hζ (depth ζ) (ops w) ?_ ?_ ?_
  · rintro (_|d) Γ h
    · exact False.elim h
    obtain ⟨x,rfl⟩ := h
    exact family_good x
  · intro a
    obtain ⟨d,hd⟩ := Nat.exists_eq_succ_of_ne_zero (depth_pos hw ho hζ a).ne'
    obtain ⟨x,hx⟩ := diagTerm_nonzero ho hζ a.val (active_full ho hζ a.property.2) hd
    refine ⟨d+1, Nat.succ_pos _, hd.ge, family x, ⟨x,rfl⟩,?_⟩
    rw [family_diag]
    have h : (w : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne _)
    exact mul_ne_zero h (mul_ne_zero (pow_ne_zero _ (inv_ne_zero h)) hx)
  · rintro a b hne (_|d) hk hl Γ hΓ
    · omega
    obtain ⟨x,rfl⟩ := hΓ
    exact family_off ho hζ a b hne hl x

theorem one_cover (hN : 0 < N) : BoxCover 1 N := by
  refine ⟨id,?_,fun _ _ _ _ h => h,fun _ _ _ _ _ _ h => h⟩
  intro g hg ha
  have h0 : 0 < g 0 := by simpa [total,Fin.sum_univ_one,← hg] using hN
  refine ⟨hg,ha,0,h0,0,?_⟩
  rw [Function.iterate_zero_apply]
  funext i
  rw [Subsingleton.elim i (0 : Fin 1)]
  simp [mv]
  omega

theorem box_all {w N : ℕ} (ho : Odd w) (hN : 0 < N) : BoxStmt w N := by
  have hw : 0 < w := ho.pos
  letI : NeZero w := NeZero.of_pos hw
  refine ⟨hw,?_⟩
  by_cases h : w = 1
  · subst w; exact one_cover hN
  obtain ⟨ζ,hζ⟩ : ∃ ζ : ℂ, IsPrimitiveRoot ζ w :=
    ⟨_, Complex.isPrimitiveRoot_exp w hw.ne'⟩
  obtain ⟨Γ,hm,hc,hi⟩ := good_operator (by omega) ho hζ N
  exact boxCover_of_inj hζ N Γ hm hc hi

end VT.Uniform
#print axioms VT.Uniform.good_operator
#print axioms VT.Uniform.box_all

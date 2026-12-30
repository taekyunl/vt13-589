import UniformReindex
import UniformSeparate

/-! The path sum and the normalized diagonal differ by a sum of functions
invariant along nonempty binary directions. Separation therefore gives a
nonzero diagonal coefficient at the covering order. -/
noncomputable section
namespace VT.Uniform
open Finset Equiv
open scoped Classical Fin.CommRing

variable {w d : ℕ} [NeZero w]

def LineRemainder (f : Word w d → ℂ) : Prop :=
  ∃ E : Finset (Fin d) → Word w d → ℂ,
    (∀ i ∈ univ.erase (∅ : Finset (Fin d)), ∀ x t, E i (linePoint i x t) = E i x) ∧
    f = ∑ i ∈ univ.erase (∅ : Finset (Fin d)), E i

theorem LineRemainder.sub {f g : Word w d → ℂ} (hf : LineRemainder f) (hg : LineRemainder g) :
    LineRemainder (f - g) := by
  obtain ⟨E,he,rfl⟩ := hf
  obtain ⟨F,hf,rfl⟩ := hg
  refine ⟨fun i => E i - F i, ?_, (sum_sub_distrib E F).symm⟩
  intro i hi x t
  simp only [Pi.sub_apply, he i hi x t, hf i hi x t]

theorem LineRemainder.sum {I : Type*} [Fintype I] (f : I → Word w d → ℂ)
    (hf : ∀ i, LineRemainder (f i)) : LineRemainder (fun x => ∑ i, f i x) := by
  unfold LineRemainder at hf
  choose E he hE using hf
  refine ⟨fun S => ∑ i, E i S, ?_, ?_⟩
  · intro S hS x t
    simp only [Finset.sum_apply]
    exact sum_congr rfl (fun i _ => he i S hS x t)
  · rw [sum_comm]
    simp_rw [← hE]
    funext x
    rw [Finset.sum_apply]

/-- A zero displacement on S makes the phase invariant when shifting
all marked coordinates in S by the same amount. -/
theorem phase_shift (u v : Word w (d+1)) (S : Finset (Fin d))
    (hS : ∑ i ∈ S, v i.succ = ∑ i ∈ S, u i.succ) (x : Word w d) (t : Fin w) :
    phase (linePoint S x t) u v = phase x u v := by
  have hi : ∀ i : Fin d,
      linePoint S x t i * (v i.succ - u i.succ) =
        x i * (v i.succ - u i.succ) +
          (if i ∈ S then t * (v i.succ - u i.succ) else 0) := by
    intro i
    by_cases h : i ∈ S <;> simp [linePoint, h, add_mul]
  unfold phase
  simp_rw [hi]
  rw [sum_add_distrib, ← sum_filter, filter_mem_eq_inter, univ_inter, ← mul_sum, sum_sub_distrib,
    hS, sub_self, mul_zero, add_zero]

private theorem nongeneric_remainder (ζ : ℂ) (u v : Word w (d+1)) (c : ℂ) :
    LineRemainder (fun x : Word w d =>
      ch ζ (phase x u v) * c - (if generic v u then ch ζ (phase x u v) * c else 0)) := by
  by_cases hg : generic v u
  · exact ⟨fun _ _ => 0, fun _ _ _ _ => rfl,
      by funext x; simp [hg, Finset.sum_apply]⟩
  have hng := hg
  unfold generic at hng
  push Not at hng
  obtain ⟨S,hS,he⟩ := hng
  let F : Word w d → ℂ := fun x => ch ζ (phase x u v) * c
  have hs : S ∈ univ.erase (∅ : Finset (Fin d)) :=
    mem_erase.mpr ⟨hS.ne_empty,mem_univ _⟩
  refine ⟨fun i => if i = S then F else 0, ?_, ?_⟩
  · intro i _ x t
    by_cases h : i = S
    · subst i
      simp [F,phase_shift u v S he]
    · simp [h]
  · rw [sum_ite_eq' _ _ (fun _ => F),if_pos hs]
    funext x
    simp [hg,F]

theorem path_diag_remainder {ζ : ℂ} (hζ : IsPrimitiveRoot ζ w) (a : ExpVec w) :
    LineRemainder (mainTerm (d := d) (fun t => VT.Box.nu ζ a t.val) - diagTerm ζ a) := by
  let G (x : Word w d) : ℂ :=
    ∑ u : Word w (d+1), ∑ v : Word w (d+1),
      if generic v u then ch ζ (phase x u v) * entry a a u v else 0
  have p : LineRemainder (mainTerm (d := d) (fun t => VT.Box.nu ζ a t.val) - G) := by
    change LineRemainder (fun x => mainTerm (fun t => VT.Box.nu ζ a t.val) x - G x)
    simp only [G, mainTerm_expand hζ a, ← generic_reindex, ← sum_sub_distrib]
    apply LineRemainder.sum
    intro σ
    apply LineRemainder.sum
    intro b
    exact nongeneric_remainder _ _ _ _
  have q : LineRemainder (diagTerm ζ a - G) := by
    change LineRemainder (fun x => diagTerm ζ a x - G x)
    simp only [G, diagTerm, ← sum_sub_distrib]
    apply LineRemainder.sum
    intro u
    apply LineRemainder.sum
    intro v
    exact nongeneric_remainder _ _ _ _
  simpa only [sub_sub_sub_cancel_right] using p.sub q

/-- Nonvanishing on the diagonal, at all covering orders. -/
theorem diagTerm_nonzero {ζ : ℂ} (ho : Odd w) (hζ : IsPrimitiveRoot ζ w)
    (a : ExpVec w) (H : Full (active ζ a)) (hk : cost (active ζ a) 1 = d+1) :
    ∃ x : Word w d, diagTerm ζ a x ≠ 0 := by
  by_contra! hz
  have hzero : (diagTerm ζ a : Word w d → ℂ) = 0 := funext hz
  obtain ⟨E,he,hE⟩ := path_diag_remainder (d := d) hζ a
  rw [hzero,sub_zero] at hE
  exact mainTerm_separation ho hζ H hk E he hE

end VT.Uniform

#print axioms VT.Uniform.path_diag_remainder
#print axioms VT.Uniform.diagTerm_nonzero

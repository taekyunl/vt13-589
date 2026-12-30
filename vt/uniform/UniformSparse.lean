import VTGapDefs

/-! Separation by commuting averages.  No choice of Fourier coordinates is needed. -/
noncomputable section
open Finset
namespace VT.Uniform
variable {G F ι : Type} [AddCommGroup G] [Fintype G] [AddCommGroup F] [Fintype F]

def mass (f : G → ℂ) := ∑ x, ‖f x‖^2

def av (d : F →+ G) (f : G → ℂ) (x : G) : ℂ :=
  (∑ u, f (x + d u)) / (Fintype.card F : ℂ)

omit [Fintype G] in
theorem av_shift (d : F →+ G) (f : G → ℂ) (x : G) (t : F) :
    av d f (x + d t) = av d f x := by
  unfold av
  congr 1
  exact Fintype.sum_equiv (Equiv.addLeft t) _ _ (by intro i; simp [add_assoc])

omit [Fintype G] in
theorem av_fixed (d : F →+ G) (f : G → ℂ) (h : ∀ x t, f (x + d t) = f x) :
    av d f = f := by
  have hn : (Fintype.card F : ℂ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  funext x
  simp [av, h, mul_div_cancel_left₀ _ hn]

omit [Fintype G] in
theorem av_sub (d : F →+ G) (f g : G → ℂ) :
    av d (f - g) = av d f - av d g := by
  ext1 x
  simp only [av, Pi.sub_apply, sum_sub_distrib, sub_div]

omit [Fintype G] in
theorem av_comm (d e : F →+ G) (f : G → ℂ) :
    av d (av e f) = av e (av d f) := by
  funext x
  unfold av
  simp only [← Finset.sum_div]
  rw [sum_comm]
  simp_rw [add_right_comm x (d _)]

omit [AddCommGroup G] in
theorem mass_nonneg (f : G → ℂ) : 0 ≤ mass f := by unfold mass; positivity

theorem mass_split (d : F →+ G) (f : G → ℂ) :
    mass (f - av d f) + mass (av d f) = mass f := by
  have hn : (Fintype.card F : ℂ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  have h : ∑ x, f x * (starRingEnd ℂ) (av d f x) =
      ∑ x, av d f x * (starRingEnd ℂ) (av d f x) := by
    let g := fun x => f x * (starRingEnd ℂ) (av d f x)
    calc
      _ = ∑ x, av d g x := by
        change ∑ x, g x = _
        unfold av
        rw [← Finset.sum_div, sum_comm]
        simp_rw [show ∀ u, ∑ x, g (x + d u) = ∑ x, g x from
          fun u => Equiv.sum_comp (Equiv.addRight (d u)) g]
        rw [sum_const, card_univ, nsmul_eq_mul, mul_div_cancel_left₀ _ hn]
      _ = _ := by
        apply sum_congr rfl
        intro x _
        simp only [av, g, show ∀ u, (∑ v, f (x + d u + d v)) / (Fintype.card F : ℂ) =
          (∑ v, f (x + d v)) / (Fintype.card F : ℂ) from av_shift d f x,
          ← Finset.sum_mul, div_mul_eq_mul_div]
  have he := congrArg Complex.re h
  simp only [Complex.re_sum, Complex.mul_conj, Complex.ofReal_re] at he
  simp only [mass, Pi.sub_apply, Complex.sq_norm, Complex.normSq_sub, sum_sub_distrib,
    sum_add_distrib, ← Finset.mul_sum, he]
  ring

theorem mass_le_of_span {s : Finset ι} (d : ι → F →+ G) (f : G → ℂ)
    (E : ι → G → ℂ) (he : ∀ i ∈ s, ∀ x u, E i (x + d i u) = E i x)
    (hf : f = ∑ i ∈ s, E i) : mass f ≤ ∑ i ∈ s, mass (av (d i) f) := by
  classical
  induction s using Finset.induction_on generalizing f E with
  | empty => simp [hf, mass]
  | @insert i s hi ih =>
    let W := fun l => E l - av (d i) (E l)
    have hw : ∀ l ∈ s, ∀ x u, W l (x + d l u) = W l x := by
      intro l hl x u
      have h := he l (mem_insert_of_mem hl)
      simp only [W, Pi.sub_apply, h, av]
      congr 2
      exact sum_congr rfl (by intro y _; rw [add_right_comm, h])
    have hf' : f - av (d i) f = ∑ l ∈ s, W l := by
      have hi' := av_fixed (d i) (E i) (he i (mem_insert_self _ _))
      have hs : av (d i) (∑ l ∈ s, E l) = ∑ l ∈ s, av (d i) (E l) := by
        funext x
        simp only [av, Finset.sum_apply]
        rw [sum_comm, Finset.sum_div]
      have ha : av (d i) (E i + ∑ l ∈ s, E l) =
          av (d i) (E i) + av (d i) (∑ l ∈ s, E l) := by
        funext x
        simp [av, sum_add_distrib, add_div]
      rw [hf, sum_insert hi, ha, hs, hi', add_sub_add_left_eq_sub]
      exact (sum_sub_distrib (f := E) (g := fun l => av (d i) (E l))).symm
    rw [sum_insert hi, add_comm, ← mass_split (d i) f]
    apply add_le_add_left
    apply le_trans (ih _ _ hw hf')
    apply sum_le_sum
    intro l _
    rw [av_sub, av_comm (d l) (d i)]
    exact (le_add_of_nonneg_right (mass_nonneg _)).trans_eq (mass_split (d i) (av (d l) f))

theorem mass_sparse (d : F →+ G) (f : G → ℂ) (b : ℕ)
    (hs : ∀ x, #{u : F | f (x + d u) ≠ 0} ≤ b) :
    (Fintype.card F : ℝ) * mass (av d f) ≤ (b : ℝ) * mass f := by
  let n := (Fintype.card F : ℝ)
  have hn : 0 < n := by unfold n; positivity
  have h (x : G) : n^2 * ‖av d f x‖^2 ≤ (b : ℝ) * ∑ u, ‖f (x + d u)‖^2 := by
    let s := univ.filter fun u => f (x + d u) ≠ 0
    have hx : (s.card : ℝ) ≤ b := by exact_mod_cast hs x
    have h1 : ∑ u ∈ s, f (x + d u) = ∑ u, f (x + d u) :=
      sum_filter_of_ne (by intros; assumption)
    have h2 : ∑ u ∈ s, ‖f (x + d u)‖^2 = ∑ u, ‖f (x + d u)‖^2 :=
      sum_filter_of_ne (by intro i _ h hi; simp [hi] at h)
    have hc := sum_mul_sq_le_sq_mul_sq s (fun _ => (1 : ℝ)) (fun u => ‖f (x + d u)‖)
    simp only [one_mul, one_pow, sum_const, nsmul_eq_mul, mul_one, h2] at hc
    rw [av, norm_div, Complex.norm_natCast, div_pow, ← h1]
    change n^2 * (_ / n^2) ≤ _
    rw [mul_div_cancel₀ _ (pow_ne_zero 2 hn.ne')]
    exact le_trans (pow_le_pow_left₀ (norm_nonneg _) (norm_sum_le s _) 2)
      (hc.trans (mul_le_mul_of_nonneg_right hx (by positivity)))
  have ht := sum_le_sum (s := univ) (fun x _ => h x)
  simp only [← Finset.mul_sum] at ht
  rw [sum_comm (s := (univ : Finset G)) (t := (univ : Finset F))] at ht
  have hu : ∀ u, (∑ x, ‖f (x + d u)‖^2) = mass f :=
    fun u => Equiv.sum_comp (Equiv.addRight (d u)) (fun x => ‖f x‖^2)
  simp_rw [hu, sum_const, card_univ, nsmul_eq_mul] at ht
  apply (mul_le_mul_iff_right₀ hn).mp
  change n * (n * mass (av d f)) ≤ n * _
  rw [← mul_assoc, ← sq, mul_left_comm n (b : ℝ)]
  exact ht


theorem sparse_separation {s : Finset ι} (d : ι → F →+ G) (f : G → ℂ)
    (hf : ∃ x, f x ≠ 0) (b : ℕ) (hb : s.card * b < Fintype.card F)
    (hs : ∀ i ∈ s, ∀ x, #{u : F | f (x + d i u) ≠ 0} ≤ b)
    (E : ι → G → ℂ) (he : ∀ i ∈ s, ∀ x u, E i (x + d i u) = E i x) :
    f ≠ ∑ i ∈ s, E i := by
  intro h
  have h₁ := mass_le_of_span d f E he h
  have h₂ := sum_le_sum (s := s) (fun i hi => mass_sparse (d i) f b (hs i hi))
  rw [← Finset.mul_sum, sum_const, nsmul_eq_mul, ← mul_assoc] at h₂
  obtain ⟨x,hx⟩ := hf
  have hp : 0 < mass f := sum_pos' (fun i _ => sq_nonneg _) ⟨x, mem_univ _, pow_pos (norm_pos_iff.mpr hx) 2⟩
  have h₃ : (s.card : ℝ) * b < Fintype.card F := by exact_mod_cast hb
  exact (not_le_of_gt (mul_lt_mul_of_pos_right h₃ hp))
    ((mul_le_mul_of_nonneg_left h₁ (by positivity)).trans h₂)

end VT.Uniform
#print axioms VT.Uniform.sparse_separation

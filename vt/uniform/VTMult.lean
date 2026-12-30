import VTOrbit

/-! Weighted move operators on tuple functions and their action on Fourier
transforms (the tuple form of Definition 7.3 and Lemma 7.4). A weight
`W i t` multiplies the move of particle i. The one-site weight `w1 r`
counts the particles at t i + r, the two-site weight `w2 r₂ r₃` the
ordered pairs of particles at t i + r₂ and t i + r₃. -/
noncomputable section
namespace VT.Comp
open Finset VT.Grade

variable {m w : ℕ} [NeZero m] {θ : ℂ}

/-- The weighted move operator. -/
def wop (W : Fin w → (Fin w → Fin m) → ℂ) (g : (Fin w → Fin m) → ℂ) (t : Fin w → Fin m) : ℂ :=
  ∑ i, W i t * g (adv t i)

def w1 (r : Fin m) (i : Fin w) (t : Fin w → Fin m) : ℂ :=
  ∑ j : Fin w, if j ≠ i ∧ t j = t i + r then 1 else 0

def w2 (r₂ r₃ : Fin m) (i : Fin w) (t : Fin w → Fin m) : ℂ :=
  ∑ j : Fin w, ∑ k : Fin w,
    if j ≠ i ∧ k ≠ i ∧ j ≠ k ∧ t j = t i + r₂ ∧ t k = t i + r₃ then 1 else 0

/-- Covariance of a weight under relabelling the particles. -/
def Covariant (W : Fin w → (Fin w → Fin m) → ℂ) : Prop :=
  ∀ i t (σ : Equiv.Perm (Fin w)), W i (t ∘ σ) = W (σ i) t

theorem w1_cov (r : Fin m) : Covariant (w1 (w := w) r) := by
  intro i t σ
  symm
  unfold w1
  rw [← Equiv.sum_comp σ]
  refine sum_congr rfl fun j _ => ?_
  simp only [Function.comp_apply, σ.injective.ne_iff]
  exact if_congr Iff.rfl rfl rfl

theorem w2_cov (r₂ r₃ : Fin m) : Covariant (w2 (w := w) r₂ r₃) := by
  intro i t σ
  symm
  unfold w2
  rw [← Equiv.sum_comp σ]
  refine sum_congr rfl fun j _ => ?_
  rw [← Equiv.sum_comp σ]
  refine sum_congr rfl fun k _ => ?_
  simp only [Function.comp_apply, σ.injective.ne_iff]
  exact if_congr Iff.rfl rfl rfl

theorem cov_add {W V : Fin w → (Fin w → Fin m) → ℂ} (hW : Covariant W) (hV : Covariant V) :
    Covariant (fun i t => W i t + V i t) := by
  intro i t σ; simp only [hW i t σ, hV i t σ]

theorem cov_smul (a : ℂ) {W : Fin w → (Fin w → Fin m) → ℂ} (hW : Covariant W) :
    Covariant (fun i t => a * W i t) := by
  intro i t σ; simp only [hW i t σ]

theorem cov_sum {ι : Type*} (s : Finset ι) {W : ι → Fin w → (Fin w → Fin m) → ℂ}
    (hW : ∀ x ∈ s, Covariant (W x)) : Covariant (fun i t => ∑ x ∈ s, W x i t) := by
  intro i t σ
  exact sum_congr rfl fun x hx => hW x hx i t σ

theorem cov_const (a : ℂ) : Covariant (fun (_ : Fin w) (_ : Fin w → Fin m) => a) := by
  intro i t σ; rfl

/-- The weighted operator keeps alternating functions alternating. -/
theorem wop_comp {W : Fin w → (Fin w → Fin m) → ℂ} (hW : Covariant W)
    {g : (Fin w → Fin m) → ℂ}
    (halt : ∀ t (σ : Equiv.Perm (Fin w)), g (t ∘ σ) = ((σ.sign : ℤ) : ℂ) * g t)
    (t : Fin w → Fin m) (σ : Equiv.Perm (Fin w)) :
    wop W g (t ∘ σ) = ((σ.sign : ℤ) : ℂ) * wop W g t := by
  unfold Covariant at hW
  unfold wop
  simp_rw [adv_comp, halt, hW]
  rw [mul_sum]
  refine Eq.trans ?_ (Equiv.sum_comp σ (fun i => ((σ.sign : ℤ) : ℂ) * (W i t * g (adv t i))))
  refine sum_congr rfl fun i _ => ?_
  ring

theorem alt_noninj {g : (Fin w → Fin m) → ℂ}
    (halt : ∀ t (σ : Equiv.Perm (Fin w)), g (t ∘ σ) = ((σ.sign : ℤ) : ℂ) * g t)
    {t : Fin w → Fin m} (ht : ¬ Function.Injective t) : g t = 0 := by
  obtain ⟨a, b, hab, hne⟩ := Function.not_injective_iff.mp ht
  have he : t ∘ Equiv.swap a b = t := by
    funext i
    by_cases ha : i = a
    · subst i; simp [hab]
    by_cases hb : i = b
    · subst i; simp [hab]
    rw [Function.comp_apply, Equiv.swap_apply_of_ne_of_ne ha hb]
  have h := halt t (Equiv.swap a b)
  rw [he, Equiv.Perm.sign_swap hne] at h
  have h2 : (2 : ℂ) * g t = 0 := by push_cast at h; linear_combination h
  simpa using h2

/-- The weighted operator vanishes at tuples with a collision. -/
theorem wop_collision {W : Fin w → (Fin w → Fin m) → ℂ} (hW : Covariant W)
    {g : (Fin w → Fin m) → ℂ}
    (halt : ∀ t (σ : Equiv.Perm (Fin w)), g (t ∘ σ) = ((σ.sign : ℤ) : ℂ) * g t)
    {t : Fin w → Fin m} (ht : ¬ Function.Injective t) : wop W g t = 0 := by
  obtain ⟨a, b, hab, hne⟩ := Function.not_injective_iff.mp ht
  have he : t ∘ Equiv.swap a b = t := by
    funext i
    by_cases ha : i = a
    · subst i; simp [hab]
    by_cases hb : i = b
    · subst i; simp [hab]
    rw [Function.comp_apply, Equiv.swap_apply_of_ne_of_ne ha hb]
  have hv := adv_comp t (Equiv.swap a b) b
  rw [he, Equiv.swap_apply_right] at hv
  have hWab : W a t = W b t := by
    have := hW a t (Equiv.swap a b)
    rwa [he, Equiv.swap_apply_left] at this
  unfold wop
  rw [← sum_subset (subset_univ ({a, b} : Finset (Fin w))) ?_, sum_pair hne, hv, halt,
    Equiv.Perm.sign_swap hne, hWab]
  · simp
  · intro i _ hi
    simp only [mem_insert, mem_singleton, not_or] at hi
    rw [alt_noninj halt, mul_zero]
    exact Function.not_injective_iff.mpr ⟨a, b, by
      simp only [adv, if_neg (Ne.symm hi.1), if_neg (Ne.symm hi.2), hab], hne⟩

/-! ### Fourier side -/

/-- The character t ↦ θ^{⟨t, η⟩}. -/
def chi (θ : ℂ) (t η : Fin w → Fin m) : ℂ := ∏ b, θ ^ ((t b).val * (η b).val)

/-- The point mass ℓ at position j. -/
def pm (j : Fin w) (ℓ : Fin m) : Fin w → Fin m := fun b => if b = j then ℓ else 0

theorem chi_add (hθ : θ ^ m = 1) (t η η' : Fin w → Fin m) :
    chi θ t (η + η') = chi θ t η * chi θ t η' := by
  unfold chi
  rw [← prod_mul_distrib]
  refine prod_congr rfl fun b _ => ?_
  rw [← pow_add]
  apply pow_congr hθ
  rw [Pi.add_apply, Fin.val_add]
  calc (t b).val * (((η b).val + (η' b).val) % m)
      ≡ (t b).val * ((η b).val + (η' b).val) [MOD m] := Nat.ModEq.mul_left _ (Nat.mod_modEq _ _)
    _ = (t b).val * (η b).val + (t b).val * (η' b).val := by ring

theorem chi_pm (t : Fin w → Fin m) (j : Fin w) (ℓ : Fin m) :
    chi θ t (pm j ℓ) = θ ^ ((t j).val * ℓ.val) := by
  unfold chi pm
  rw [prod_eq_single j]
  · simp
  · intro b _ hb; simp [hb]
  · simp

theorem pow_neg_val (hθ : θ ^ m = 1) (a : ℕ) (ℓ : Fin m) :
    θ ^ (a * (-ℓ).val) = (θ ^ (a * ℓ.val))⁻¹ := by
  have hne : θ ≠ 0 := by
    intro h; rw [h, zero_pow (NeZero.ne m)] at hθ; exact zero_ne_one hθ
  apply eq_inv_of_mul_eq_one_left
  rw [← pow_add, ← mul_add]
  have hmod : a * ((-ℓ).val + ℓ.val) ≡ a * 0 [MOD m] := by
    apply Nat.ModEq.mul_left
    have : ((-ℓ + ℓ : Fin m)).val = 0 := by simp
    rw [Fin.val_add] at this
    exact this
  rw [pow_congr hθ hmod, mul_zero, pow_zero]

theorem chi_pm_neg (hθ : θ ^ m = 1) (t : Fin w → Fin m) (j : Fin w) (ℓ : Fin m) :
    chi θ t (pm j (-ℓ)) = (θ ^ ((t j).val * ℓ.val))⁻¹ := by
  rw [chi_pm, pow_neg_val hθ]

theorem ft_sum {ι : Type*} (s : Finset ι) (F : ι → (Fin w → Fin m) → ℂ) (κ : Fin w → Fin m) :
    ft θ (fun t => ∑ x ∈ s, F x t) κ = ∑ x ∈ s, ft θ (F x) κ := by
  unfold ft
  simp_rw [sum_mul]
  exact sum_comm

theorem ft_smul (c : ℂ) (F : (Fin w → Fin m) → ℂ) (κ : Fin w → Fin m) :
    ft θ (fun t => c * F t) κ = c * ft θ F κ := by
  unfold ft
  rw [mul_sum]
  exact sum_congr rfl fun t _ => by ring

theorem ft_add (F G : (Fin w → Fin m) → ℂ) (κ : Fin w → Fin m) :
    ft θ (fun t => F t + G t) κ = ft θ F κ + ft θ G κ := by
  unfold ft
  rw [← sum_add_distrib]
  exact sum_congr rfl fun t _ => by ring

/-- A character times one move, on the Fourier side. -/
theorem ft_char_adv (hθ : θ ^ m = 1) (g : (Fin w → Fin m) → ℂ) (κ η : Fin w → Fin m)
    (i : Fin w) :
    ft θ (fun t => chi θ t η * g (adv t i)) κ = (θ ^ ((κ + η) i).val)⁻¹ * ft θ g (κ + η) := by
  have hne : θ ≠ 0 := by
    intro h; rw [h, zero_pow (NeZero.ne m)] at hθ; exact zero_ne_one hθ
  rw [← ft_shift hθ g (κ + η) i, ← mul_assoc, inv_mul_cancel₀ (pow_ne_zero _ hne), one_mul]
  unfold ft
  refine sum_congr rfl fun t _ => ?_
  have := chi_add hθ t κ η
  unfold chi at this
  rw [this]
  unfold chi
  ring

/-- The plain move operator is diagonal on the Fourier side. -/
theorem ft_move (hθ : θ ^ m = 1) (g : (Fin w → Fin m) → ℂ) (κ : Fin w → Fin m) :
    ft θ (wop (fun _ _ => (1 : ℂ)) g) κ = (∑ i, (θ ^ (κ i).val)⁻¹) * ft θ g κ := by
  have hne : θ ≠ 0 := by
    intro h; rw [h, zero_pow (NeZero.ne m)] at hθ; exact zero_ne_one hθ
  unfold wop
  simp only [one_mul]
  rw [ft_sum, sum_mul]
  refine sum_congr rfl fun i _ => ?_
  rw [← ft_shift hθ g κ i, ← mul_assoc, inv_mul_cancel₀ (pow_ne_zero _ hne), one_mul]
  rfl

theorem ind_expand (hθ : IsPrimitiveRoot θ m) (a b : Fin m) :
    (if a = b then (1 : ℂ) else 0) =
      (m : ℂ)⁻¹ * ∑ ℓ : Fin m, θ ^ (a.val * ℓ.val) * (θ ^ (b.val * ℓ.val))⁻¹ := by
  have h := orth hθ a b
  have hm : (m : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne m)
  simp_rw [mul_comm _ a.val, mul_comm _ b.val] at h ⊢
  rw [h]
  split_ifs <;> simp [hm]

def eta1 (i j : Fin w) (ℓ : Fin m) : Fin w → Fin m := pm j ℓ + pm i (-ℓ)

def eta2 (i j k : Fin w) (ℓ₁ ℓ₂ : Fin m) : Fin w → Fin m :=
  pm j ℓ₁ + pm k ℓ₂ + pm i (-(ℓ₁ + ℓ₂))

theorem pow_val_add (hθ : θ ^ m = 1) (a b : Fin m) (ℓ : ℕ) :
    θ ^ ((a + b).val * ℓ) = θ ^ (a.val * ℓ) * θ ^ (b.val * ℓ) := by
  rw [← pow_add, ← add_mul]
  apply pow_congr hθ
  rw [Fin.val_add]
  exact Nat.ModEq.mul_right _ (Nat.mod_modEq _ _)

theorem w1_expand (hθ : IsPrimitiveRoot θ m) (r : Fin m) (i : Fin w) (t : Fin w → Fin m) :
    w1 r i t = ∑ j, ∑ ℓ : Fin m, ((if j ≠ i then 1 else 0) * (m : ℂ)⁻¹ *
      (θ ^ (r.val * ℓ.val))⁻¹) * chi θ t (eta1 i j ℓ) := by
  unfold w1
  refine sum_congr rfl fun j _ => ?_
  by_cases hj : j ≠ i
  · have e : (if j ≠ i ∧ t j = t i + r then (1 : ℂ) else 0) = if t j = t i + r then 1 else 0 := by
      simp [hj]
    rw [e, ind_expand hθ, mul_sum]
    refine sum_congr rfl fun ℓ _ => ?_
    rw [eta1, chi_add hθ.pow_eq_one, chi_pm, chi_pm_neg hθ.pow_eq_one, pow_val_add hθ.pow_eq_one,
      if_pos hj, mul_inv]
    ring
  · simp [hj]

theorem w2_expand (hθ : IsPrimitiveRoot θ m) (r₂ r₃ : Fin m) (i : Fin w) (t : Fin w → Fin m) :
    w2 r₂ r₃ i t = ∑ j, ∑ k, ∑ ℓ₁ : Fin m, ∑ ℓ₂ : Fin m,
      ((if j ≠ i ∧ k ≠ i ∧ j ≠ k then 1 else 0) * ((m : ℂ)⁻¹ * (m : ℂ)⁻¹) *
        ((θ ^ (r₂.val * ℓ₁.val))⁻¹ * (θ ^ (r₃.val * ℓ₂.val))⁻¹)) * chi θ t (eta2 i j k ℓ₁ ℓ₂) := by
  unfold w2
  refine sum_congr rfl fun j _ => sum_congr rfl fun k _ => ?_
  by_cases hjk : j ≠ i ∧ k ≠ i ∧ j ≠ k
  · have e : (if j ≠ i ∧ k ≠ i ∧ j ≠ k ∧ t j = t i + r₂ ∧ t k = t i + r₃ then (1 : ℂ) else 0) =
        (if t j = t i + r₂ then 1 else 0) * (if t k = t i + r₃ then 1 else 0) := by
      by_cases h1 : t j = t i + r₂ <;> by_cases h2 : t k = t i + r₃ <;> simp [hjk, h1, h2]
    rw [e, ind_expand hθ, ind_expand hθ, mul_sum, sum_mul]
    refine sum_congr rfl fun ℓ₁ _ => ?_
    rw [mul_sum, mul_sum]
    refine sum_congr rfl fun ℓ₂ _ => ?_
    have hne : θ ≠ 0 := hθ.ne_zero (NeZero.ne m)
    rw [eta2, chi_add hθ.pow_eq_one, chi_add hθ.pow_eq_one, chi_pm, chi_pm,
      chi_pm_neg hθ.pow_eq_one, pow_val_add hθ.pow_eq_one, pow_val_add hθ.pow_eq_one,
      if_pos hjk]
    have hsplit : θ ^ ((t i).val * (ℓ₁ + ℓ₂).val) = θ ^ ((t i).val * ℓ₁.val) * θ ^ ((t i).val * ℓ₂.val) := by
      rw [← pow_add, ← mul_add]
      apply pow_congr hθ.pow_eq_one
      rw [Fin.val_add]
      exact Nat.ModEq.mul_left _ (Nat.mod_modEq _ _)
    rw [hsplit]
    field_simp
  · rw [if_neg (by tauto)]
    simp [hjk]

/-- Fourier form of the one-site weighted operator. -/
theorem ft_w1 (hθ : IsPrimitiveRoot θ m) (r : Fin m) (g : (Fin w → Fin m) → ℂ)
    (κ : Fin w → Fin m) :
    ft θ (wop (w1 r) g) κ = ∑ i, ∑ j, ∑ ℓ : Fin m,
      ((if j ≠ i then 1 else 0) * (m : ℂ)⁻¹ * (θ ^ (r.val * ℓ.val))⁻¹) *
        ((θ ^ ((κ + eta1 i j ℓ) i).val)⁻¹ * ft θ g (κ + eta1 i j ℓ)) := by
  have e : wop (w1 r) g = fun t => ∑ i, ∑ j, ∑ ℓ : Fin m,
      ((if j ≠ i then 1 else 0) * (m : ℂ)⁻¹ * (θ ^ (r.val * ℓ.val))⁻¹) *
        (chi θ t (eta1 i j ℓ) * g (adv t i)) := by
    funext t
    unfold wop
    refine sum_congr rfl fun i _ => ?_
    rw [w1_expand hθ, sum_mul]
    refine sum_congr rfl fun j _ => ?_
    rw [sum_mul]
    exact sum_congr rfl fun ℓ _ => by ring
  rw [e, ft_sum]
  refine sum_congr rfl fun i _ => ?_
  rw [ft_sum]
  refine sum_congr rfl fun j _ => ?_
  rw [ft_sum]
  refine sum_congr rfl fun ℓ _ => ?_
  rw [ft_smul, ft_char_adv hθ.pow_eq_one]

/-- Fourier form of the two-site weighted operator. -/
theorem ft_w2 (hθ : IsPrimitiveRoot θ m) (r₂ r₃ : Fin m) (g : (Fin w → Fin m) → ℂ)
    (κ : Fin w → Fin m) :
    ft θ (wop (w2 r₂ r₃) g) κ = ∑ i, ∑ j, ∑ k, ∑ ℓ₁ : Fin m, ∑ ℓ₂ : Fin m,
      ((if j ≠ i ∧ k ≠ i ∧ j ≠ k then 1 else 0) * ((m : ℂ)⁻¹ * (m : ℂ)⁻¹) *
        ((θ ^ (r₂.val * ℓ₁.val))⁻¹ * (θ ^ (r₃.val * ℓ₂.val))⁻¹)) *
        ((θ ^ ((κ + eta2 i j k ℓ₁ ℓ₂) i).val)⁻¹ * ft θ g (κ + eta2 i j k ℓ₁ ℓ₂)) := by
  have e : wop (w2 r₂ r₃) g = fun t => ∑ i, ∑ j, ∑ k, ∑ ℓ₁ : Fin m, ∑ ℓ₂ : Fin m,
      ((if j ≠ i ∧ k ≠ i ∧ j ≠ k then 1 else 0) * ((m : ℂ)⁻¹ * (m : ℂ)⁻¹) *
        ((θ ^ (r₂.val * ℓ₁.val))⁻¹ * (θ ^ (r₃.val * ℓ₂.val))⁻¹)) *
        (chi θ t (eta2 i j k ℓ₁ ℓ₂) * g (adv t i)) := by
    funext t
    unfold wop
    refine sum_congr rfl fun i _ => ?_
    rw [w2_expand hθ, sum_mul]
    refine sum_congr rfl fun j _ => ?_
    rw [sum_mul]
    refine sum_congr rfl fun k _ => ?_
    rw [sum_mul]
    refine sum_congr rfl fun ℓ₁ _ => ?_
    rw [sum_mul]
    exact sum_congr rfl fun ℓ₂ _ => by ring
  rw [e, ft_sum]
  refine sum_congr rfl fun i _ => ?_
  rw [ft_sum]
  refine sum_congr rfl fun j _ => ?_
  rw [ft_sum]
  refine sum_congr rfl fun k _ => ?_
  rw [ft_sum]
  refine sum_congr rfl fun ℓ₁ _ => ?_
  rw [ft_sum]
  refine sum_congr rfl fun ℓ₂ _ => ?_
  rw [ft_smul, ft_char_adv hθ.pow_eq_one]

end VT.Comp

#print axioms VT.Comp.ft_w1
#print axioms VT.Comp.ft_w2
#print axioms VT.Comp.wop_collision

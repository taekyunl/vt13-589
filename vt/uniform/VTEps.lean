import VTMult

/-! The sign of a tuple against a listing, and its sums over the one-site
and two-site bumps of Lemma 7.4. A bump moves at most three positions of
an injective listing κ, so the only permutations σ with κ + η = κ ∘ σ fix
every other position. There are two such permutations for a one-site
bump and six for a two-site bump. -/
noncomputable section
namespace VT.Comp
open Finset VT.Grade Equiv Fin.CommRing

variable {m w : ℕ} [NeZero m]

/-- ε_κ(v): the sign of the permutation σ with v = κ ∘ σ, and zero if there is none. -/
def eps (κ v : Fin w → Fin m) : ℂ :=
  ∑ σ : Perm (Fin w), if v = κ ∘ σ then ((Perm.sign σ : ℤ) : ℂ) else 0

/-! ### Values of the bumps -/

theorem eta1_out {i j b : Fin w} (hi : b ≠ i) (hj : b ≠ j) (ℓ : Fin m) : eta1 i j ℓ b = 0 := by
  simp [eta1, pm, hi, hj]

theorem eta1_j {i j : Fin w} (h : i ≠ j) (ℓ : Fin m) : eta1 i j ℓ j = ℓ := by
  simp [eta1, pm, Ne.symm h]

theorem eta1_i {i j : Fin w} (h : i ≠ j) (ℓ : Fin m) : eta1 i j ℓ i = -ℓ := by
  simp [eta1, pm, h]

theorem eta2_out {i j k b : Fin w} (hi : b ≠ i) (hj : b ≠ j) (hk : b ≠ k) (ℓ₁ ℓ₂ : Fin m) :
    eta2 i j k ℓ₁ ℓ₂ b = 0 := by
  simp [eta2, pm, hi, hj, hk]

theorem eta2_j {i j k : Fin w} (hij : i ≠ j) (hjk : j ≠ k) (ℓ₁ ℓ₂ : Fin m) :
    eta2 i j k ℓ₁ ℓ₂ j = ℓ₁ := by
  simp [eta2, pm, Ne.symm hij, hjk]

theorem eta2_k {i j k : Fin w} (hik : i ≠ k) (hjk : j ≠ k) (ℓ₁ ℓ₂ : Fin m) :
    eta2 i j k ℓ₁ ℓ₂ k = ℓ₂ := by
  simp [eta2, pm, Ne.symm hik, Ne.symm hjk]

theorem eta2_i {i j k : Fin w} (hij : i ≠ j) (hik : i ≠ k) (ℓ₁ ℓ₂ : Fin m) :
    eta2 i j k ℓ₁ ℓ₂ i = -(ℓ₁ + ℓ₂) := by
  simp [eta2, pm, hij, hik]

theorem sum_pm (j : Fin w) (ℓ : Fin m) : ∑ b, pm j ℓ b = ℓ := by
  simp [pm]

theorem sum_eta1 (i j : Fin w) (ℓ : Fin m) : ∑ b, eta1 i j ℓ b = 0 := by
  simp only [eta1, Pi.add_apply, sum_add_distrib, sum_pm, add_neg_cancel]

theorem sum_eta2 (i j k : Fin w) (ℓ₁ ℓ₂ : Fin m) : ∑ b, eta2 i j k ℓ₁ ℓ₂ b = 0 := by
  simp only [eta2, Pi.add_apply, sum_add_distrib, sum_pm, add_neg_cancel]

theorem supp_eta1 (i j : Fin w) (ℓ : Fin m) :
    (univ.filter fun b => eta1 i j ℓ b ≠ 0).card ≤ 3 := by
  calc (univ.filter fun b => eta1 i j ℓ b ≠ 0).card ≤ ({i, j} : Finset (Fin w)).card := by
        apply card_le_card
        intro b hb
        by_contra h
        simp only [mem_insert, mem_singleton, not_or] at h
        exact (mem_filter.mp hb).2 (eta1_out h.1 h.2 ℓ)
    _ ≤ 2 := card_le_two
    _ ≤ 3 := by norm_num

theorem supp_eta2 (i j k : Fin w) (ℓ₁ ℓ₂ : Fin m) :
    (univ.filter fun b => eta2 i j k ℓ₁ ℓ₂ b ≠ 0).card ≤ 3 := by
  calc (univ.filter fun b => eta2 i j k ℓ₁ ℓ₂ b ≠ 0).card ≤ ({i, j, k} : Finset (Fin w)).card := by
        apply card_le_card
        intro b hb
        by_contra h
        simp only [mem_insert, mem_singleton, not_or] at h
        exact (mem_filter.mp hb).2 (eta2_out h.1 h.2.1 h.2.2 ℓ₁ ℓ₂)
    _ ≤ 3 := card_le_three

/-! ### Which permutations a bump can realise -/

theorem bump1_iff {κ : Fin w → Fin m} (hκ : Function.Injective κ) {i j : Fin w} (hij : i ≠ j)
    (σ : Perm (Fin w)) (ℓ : Fin m) :
    κ + eta1 i j ℓ = κ ∘ σ ↔ (∀ b, b ≠ i → b ≠ j → σ b = b) ∧ ℓ = κ (σ j) - κ j := by
  constructor
  · intro h
    refine ⟨fun b hi hj => ?_, ?_⟩
    · have := congrFun h b
      simp only [Pi.add_apply, Function.comp_apply, eta1_out hi hj, add_zero] at this
      exact (hκ this).symm
    · have := congrFun h j
      simp only [Pi.add_apply, Function.comp_apply, eta1_j hij] at this
      linear_combination this
  · rintro ⟨hfix, hℓ⟩
    have hD : ∑ b, (κ (σ b) - κ b) = 0 := by
      rw [sum_sub_distrib, Equiv.sum_comp σ κ, sub_self]
    have h2 : ∑ b ∈ ({i, j} : Finset (Fin w)), (κ (σ b) - κ b) = ∑ b, (κ (σ b) - κ b) := by
      apply sum_subset (subset_univ _)
      intro b _ hb
      simp only [mem_insert, mem_singleton, not_or] at hb
      rw [hfix b hb.1 hb.2, sub_self]
    rw [sum_insert (by simpa using hij), sum_singleton, hD] at h2
    funext b
    simp only [Pi.add_apply, Function.comp_apply]
    by_cases hbi : b = i
    · rw [hbi, eta1_i hij, hℓ]
      linear_combination -h2
    by_cases hbj : b = j
    · rw [hbj, eta1_j hij, hℓ]
      ring
    · rw [eta1_out hbi hbj, add_zero, hfix b hbi hbj]

theorem bump2_iff {κ : Fin w → Fin m} (hκ : Function.Injective κ) {i j k : Fin w}
    (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k) (σ : Perm (Fin w)) (ℓ₁ ℓ₂ : Fin m) :
    κ + eta2 i j k ℓ₁ ℓ₂ = κ ∘ σ ↔
      (∀ b, b ≠ i → b ≠ j → b ≠ k → σ b = b) ∧ ℓ₁ = κ (σ j) - κ j ∧ ℓ₂ = κ (σ k) - κ k := by
  constructor
  · intro h
    refine ⟨fun b hi hj hk => ?_, ?_, ?_⟩
    · have := congrFun h b
      simp only [Pi.add_apply, Function.comp_apply, eta2_out hi hj hk, add_zero] at this
      exact (hκ this).symm
    · have := congrFun h j
      simp only [Pi.add_apply, Function.comp_apply, eta2_j hij hjk] at this
      linear_combination this
    · have := congrFun h k
      simp only [Pi.add_apply, Function.comp_apply, eta2_k hik hjk] at this
      linear_combination this
  · rintro ⟨hfix, h1, h2⟩
    have hD : ∑ b, (κ (σ b) - κ b) = 0 := by
      rw [sum_sub_distrib, Equiv.sum_comp σ κ, sub_self]
    have h3 : ∑ b ∈ ({i, j, k} : Finset (Fin w)), (κ (σ b) - κ b) = ∑ b, (κ (σ b) - κ b) := by
      apply sum_subset (subset_univ _)
      intro b _ hb
      simp only [mem_insert, mem_singleton, not_or] at hb
      rw [hfix b hb.1 hb.2.1 hb.2.2, sub_self]
    rw [sum_insert (by simp [hij, hik]), sum_insert (by simpa using hjk), sum_singleton, hD] at h3
    funext b
    simp only [Pi.add_apply, Function.comp_apply]
    by_cases hbi : b = i
    · rw [hbi, eta2_i hij hik, h1, h2]
      linear_combination -h3
    by_cases hbj : b = j
    · rw [hbj, eta2_j hij hjk, h1]
      ring
    by_cases hbk : b = k
    · rw [hbk, eta2_k hik hjk, h2]
      ring
    · rw [eta2_out hbi hbj hbk, add_zero, hfix b hbi hbj hbk]

theorem perm_fix_two {i j : Fin w} (hij : i ≠ j) {σ : Perm (Fin w)}
    (hσ : ∀ b, b ≠ i → b ≠ j → σ b = b) : σ = 1 ∨ σ = swap i j := by
  have hmem : ∀ b, (b = i ∨ b = j) → (σ b = i ∨ σ b = j) := by
    intro b hb
    by_contra h
    push Not at h
    have h2 : σ b = b := σ.injective (hσ _ h.1 h.2)
    rcases hb with rfl | rfl
    · exact h.1 h2
    · exact h.2 h2
  have key : ∀ ρ : Perm (Fin w), (∀ b, b ≠ i → b ≠ j → ρ b = b) →
      σ i = ρ i → σ j = ρ j → σ = ρ := by
    intro ρ hρ h1 h2
    ext b
    by_cases hbi : b = i
    · rw [hbi, h1]
    by_cases hbj : b = j
    · rw [hbj, h2]
    rw [hσ b hbi hbj, hρ b hbi hbj]
  rcases hmem i (Or.inl rfl) with h1 | h1 <;> rcases hmem j (Or.inr rfl) with h2 | h2
  · exact absurd (σ.injective (h1.trans h2.symm)) hij
  · exact Or.inl (key 1 (fun b _ _ => rfl) h1 h2)
  · exact Or.inr (key _ (fun b h1 h2 => swap_apply_of_ne_of_ne h1 h2)
      (by rw [h1, swap_apply_left]) (by rw [h2, swap_apply_right]))
  · exact absurd (σ.injective (h1.trans h2.symm)) hij

theorem fix_six {i j k : Fin w} {ρ : Perm (Fin w)}
    (h : ρ = 1 ∨ ρ = swap j k ∨ ρ = swap i j ∨ ρ = swap i k ∨
      ρ = swap i j * swap j k ∨ ρ = swap i k * swap j k) :
    ∀ b, b ≠ i → b ≠ j → b ≠ k → ρ b = b := by
  intro b h1 h2 h3
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl
  · rfl
  · exact swap_apply_of_ne_of_ne h2 h3
  · exact swap_apply_of_ne_of_ne h1 h2
  · exact swap_apply_of_ne_of_ne h1 h3
  · rw [Perm.mul_apply, swap_apply_of_ne_of_ne h2 h3, swap_apply_of_ne_of_ne h1 h2]
  · rw [Perm.mul_apply, swap_apply_of_ne_of_ne h2 h3, swap_apply_of_ne_of_ne h1 h3]

theorem perm_fix_three {i j k : Fin w} (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k)
    {σ : Perm (Fin w)} (hσ : ∀ b, b ≠ i → b ≠ j → b ≠ k → σ b = b) :
    σ = 1 ∨ σ = swap j k ∨ σ = swap i j ∨ σ = swap i k ∨
      σ = swap i j * swap j k ∨ σ = swap i k * swap j k := by
  have hmem : ∀ b, (b = i ∨ b = j ∨ b = k) → (σ b = i ∨ σ b = j ∨ σ b = k) := by
    intro b hb
    by_contra h
    push Not at h
    have h2 : σ b = b := σ.injective (hσ _ h.1 h.2.1 h.2.2)
    rcases hb with rfl | rfl | rfl
    · exact h.1 h2
    · exact h.2.1 h2
    · exact h.2.2 h2
  have key : ∀ ρ : Perm (Fin w), (∀ b, b ≠ i → b ≠ j → b ≠ k → ρ b = b) →
      σ i = ρ i → σ j = ρ j → σ k = ρ k → σ = ρ := by
    intro ρ hρ h1 h2 h3
    ext b
    by_cases hbi : b = i
    · rw [hbi, h1]
    by_cases hbj : b = j
    · rw [hbj, h2]
    by_cases hbk : b = k
    · rw [hbk, h3]
    rw [hσ b hbi hbj hbk, hρ b hbi hbj hbk]
  have hji := hij.symm
  have hki := hik.symm
  have hkj := hjk.symm
  rcases hmem i (Or.inl rfl) with h1 | h1 | h1 <;>
  rcases hmem j (Or.inr (Or.inl rfl)) with h2 | h2 | h2 <;>
  rcases hmem k (Or.inr (Or.inr rfl)) with h3 | h3 | h3
  all_goals first
    | exact absurd (σ.injective (h1.trans h2.symm)) hij
    | exact absurd (σ.injective (h1.trans h3.symm)) hik
    | exact absurd (σ.injective (h2.trans h3.symm)) hjk
    | (refine Or.inl (key _ (fix_six (Or.inl rfl)) ?_ ?_ ?_) <;>
        (simp [h1, h2, h3]; done))
    | (refine Or.inr (Or.inl (key _ (fix_six (Or.inr (Or.inl rfl))) ?_ ?_ ?_)) <;>
        (simp [h1, h2, h3, swap_apply_def, Perm.mul_apply, hij, hik, hjk, hji, hki, hkj]; done))
    | (refine Or.inr (Or.inr (Or.inl (key _ (fix_six (Or.inr (Or.inr (Or.inl rfl)))) ?_ ?_ ?_))) <;>
        (simp [h1, h2, h3, swap_apply_def, Perm.mul_apply, hij, hik, hjk, hji, hki, hkj]; done))
    | (refine Or.inr (Or.inr (Or.inr (Or.inl
          (key _ (fix_six (Or.inr (Or.inr (Or.inr (Or.inl rfl))))) ?_ ?_ ?_)))) <;>
        (simp [h1, h2, h3, swap_apply_def, Perm.mul_apply, hij, hik, hjk, hji, hki, hkj]; done))
    | (refine Or.inr (Or.inr (Or.inr (Or.inr (Or.inl
          (key _ (fix_six (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))) ?_ ?_ ?_))))) <;>
        (simp [h1, h2, h3, swap_apply_def, Perm.mul_apply, hij, hik, hjk, hji, hki, hkj]; done))
    | (refine Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
          (key _ (fix_six (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr rfl)))))) ?_ ?_ ?_))))) <;>
        (simp [h1, h2, h3, swap_apply_def, Perm.mul_apply, hij, hik, hjk, hji, hki, hkj]; done))

/-! ### Signed sums over these permutations -/

theorem sum_fix_two {i j : Fin w} (hij : i ≠ j) (G : Perm (Fin w) → ℂ) :
    ∑ σ : Perm (Fin w), (if (∀ b, b ≠ i → b ≠ j → σ b = b) then
      ((Perm.sign σ : ℤ) : ℂ) * G σ else 0) = G 1 - G (swap i j) := by
  rw [← sum_filter]
  have hS : univ.filter (fun σ : Perm (Fin w) => ∀ b, b ≠ i → b ≠ j → σ b = b) =
      {1, swap i j} := by
    ext σ
    simp only [mem_filter, mem_univ, true_and, mem_insert, mem_singleton]
    constructor
    · exact perm_fix_two hij
    · rintro (rfl | rfl)
      · intro b _ _; rfl
      · intro b h1 h2; exact swap_apply_of_ne_of_ne h1 h2
  have hne : (1 : Perm (Fin w)) ∉ ({swap i j} : Finset (Perm (Fin w))) := by
    rw [mem_singleton]
    intro h
    have := congrArg (fun σ : Perm (Fin w) => σ i) h
    simp only [Perm.one_apply, swap_apply_left] at this
    exact hij this
  rw [hS, sum_insert hne, sum_singleton, Perm.sign_one, Perm.sign_swap hij]
  push_cast
  ring

theorem sum_fix_three {i j k : Fin w} (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k)
    (G : Perm (Fin w) → ℂ) :
    ∑ σ : Perm (Fin w), (if (∀ b, b ≠ i → b ≠ j → b ≠ k → σ b = b) then
      ((Perm.sign σ : ℤ) : ℂ) * G σ else 0) =
      G 1 - G (swap j k) - G (swap i j) - G (swap i k) + G (swap i j * swap j k) +
        G (swap i k * swap j k) := by
  rw [← sum_filter]
  have hS : univ.filter (fun σ : Perm (Fin w) => ∀ b, b ≠ i → b ≠ j → b ≠ k → σ b = b) =
      {1, swap j k, swap i j, swap i k, swap i j * swap j k, swap i k * swap j k} := by
    ext σ
    simp only [mem_filter, mem_univ, true_and, mem_insert, mem_singleton]
    exact ⟨perm_fix_three hij hik hjk, fix_six⟩
  have hji := hij.symm
  have hki := hik.symm
  have hkj := hjk.symm
  have n1 : (1 : Perm (Fin w)) ∉ ({swap j k, swap i j, swap i k, swap i j * swap j k,
      swap i k * swap j k} : Finset (Perm (Fin w))) := by
    simp only [mem_insert, mem_singleton, not_or]
    refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> intro h <;>
    · have hi := congrArg (fun σ : Perm (Fin w) => σ i) h
      have hj := congrArg (fun σ : Perm (Fin w) => σ j) h
      simp [swap_apply_def, Perm.mul_apply, hij, hik, hjk, hji, hki, hkj] at hi hj
  have n2 : swap j k ∉ ({swap i j, swap i k, swap i j * swap j k,
      swap i k * swap j k} : Finset (Perm (Fin w))) := by
    simp only [mem_insert, mem_singleton, not_or]
    refine ⟨?_, ?_, ?_, ?_⟩ <;> intro h <;>
    · have hi := congrArg (fun σ : Perm (Fin w) => σ i) h
      have hj := congrArg (fun σ : Perm (Fin w) => σ j) h
      simp [swap_apply_def, Perm.mul_apply, hij, hik, hjk, hji, hki, hkj] at hi hj
  have n3 : swap i j ∉ ({swap i k, swap i j * swap j k,
      swap i k * swap j k} : Finset (Perm (Fin w))) := by
    simp only [mem_insert, mem_singleton, not_or]
    refine ⟨?_, ?_, ?_⟩ <;> intro h <;>
    · have hi := congrArg (fun σ : Perm (Fin w) => σ i) h
      have hj := congrArg (fun σ : Perm (Fin w) => σ j) h
      simp [swap_apply_def, Perm.mul_apply, hij, hik, hjk, hji, hki, hkj] at hi hj
  have n4 : swap i k ∉ ({swap i j * swap j k,
      swap i k * swap j k} : Finset (Perm (Fin w))) := by
    simp only [mem_insert, mem_singleton, not_or]
    refine ⟨?_, ?_⟩ <;> intro h <;>
    · have hi := congrArg (fun σ : Perm (Fin w) => σ i) h
      have hj := congrArg (fun σ : Perm (Fin w) => σ j) h
      simp [swap_apply_def, Perm.mul_apply, hij, hik, hjk, hji, hki, hkj] at hi hj
  have n5 : swap i j * swap j k ∉ ({swap i k * swap j k} : Finset (Perm (Fin w))) := by
    simp only [mem_singleton]
    intro h
    have hi := congrArg (fun σ : Perm (Fin w) => σ i) h
    have hj := congrArg (fun σ : Perm (Fin w) => σ j) h
    simp [swap_apply_def, Perm.mul_apply, hij, hik, hjk, hji, hki, hkj] at hi hj
  rw [hS, sum_insert n1, sum_insert n2, sum_insert n3, sum_insert n4, sum_insert n5,
    sum_singleton]
  simp only [Perm.sign_one, Perm.sign_mul, Perm.sign_swap hij, Perm.sign_swap hik,
    Perm.sign_swap hjk]
  push_cast
  ring

/-! ### Sums of ε over the bumps -/

theorem sum_bump1 {κ : Fin w → Fin m} (hκ : Function.Injective κ) {i j : Fin w} (hij : i ≠ j)
    (σ : Perm (Fin w)) (F : Fin m → ℂ) :
    ∑ ℓ : Fin m, (if κ + eta1 i j ℓ = κ ∘ σ then F ℓ else 0) =
      if (∀ b, b ≠ i → b ≠ j → σ b = b) then F (κ (σ j) - κ j) else 0 := by
  by_cases hP : ∀ b, b ≠ i → b ≠ j → σ b = b
  · rw [if_pos hP, sum_eq_single (κ (σ j) - κ j)]
    · rw [if_pos ((bump1_iff hκ hij σ _).mpr ⟨hP, rfl⟩)]
    · intro ℓ _ hne
      rw [if_neg (fun h => hne ((bump1_iff hκ hij σ ℓ).mp h).2)]
    · simp
  · rw [if_neg hP]
    exact sum_eq_zero fun ℓ _ => if_neg (fun h => hP ((bump1_iff hκ hij σ ℓ).mp h).1)

theorem sum_bump2 {κ : Fin w → Fin m} (hκ : Function.Injective κ) {i j k : Fin w}
    (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k) (σ : Perm (Fin w)) (F : Fin m → Fin m → ℂ) :
    ∑ ℓ₁ : Fin m, ∑ ℓ₂ : Fin m, (if κ + eta2 i j k ℓ₁ ℓ₂ = κ ∘ σ then F ℓ₁ ℓ₂ else 0) =
      if (∀ b, b ≠ i → b ≠ j → b ≠ k → σ b = b) then
        F (κ (σ j) - κ j) (κ (σ k) - κ k) else 0 := by
  by_cases hP : ∀ b, b ≠ i → b ≠ j → b ≠ k → σ b = b
  · rw [if_pos hP, sum_eq_single (κ (σ j) - κ j)]
    · rw [sum_eq_single (κ (σ k) - κ k)]
      · rw [if_pos ((bump2_iff hκ hij hik hjk σ _ _).mpr ⟨hP, rfl, rfl⟩)]
      · intro ℓ₂ _ hne
        rw [if_neg (fun h => hne ((bump2_iff hκ hij hik hjk σ _ ℓ₂).mp h).2.2)]
      · simp
    · intro ℓ₁ _ hne
      refine sum_eq_zero fun ℓ₂ _ => ?_
      rw [if_neg (fun h => hne ((bump2_iff hκ hij hik hjk σ ℓ₁ ℓ₂).mp h).2.1)]
    · simp
  · rw [if_neg hP]
    exact sum_eq_zero fun ℓ₁ _ => sum_eq_zero fun ℓ₂ _ =>
      if_neg (fun h => hP ((bump2_iff hκ hij hik hjk σ ℓ₁ ℓ₂).mp h).1)

theorem eps_mul (κ v : Fin w → Fin m) (a : ℂ) :
    a * eps κ v = ∑ σ : Perm (Fin w), if v = κ ∘ σ then ((Perm.sign σ : ℤ) : ℂ) * a else 0 := by
  unfold eps
  rw [mul_sum]
  refine sum_congr rfl fun σ _ => ?_
  split_ifs <;> ring

theorem eps_sum1 {κ : Fin w → Fin m} (hκ : Function.Injective κ) {i j : Fin w} (hij : i ≠ j)
    (F : Fin m → ℂ) :
    ∑ ℓ : Fin m, F ℓ * eps κ (κ + eta1 i j ℓ) = F 0 - F (κ i - κ j) := by
  calc ∑ ℓ : Fin m, F ℓ * eps κ (κ + eta1 i j ℓ)
      = ∑ ℓ : Fin m, ∑ σ : Perm (Fin w),
          (if κ + eta1 i j ℓ = κ ∘ σ then ((Perm.sign σ : ℤ) : ℂ) * F ℓ else 0) :=
        sum_congr rfl fun ℓ _ => eps_mul κ _ (F ℓ)
    _ = ∑ σ : Perm (Fin w), ∑ ℓ : Fin m,
          (if κ + eta1 i j ℓ = κ ∘ σ then ((Perm.sign σ : ℤ) : ℂ) * F ℓ else 0) := sum_comm
    _ = ∑ σ : Perm (Fin w), (if (∀ b, b ≠ i → b ≠ j → σ b = b) then
          ((Perm.sign σ : ℤ) : ℂ) * F (κ (σ j) - κ j) else 0) :=
        sum_congr rfl fun σ _ => sum_bump1 hκ hij σ (fun ℓ => ((Perm.sign σ : ℤ) : ℂ) * F ℓ)
    _ = F (κ j - κ j) - F (κ i - κ j) := by
        refine (sum_fix_two hij (fun σ => F (κ (σ j) - κ j))).trans ?_
        simp only [Perm.one_apply, swap_apply_right]
    _ = F 0 - F (κ i - κ j) := by rw [sub_self]

theorem eps_sum2 {κ : Fin w → Fin m} (hκ : Function.Injective κ) {i j k : Fin w}
    (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k) (F : Fin m → Fin m → ℂ) :
    ∑ ℓ₁ : Fin m, ∑ ℓ₂ : Fin m, F ℓ₁ ℓ₂ * eps κ (κ + eta2 i j k ℓ₁ ℓ₂) =
      F 0 0 - F (κ k - κ j) (κ j - κ k) - F (κ i - κ j) 0 - F 0 (κ i - κ k) +
        F (κ k - κ j) (κ i - κ k) + F (κ i - κ j) (κ j - κ k) := by
  have hji := hij.symm
  have hki := hik.symm
  have hkj := hjk.symm
  calc ∑ ℓ₁ : Fin m, ∑ ℓ₂ : Fin m, F ℓ₁ ℓ₂ * eps κ (κ + eta2 i j k ℓ₁ ℓ₂)
      = ∑ ℓ₁ : Fin m, ∑ ℓ₂ : Fin m, ∑ σ : Perm (Fin w),
          (if κ + eta2 i j k ℓ₁ ℓ₂ = κ ∘ σ then ((Perm.sign σ : ℤ) : ℂ) * F ℓ₁ ℓ₂ else 0) :=
        sum_congr rfl fun ℓ₁ _ => sum_congr rfl fun ℓ₂ _ => eps_mul κ _ (F ℓ₁ ℓ₂)
    _ = ∑ ℓ₁ : Fin m, ∑ σ : Perm (Fin w), ∑ ℓ₂ : Fin m,
          (if κ + eta2 i j k ℓ₁ ℓ₂ = κ ∘ σ then ((Perm.sign σ : ℤ) : ℂ) * F ℓ₁ ℓ₂ else 0) :=
        sum_congr rfl fun ℓ₁ _ => sum_comm
    _ = ∑ σ : Perm (Fin w), ∑ ℓ₁ : Fin m, ∑ ℓ₂ : Fin m,
          (if κ + eta2 i j k ℓ₁ ℓ₂ = κ ∘ σ then ((Perm.sign σ : ℤ) : ℂ) * F ℓ₁ ℓ₂ else 0) :=
        sum_comm
    _ = ∑ σ : Perm (Fin w), (if (∀ b, b ≠ i → b ≠ j → b ≠ k → σ b = b) then
          ((Perm.sign σ : ℤ) : ℂ) * F (κ (σ j) - κ j) (κ (σ k) - κ k) else 0) :=
        sum_congr rfl fun σ _ =>
          sum_bump2 hκ hij hik hjk σ (fun ℓ₁ ℓ₂ => ((Perm.sign σ : ℤ) : ℂ) * F ℓ₁ ℓ₂)
    _ = _ := by
        refine (sum_fix_three hij hik hjk (fun σ => F (κ (σ j) - κ j) (κ (σ k) - κ k))).trans ?_
        simp [swap_apply_def, Perm.mul_apply, hij, hik, hjk, hji, hki, hkj]

end VT.Comp

#print axioms VT.Comp.eps_sum1
#print axioms VT.Comp.eps_sum2

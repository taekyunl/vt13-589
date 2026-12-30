import VTArithGalois

/-! Fourier tools on Fin m: shift relations of the indicator of K forced by the support of
μ_K, the periodicity criterion (Lemma divisors (b), (c)), and the pairing argument that
replaces Lemma separate. -/
noncomputable section
namespace VT.Comp
open Finset VT.Grade

variable {m : ℕ} [NeZero m]

theorem pow_fe {θ : ℂ} (hθ : θ ^ m = 1) (j d : ℕ) : θ ^ (j * (fe m d).val) = θ ^ (j * d) :=
  pow_congr hθ (Nat.ModEq.mul_left _ (Nat.mod_modEq d m))

theorem root_one {θ : ℂ} (hθ : IsPrimitiveRoot θ m) {j d : ℕ} (h : m ∣ j * d) :
    θ ^ (j * (fe m d).val) = 1 := by
  rw [pow_fe hθ.pow_eq_one, hθ.pow_eq_one_iff_dvd]
  exact h

omit [NeZero m] in
theorem dvd_of_prime_dvd {ℓ j : ℕ} (hℓm : ℓ ∣ m) (h : ℓ ∣ j) : m ∣ j * (m / ℓ) := by
  obtain ⟨t, rfl⟩ := h
  refine ⟨t, ?_⟩
  rw [mul_comm ℓ t, mul_assoc, Nat.mul_div_cancel' hℓm, mul_comm]

/-- The basic shift relation: if every frequency j in the support of μ_K satisfies
θ^{j d₁} = 1 or θ^{j d₂} = ε, then the d₁-difference of the indicator is multiplied
by ε under translation by d₂. -/
theorem shift_rel {θ : ℂ} (hθ : IsPrimitiveRoot θ m) (K : Finset (Fin m)) (d₁ d₂ : Fin m)
    {ε : ℂ} (hε : ε * ε = 1)
    (h : ∀ j : Fin m, mu θ K j.val ≠ 0 →
      θ ^ (j.val * d₁.val) = 1 ∨ θ ^ (j.val * d₂.val) = ε)
    (x : Fin m) : ε * (ind K x - ind K (x + d₁)) = ind K (x + d₂) - ind K (x + d₂ + d₁) := by
  have hθm : θ ^ m = 1 := hθ.pow_eq_one
  have hne (y : ℕ) : θ ^ y ≠ 0 := pow_ne_zero _ (hθ.ne_zero (NeZero.ne m))
  have hφ : (fun k : Fin m => ε * (ind K k - ind K (k + d₁)) -
      (ind K (k + d₂) - ind K (k + (d₁ + d₂)))) = 0 := by
    apply tr_inj hθ
    intro j
    have s1 := tr_shift hθm (ind K) d₁ j
    have s2 := tr_shift hθm (ind K) d₂ j
    have s12 := tr_shift hθm (ind K) (d₁ + d₂) j
    have h12 : θ ^ (j.val * (d₁ + d₂).val) = θ ^ (j.val * d₁.val) * θ ^ (j.val * d₂.val) := by
      rw [← pow_add, ← mul_add, Fin.val_add]
      exact pow_congr hθm (Nat.ModEq.mul_left _ (Nat.mod_modEq _ _))
    rw [h12] at s12
    have e : tr θ (fun k : Fin m => ε * (ind K k - ind K (k + d₁)) -
        (ind K (k + d₂) - ind K (k + (d₁ + d₂)))) j =
        ε * tr θ (ind K) j - ε * tr θ (fun k => ind K (k + d₁)) j -
          tr θ (fun k => ind K (k + d₂)) j + tr θ (fun k => ind K (k + (d₁ + d₂))) j := by
      simp only [tr, Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl (fun k _ => ?_)
      ring
    have key : tr θ (fun k : Fin m => ε * (ind K k - ind K (k + d₁)) -
        (ind K (k + d₂) - ind K (k + (d₁ + d₂)))) j *
          (θ ^ (j.val * d₁.val) * θ ^ (j.val * d₂.val)) =
        tr θ (ind K) j * ((θ ^ (j.val * d₁.val) - 1) * (ε * θ ^ (j.val * d₂.val) - 1)) := by
      rw [e]
      linear_combination (-(ε * θ ^ (j.val * d₂.val))) * s1 + (-(θ ^ (j.val * d₁.val))) * s2 + s12
    have hz : tr θ (ind K) j * ((θ ^ (j.val * d₁.val) - 1) * (ε * θ ^ (j.val * d₂.val) - 1))
        = 0 := by
      by_cases hj : mu θ K j.val = 0
      · have : tr θ (ind K) j = 0 := by rw [tr_ind]; exact hj
        rw [this, zero_mul]
      · rcases h j hj with h1 | h2
        · rw [h1, sub_self, zero_mul, mul_zero]
        · rw [h2, hε, sub_self, mul_zero, mul_zero]
    rw [hz] at key
    exact (mul_eq_zero.mp key).resolve_right (mul_ne_zero (hne _) (hne _))
  have := congrFun hφ x
  simp only [Pi.zero_apply] at this
  rw [show x + d₂ + d₁ = x + (d₁ + d₂) by rw [add_assoc, add_comm d₂ d₁]]
  linear_combination this

/-- If every frequency in the support of μ_K satisfies θ^{j d} = 1, the indicator is
invariant under translation by d. -/
theorem shift_inv {θ : ℂ} (hθ : IsPrimitiveRoot θ m) (K : Finset (Fin m)) (d : Fin m)
    (h : ∀ j : Fin m, mu θ K j.val ≠ 0 → θ ^ (j.val * d.val) = 1) (x : Fin m) :
    ind K (x + d) = ind K x := by
  have := shift_rel hθ K d 0 (ε := -1) (by norm_num) (fun j hj => Or.inl (h j hj)) x
  simp only [add_zero] at this
  linear_combination (1 / 2 : ℂ) * this

theorem fe_div_ne_zero {ℓ : ℕ} (hℓ : ℓ.Prime) (hℓm : ℓ ∣ m) : fe m (m / ℓ) ≠ 0 := by
  intro h
  have hm : 0 < m := Nat.pos_of_neZero m
  have h1 : (fe m (m / ℓ)).val = m / ℓ := Nat.mod_eq_of_lt (Nat.div_lt_self hm hℓ.one_lt)
  have h2 : 0 < m / ℓ := Nat.div_pos (Nat.le_of_dvd hm hℓm) hℓ.pos
  rw [h] at h1
  simp only [Fin.val_zero] at h1
  omega

/-- Lemma divisors (b), (c): an aperiodic K has, for every prime ℓ of m, a nonvanishing
frequency not divisible by ℓ. -/
theorem exists_witness {θ : ℂ} (hθ : IsPrimitiveRoot θ m) {K : Finset (Fin m)}
    (hap : ¬ Periodic K) {ℓ : ℕ} (hℓ : ℓ.Prime) (hℓm : ℓ ∣ m) :
    ∃ j : ℕ, mu θ K j ≠ 0 ∧ ¬ ℓ ∣ j := by
  by_contra hcon
  push Not at hcon
  apply hap
  refine ⟨fe m (m / ℓ), fe_div_ne_zero hℓ hℓm, fun k => ?_⟩
  have := shift_inv hθ K (fe m (m / ℓ))
    (fun j hj => root_one hθ (dvd_of_prime_dvd hℓm (hcon _ hj))) k
  exact (ind_eq_iff K k _).mp this.symm

theorem exists_moved {K : Finset (Fin m)} (hap : ¬ Periodic K) {ℓ : ℕ} (hℓ : ℓ.Prime)
    (hℓm : ℓ ∣ m) : ∃ k : Fin m, ind K k ≠ ind K (k + fe m (m / ℓ)) := by
  by_contra hcon
  push Not at hcon
  exact hap ⟨_, fe_div_ne_zero hℓ hℓm, fun k => (ind_eq_iff K _ _).mp (hcon k)⟩

/-- Two residues that agree modulo gcd(a, b) meet after translations by multiples of a
and of b. -/
theorem meet (k₀ k₁ : Fin m) {a b : ℕ} (ha : a ∣ m) (hb : b ∣ m)
    (h : k₀.val ≡ k₁.val [MOD Nat.gcd a b]) :
    ∃ s t : ℕ, k₀ + fe m (a * s) = k₁ + fe m (b * t) := by
  obtain ⟨y, hya, hyb⟩ := Nat.chineseRemainder' h
  have hza : y + m ≡ k₀.val [MOD a] := by
    have : m ≡ 0 [MOD a] := Nat.modEq_zero_iff_dvd.mpr ha
    simpa using hya.add this
  have hzb : y + m ≡ k₁.val [MOD b] := by
    have : m ≡ 0 [MOD b] := Nat.modEq_zero_iff_dvd.mpr hb
    simpa using hyb.add this
  have hle0 : k₀.val ≤ y + m := by have := k₀.isLt; omega
  have hle1 : k₁.val ≤ y + m := by have := k₁.isLt; omega
  obtain ⟨s, hs⟩ := (Nat.modEq_iff_dvd' hle0).mp hza.symm
  obtain ⟨t, ht⟩ := (Nat.modEq_iff_dvd' hle1).mp hzb.symm
  refine ⟨s, t, ?_⟩
  have e0 : fe m (y + m) = k₀ + fe m (a * s) := by
    rw [← fe_self k₀, ← fe_add, ← hs, Nat.add_sub_cancel' hle0]
  have e1 : fe m (y + m) = k₁ + fe m (b * t) := by
    rw [← fe_self k₁, ← fe_add, ← ht, Nat.add_sub_cancel' hle1]
  rw [← e0, e1]

/-- The pairing argument (it replaces Lemma separate): the mixed second difference of the
indicator vanishes, the P-difference is multiplied by ε₁ under translation by a and the
Q-difference by ε₂ under translation by b. Then the P-difference and the Q-difference cannot
both be nonzero at points that agree modulo gcd(a, b). -/
theorem pair_false {K : Finset (Fin m)} {P Q : Fin m} {a b : ℕ} (ha : a ∣ m) (hb : b ∣ m)
    {ε₁ ε₂ : ℂ} (hε₁ : ε₁ ≠ 0) (hε₂ : ε₂ ≠ 0)
    (hM : ∀ x, ind K x - ind K (x + P) = ind K (x + Q) - ind K (x + Q + P))
    (h1 : ∀ x, ε₁ * (ind K x - ind K (x + P)) = ind K (x + fe m a) - ind K (x + fe m a + P))
    (h2 : ∀ x, ε₂ * (ind K x - ind K (x + Q)) = ind K (x + fe m b) - ind K (x + fe m b + Q))
    {k₀ k₁ : Fin m} (hk₀ : ind K k₀ ≠ ind K (k₀ + P)) (hk₁ : ind K k₁ ≠ ind K (k₁ + Q))
    (hc : k₀.val ≡ k₁.val [MOD Nat.gcd a b]) : False := by
  have it1 : ∀ s x, ind K x - ind K (x + P) ≠ 0 →
      ind K (x + fe m (a * s)) - ind K (x + fe m (a * s) + P) ≠ 0 := by
    intro s
    induction s with
    | zero => intro x hx; simpa [fe] using hx
    | succ s ih =>
      intro x hx
      rw [show a * (s + 1) = a * s + a by ring, fe_add, ← add_assoc, ← h1]
      exact mul_ne_zero hε₁ (ih x hx)
  have it2 : ∀ t x, ind K x - ind K (x + Q) ≠ 0 →
      ind K (x + fe m (b * t)) - ind K (x + fe m (b * t) + Q) ≠ 0 := by
    intro t
    induction t with
    | zero => intro x hx; simpa [fe] using hx
    | succ t ih =>
      intro x hx
      rw [show b * (t + 1) = b * t + b by ring, fe_add, ← add_assoc, ← h2]
      exact mul_ne_zero hε₂ (ih x hx)
  obtain ⟨s, t, hst⟩ := meet k₀ k₁ ha hb hc
  have A := it1 s k₀ (sub_ne_zero.mpr hk₀)
  have B := it2 t k₁ (sub_ne_zero.mpr hk₁)
  rw [hst] at A
  have C := hM (k₁ + fe m (b * t))
  simp only [ind] at A B C
  revert A B C
  split_ifs <;> norm_num

/-- The pairing argument in the form used for conditions (ii) and (iv). -/
theorem gen_pair {θ : ℂ} (hθ : IsPrimitiveRoot θ m) (K : Finset (Fin m)) {ℓ₁ ℓ₂ a b : ℕ}
    (hℓ₁m : ℓ₁ ∣ m) (hℓ₂m : ℓ₂ ∣ m) (ha : a ∣ m) (hb : b ∣ m)
    (CM : ∀ j, mu θ K j ≠ 0 → ¬ ℓ₁ ∣ j → ℓ₂ ∣ j)
    (S₁ : ∃ ε : ℂ, ε * ε = 1 ∧ ∀ j, mu θ K j ≠ 0 → ¬ ℓ₁ ∣ j → θ ^ (j * a) = ε)
    (S₂ : ∃ ε : ℂ, ε * ε = 1 ∧ ∀ j, mu θ K j ≠ 0 → ¬ ℓ₂ ∣ j → θ ^ (j * b) = ε)
    {k₁ k₂ : Fin m} (hk₁ : ind K k₁ ≠ ind K (k₁ + fe m (m / ℓ₁)))
    (hk₂ : ind K k₂ ≠ ind K (k₂ + fe m (m / ℓ₂)))
    (hc : k₁.val ≡ k₂.val [MOD Nat.gcd a b]) : False := by
  obtain ⟨ε₁, hε₁, hS₁⟩ := S₁
  obtain ⟨ε₂, hε₂, hS₂⟩ := S₂
  have hM : ∀ x, ind K x - ind K (x + fe m (m / ℓ₁)) =
      ind K (x + fe m (m / ℓ₂)) - ind K (x + fe m (m / ℓ₂) + fe m (m / ℓ₁)) := by
    intro x
    have := shift_rel hθ K (fe m (m / ℓ₁)) (fe m (m / ℓ₂)) (ε := 1) (by norm_num)
      (fun j hj => by
        by_cases h : ℓ₁ ∣ j.val
        · exact Or.inl (root_one hθ (dvd_of_prime_dvd hℓ₁m h))
        · exact Or.inr (root_one hθ (dvd_of_prime_dvd hℓ₂m (CM _ hj h)))) x
    rw [one_mul] at this
    exact this
  have h1 := shift_rel hθ K (fe m (m / ℓ₁)) (fe m a) hε₁
    (fun j hj => by
      by_cases h : ℓ₁ ∣ j.val
      · exact Or.inl (root_one hθ (dvd_of_prime_dvd hℓ₁m h))
      · right
        rw [pow_fe hθ.pow_eq_one]
        exact hS₁ _ hj h)
  have h2 := shift_rel hθ K (fe m (m / ℓ₂)) (fe m b) hε₂
    (fun j hj => by
      by_cases h : ℓ₂ ∣ j.val
      · exact Or.inl (root_one hθ (dvd_of_prime_dvd hℓ₂m h))
      · right
        rw [pow_fe hθ.pow_eq_one]
        exact hS₂ _ hj h)
  exact pair_false ha hb (left_ne_zero_of_mul_eq_one hε₁) (left_ne_zero_of_mul_eq_one hε₂)
    hM h1 h2 hk₁ hk₂ hc

end VT.Comp

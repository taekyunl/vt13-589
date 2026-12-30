import VTArithGalois

/-! Lemma triples: prescribed gcd classes for j₁, j₂, j₁ + j₂ + 1, prime power by prime
power and the Chinese remainder theorem. -/
noncomputable section
namespace VT.Comp
open Finset

/-- The local condition at a prime ℓ on the three gcd classes: ℓ does not divide all three,
and for ℓ = 2 an odd number of them is odd. -/
def LC (ℓ h₁ h₂ h₃ : ℕ) : Prop :=
  ¬ (ℓ ∣ h₁ ∧ ℓ ∣ h₂ ∧ ℓ ∣ h₃) ∧ (ℓ = 2 → (h₁ + h₂ + h₃) % 2 = 1)

/-- Numbers y₁, y₂, y₁ + y₂ + 1 in the gcd classes of h₁, h₂, h₃ modulo M. -/
def TP (M h₁ h₂ h₃ : ℕ) : Prop :=
  ∃ y₁ y₂ : ℕ, Nat.gcd y₁ M = Nat.gcd h₁ M ∧ Nat.gcd y₂ M = Nat.gcd h₂ M ∧
    Nat.gcd (y₁ + y₂ + 1) M = Nat.gcd h₃ M

theorem tp_prime_pow {ℓ k : ℕ} (hℓ : ℓ.Prime) (hk : 0 < k) {h₁ h₂ h₃ : ℕ}
    (hc : LC ℓ h₁ h₂ h₃) : TP (ℓ ^ k) h₁ h₂ h₃ := by
  obtain ⟨hn3, h2⟩ := hc
  have hL0 : 0 < ℓ ^ k := pow_pos hℓ.pos k
  have hℓL : ℓ ∣ ℓ ^ k := dvd_pow_self ℓ hk.ne'
  have hL2 : 2 ≤ ℓ ^ k := le_trans hℓ.two_le (Nat.le_self_pow hk.ne' ℓ)
  have cop : ∀ y, ¬ ℓ ∣ y → Nat.gcd y (ℓ ^ k) = 1 := fun y hy =>
    Nat.Coprime.pow_right k (Nat.coprime_comm.mp ((Nat.Prime.coprime_iff_not_dvd hℓ).mpr hy))
  have gG : ∀ h, Nat.gcd (Nat.gcd h (ℓ ^ k)) (ℓ ^ k) = Nat.gcd h (ℓ ^ k) := fun h =>
    Nat.gcd_eq_left (Nat.gcd_dvd_right h (ℓ ^ k))
  have Gpos : ∀ h, 0 < Nat.gcd h (ℓ ^ k) := fun h => Nat.gcd_pos_of_pos_right h hL0
  have Gle : ∀ h, Nat.gcd h (ℓ ^ k) ≤ ℓ ^ k := fun h => Nat.le_of_dvd hL0 (Nat.gcd_dvd_right h _)
  have Gdvd : ∀ h, ℓ ∣ h → ℓ ∣ Nat.gcd h (ℓ ^ k) := fun h hh => Nat.dvd_gcd hh hℓL
  have addL : ∀ x, Nat.gcd (ℓ ^ k + x) (ℓ ^ k) = Nat.gcd x (ℓ ^ k) := fun x =>
    Nat.gcd_self_add_left (ℓ ^ k) x
  have not1 : ¬ ℓ ∣ 1 := hℓ.not_dvd_one
  have not2 : ℓ ≠ 2 → ¬ ℓ ∣ 2 := fun hne hd =>
    hne ((Nat.prime_dvd_prime_iff_eq hℓ Nat.prime_two).mp hd)
  by_cases d1 : ℓ ∣ h₁ <;> by_cases d2 : ℓ ∣ h₂ <;> by_cases d3 : ℓ ∣ h₃
  · exact absurd ⟨d1, d2, d3⟩ hn3
  · -- ℓ divides h₁, h₂ only
    refine ⟨Nat.gcd h₁ (ℓ ^ k), Nat.gcd h₂ (ℓ ^ k), gG h₁, gG h₂, ?_⟩
    rw [cop h₃ d3]
    apply cop
    intro hd
    exact not1 ((Nat.dvd_add_right (dvd_add (Gdvd _ d1) (Gdvd _ d2))).mp hd)
  · -- ℓ divides h₁, h₃ only
    have e : Nat.gcd h₁ (ℓ ^ k) + (ℓ ^ k + Nat.gcd h₃ (ℓ ^ k) - Nat.gcd h₁ (ℓ ^ k) - 1) + 1 =
        ℓ ^ k + Nat.gcd h₃ (ℓ ^ k) := by
      have := Gle h₁; have := Gpos h₃; omega
    refine ⟨Nat.gcd h₁ (ℓ ^ k), ℓ ^ k + Nat.gcd h₃ (ℓ ^ k) - Nat.gcd h₁ (ℓ ^ k) - 1, gG h₁, ?_, ?_⟩
    · rw [cop h₂ d2]
      apply cop
      intro hd
      have h3 : ℓ ∣ ℓ ^ k + Nat.gcd h₃ (ℓ ^ k) := dvd_add hℓL (Gdvd _ d3)
      rw [← e, add_comm (Nat.gcd h₁ (ℓ ^ k))] at h3
      exact not1 ((Nat.dvd_add_right (dvd_add hd (Gdvd _ d1))).mp h3)
    · rw [e, addL, gG]
  · -- ℓ divides h₁ only
    have hne : ℓ ≠ 2 := by
      rintro rfl
      have := h2 rfl
      omega
    refine ⟨Nat.gcd h₁ (ℓ ^ k), 1, gG h₁, ?_, ?_⟩
    · rw [Nat.gcd_one_left, cop h₂ d2]
    · rw [cop h₃ d3]
      apply cop
      intro hd
      rw [add_assoc] at hd
      exact not2 hne ((Nat.dvd_add_right (Gdvd _ d1)).mp hd)
  · -- ℓ divides h₂, h₃ only
    have e : (ℓ ^ k + Nat.gcd h₃ (ℓ ^ k) - Nat.gcd h₂ (ℓ ^ k) - 1) + Nat.gcd h₂ (ℓ ^ k) + 1 =
        ℓ ^ k + Nat.gcd h₃ (ℓ ^ k) := by
      have := Gle h₂; have := Gpos h₃; omega
    refine ⟨ℓ ^ k + Nat.gcd h₃ (ℓ ^ k) - Nat.gcd h₂ (ℓ ^ k) - 1, Nat.gcd h₂ (ℓ ^ k), ?_, gG h₂, ?_⟩
    · rw [cop h₁ d1]
      apply cop
      intro hd
      have h3 : ℓ ∣ ℓ ^ k + Nat.gcd h₃ (ℓ ^ k) := dvd_add hℓL (Gdvd _ d3)
      rw [← e] at h3
      exact not1 ((Nat.dvd_add_right (dvd_add hd (Gdvd _ d2))).mp h3)
    · rw [e, addL, gG]
  · -- ℓ divides h₂ only
    have hne : ℓ ≠ 2 := by
      rintro rfl
      have := h2 rfl
      omega
    refine ⟨1, Nat.gcd h₂ (ℓ ^ k), ?_, gG h₂, ?_⟩
    · rw [Nat.gcd_one_left, cop h₁ d1]
    · rw [cop h₃ d3]
      apply cop
      intro hd
      rw [show 1 + Nat.gcd h₂ (ℓ ^ k) + 1 = Nat.gcd h₂ (ℓ ^ k) + 2 by ring] at hd
      exact not2 hne ((Nat.dvd_add_right (Gdvd _ d2)).mp hd)
  · -- ℓ divides h₃ only
    have hne : ℓ ≠ 2 := by
      rintro rfl
      have := h2 rfl
      omega
    have e : 1 + (ℓ ^ k + Nat.gcd h₃ (ℓ ^ k) - 2) + 1 = ℓ ^ k + Nat.gcd h₃ (ℓ ^ k) := by
      omega
    refine ⟨1, ℓ ^ k + Nat.gcd h₃ (ℓ ^ k) - 2, ?_, ?_, ?_⟩
    · rw [Nat.gcd_one_left, cop h₁ d1]
    · rw [cop h₂ d2]
      apply cop
      intro hd
      have h3 : ℓ ∣ ℓ ^ k + Nat.gcd h₃ (ℓ ^ k) := dvd_add hℓL (Gdvd _ d3)
      rw [← e, show 1 + (ℓ ^ k + Nat.gcd h₃ (ℓ ^ k) - 2) + 1 =
        (ℓ ^ k + Nat.gcd h₃ (ℓ ^ k) - 2) + 2 by ring] at h3
      exact not2 hne ((Nat.dvd_add_right hd).mp h3)
    · rw [e, addL, gG]
  · -- ℓ divides none
    have e : 1 + (ℓ - 1) + 1 = ℓ + 1 := by have := hℓ.two_le; omega
    refine ⟨1, ℓ - 1, ?_, ?_, ?_⟩
    · rw [Nat.gcd_one_left, cop h₁ d1]
    · rw [cop h₂ d2]
      apply cop
      have := hℓ.two_le
      exact Nat.not_dvd_of_pos_of_lt (by omega) (by omega)
    · rw [cop h₃ d3, e]
      apply cop
      intro hd
      exact not1 ((Nat.dvd_add_right (dvd_refl ℓ)).mp hd)

theorem tp_all (M : ℕ) : M ≠ 0 → ∀ h₁ h₂ h₃ : ℕ,
    (∀ ℓ, ℓ.Prime → ℓ ∣ M → LC ℓ h₁ h₂ h₃) → TP M h₁ h₂ h₃ := by
  induction M using Nat.recOnPosPrimePosCoprime with
  | prime_pow p n hp hn =>
    intro _ h₁ h₂ h₃ hc
    exact tp_prime_pow hp hn (hc p hp (dvd_pow_self p hn.ne'))
  | zero => intro h; exact absurd rfl h
  | one => intro _ h₁ h₂ h₃ _; exact ⟨0, 0, by simp⟩
  | coprime a b ha hb hab iha ihb =>
    intro _ h₁ h₂ h₃ hc
    obtain ⟨y₁, y₂, e₁, e₂, e₃⟩ := iha (by omega) h₁ h₂ h₃
      (fun ℓ hℓ hd => hc ℓ hℓ (dvd_mul_of_dvd_left hd b))
    obtain ⟨z₁, z₂, f₁, f₂, f₃⟩ := ihb (by omega) h₁ h₂ h₃
      (fun ℓ hℓ hd => hc ℓ hℓ (dvd_mul_of_dvd_right hd a))
    obtain ⟨Y₁, hY₁a, hY₁b⟩ := Nat.chineseRemainder hab y₁ z₁
    obtain ⟨Y₂, hY₂a, hY₂b⟩ := Nat.chineseRemainder hab y₂ z₂
    refine ⟨Y₁, Y₂, ?_, ?_, ?_⟩
    · rw [Nat.Coprime.gcd_mul _ hab, Nat.Coprime.gcd_mul _ hab, hY₁a.gcd_eq, hY₁b.gcd_eq, e₁, f₁]
    · rw [Nat.Coprime.gcd_mul _ hab, Nat.Coprime.gcd_mul _ hab, hY₂a.gcd_eq, hY₂b.gcd_eq, e₂, f₂]
    · rw [Nat.Coprime.gcd_mul _ hab, Nat.Coprime.gcd_mul _ hab,
        ((hY₁a.add hY₂a).add_right 1).gcd_eq, ((hY₁b.add hY₂b).add_right 1).gcd_eq, e₃, f₃]

variable {m : ℕ} [NeZero m]

/-- Lemma triples: three nonvanishing frequencies whose gcd classes satisfy the local
conditions at every prime of m give property (P3). -/
theorem triple {θ : ℂ} (hθ : IsPrimitiveRoot θ m) (K : Finset (Fin m)) {h₁ h₂ h₃ : ℕ}
    (w₁ : mu θ K h₁ ≠ 0) (w₂ : mu θ K h₂ ≠ 0) (w₃ : mu θ K h₃ ≠ 0)
    (hc : ∀ ℓ, ℓ.Prime → ℓ ∣ m → LC ℓ h₁ h₂ h₃) :
    ∃ j₁ j₂ : ℕ, mu θ K j₁ * mu θ K j₂ * mu θ K (j₁ + j₂ + 1) ≠ 0 := by
  obtain ⟨y₁, y₂, e₁, e₂, e₃⟩ := tp_all m (NeZero.ne m) h₁ h₂ h₃ hc
  exact ⟨y₁, y₂, mul_ne_zero (mul_ne_zero (mu_orbit hθ K e₁.symm w₁)
    (mu_orbit hθ K e₂.symm w₂)) (mu_orbit hθ K e₃.symm w₃)⟩

end VT.Comp

import VTArithTriple
import VTArithFourier

/-! Proposition P3 (subsection "Arithmetic of the two properties"): under each of the
conditions (i)-(iv) on m, every aperiodic K has property (P3), in the form
μ_K(j₁) μ_K(j₂) μ_K(j₁ + j₂ + 1) ≠ 0 for some j₁, j₂. -/
noncomputable section
namespace VT.Comp
open Finset VT.Grade

theorem three_primes {m : ℕ} (hm1 : 1 < m) (hc : m.primeFactors.card ≤ 3) :
    ∃ p q r, p ∈ m.primeFactors ∧ q ∈ m.primeFactors ∧ r ∈ m.primeFactors ∧
      ∀ ℓ ∈ m.primeFactors, ℓ = p ∨ ℓ = q ∨ ℓ = r := by
  have hne : m.primeFactors.Nonempty := Nat.nonempty_primeFactors.mpr hm1
  have h0 : 0 < m.primeFactors.card := Finset.card_pos.mpr hne
  have hcases : m.primeFactors.card = 1 ∨ m.primeFactors.card = 2 ∨
      m.primeFactors.card = 3 := by omega
  rcases hcases with h | h | h
  · obtain ⟨a, ha⟩ := Finset.card_eq_one.mp h
    rw [ha]
    exact ⟨a, a, a, by simp, by simp, by simp, fun ℓ hℓ => by simp at hℓ; simp [hℓ]⟩
  · obtain ⟨x, y, _, hxy⟩ := Finset.card_eq_two.mp h
    rw [hxy]
    exact ⟨x, y, y, by simp, by simp, by simp, fun ℓ hℓ => by simp at hℓ; tauto⟩
  · obtain ⟨x, y, z, _, _, _, hxyz⟩ := Finset.card_eq_three.mp h
    rw [hxyz]
    exact ⟨x, y, z, by simp, by simp, by simp, fun ℓ hℓ => by simp at hℓ; tauto⟩

theorem prime_mul3_dvd {a b c j : ℕ} (ha : a.Prime) (hb : b.Prime) (hc : c.Prime)
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) (h1 : a ∣ j) (h2 : b ∣ j) (h3 : c ∣ j) :
    a * b * c ∣ j :=
  Nat.Coprime.mul_dvd_of_dvd_of_dvd
    (Nat.Coprime.mul_left ((Nat.coprime_primes ha hc).mpr hac) ((Nat.coprime_primes hb hc).mpr hbc))
    (Nat.Coprime.mul_dvd_of_dvd_of_dvd ((Nat.coprime_primes ha hb).mpr hab) h1 h2) h3

section
variable {m : ℕ} [NeZero m]

theorem mem_pf {ℓ : ℕ} (hℓ : ℓ.Prime) (hℓm : ℓ ∣ m) : ℓ ∈ m.primeFactors :=
  Nat.mem_primeFactors.mpr ⟨hℓ, hℓm, NeZero.ne m⟩

/-- Condition (i): m odd with at most three prime factors. -/
theorem case_i {θ : ℂ} (hθ : IsPrimitiveRoot θ m) (hm1 : 1 < m) {K : Finset (Fin m)}
    (hap : ¬ Periodic K) (hodd : Odd m) (hc : m.primeFactors.card ≤ 3) :
    ∃ j₁ j₂ : ℕ, mu θ K j₁ * mu θ K j₂ * mu θ K (j₁ + j₂ + 1) ≠ 0 := by
  obtain ⟨p, q, r, hp, hq, hr, hall⟩ := three_primes hm1 hc
  obtain ⟨gp, wp, np⟩ := exists_witness hθ hap (Nat.prime_of_mem_primeFactors hp)
    (Nat.dvd_of_mem_primeFactors hp)
  obtain ⟨gq, wq, nq⟩ := exists_witness hθ hap (Nat.prime_of_mem_primeFactors hq)
    (Nat.dvd_of_mem_primeFactors hq)
  obtain ⟨gr, wr, nr⟩ := exists_witness hθ hap (Nat.prime_of_mem_primeFactors hr)
    (Nat.dvd_of_mem_primeFactors hr)
  refine triple hθ K wp wq wr (fun ℓ hℓ hℓm => ⟨?_, ?_⟩)
  · rcases hall ℓ (mem_pf hℓ hℓm) with rfl | rfl | rfl
    · exact fun h => np h.1
    · exact fun h => nq h.2.1
    · exact fun h => nr h.2.2
  · rintro rfl
    have := Nat.odd_iff.mp hodd
    omega

/-- Condition (iii): m even with at most three prime factors. -/
theorem case_iii {θ : ℂ} (hθ : IsPrimitiveRoot θ m) (hm1 : 1 < m) {K : Finset (Fin m)}
    (hap : ¬ Periodic K) (heven : Even m) (hc : m.primeFactors.card ≤ 3) :
    ∃ j₁ j₂ : ℕ, mu θ K j₁ * mu θ K j₂ * mu θ K (j₁ + j₂ + 1) ≠ 0 := by
  obtain ⟨p₀, q₀, r₀, hp₀, hq₀, hr₀, hall₀⟩ := three_primes hm1 hc
  have h2m : 2 ∣ m := even_iff_two_dvd.mp heven
  obtain ⟨p, q, hp, hq, hall⟩ : ∃ p q, p ∈ m.primeFactors ∧ q ∈ m.primeFactors ∧
      ∀ ℓ ∈ m.primeFactors, ℓ = 2 ∨ ℓ = p ∨ ℓ = q := by
    rcases hall₀ 2 (mem_pf Nat.prime_two h2m) with h | h | h
    · exact ⟨q₀, r₀, hq₀, hr₀, fun ℓ hℓ => by rcases hall₀ ℓ hℓ with h' | h' | h' <;> omega⟩
    · exact ⟨p₀, r₀, hp₀, hr₀, fun ℓ hℓ => by rcases hall₀ ℓ hℓ with h' | h' | h' <;> omega⟩
    · exact ⟨p₀, q₀, hp₀, hq₀, fun ℓ hℓ => by rcases hall₀ ℓ hℓ with h' | h' | h' <;> omega⟩
  obtain ⟨g2, w2, n2⟩ := exists_witness hθ hap Nat.prime_two h2m
  obtain ⟨gp, wp, np⟩ := exists_witness hθ hap (Nat.prime_of_mem_primeFactors hp)
    (Nat.dvd_of_mem_primeFactors hp)
  obtain ⟨gq, wq, nq⟩ := exists_witness hθ hap (Nat.prime_of_mem_primeFactors hq)
    (Nat.dvd_of_mem_primeFactors hq)
  have chk : ∀ x y : ℕ, (∀ ℓ ∈ m.primeFactors, ℓ = 2 ∨ ℓ = x ∨ ℓ = y) →
      ∀ h₁ h₂ h₃, mu θ K h₁ ≠ 0 → mu θ K h₂ ≠ 0 → mu θ K h₃ ≠ 0 →
      (h₁ + h₂ + h₃) % 2 = 1 → ¬ (x ∣ h₁ ∧ x ∣ h₂ ∧ x ∣ h₃) → ¬ (y ∣ h₁ ∧ y ∣ h₂ ∧ y ∣ h₃) →
      ∃ j₁ j₂ : ℕ, mu θ K j₁ * mu θ K j₂ * mu θ K (j₁ + j₂ + 1) ≠ 0 := by
    intro x y hxy h₁ h₂ h₃ w₁ w₂ w₃ ho hnx hny
    refine triple hθ K w₁ w₂ w₃ (fun ℓ hℓ hℓm => ⟨?_, fun _ => ho⟩)
    rcases hxy ℓ (mem_pf hℓ hℓm) with rfl | rfl | rfl
    · intro h
      omega
    · exact hnx
    · exact hny
  have caseB : ∀ x y gx gy, (∀ ℓ ∈ m.primeFactors, ℓ = 2 ∨ ℓ = x ∨ ℓ = y) →
      mu θ K gx ≠ 0 → ¬ x ∣ gx → mu θ K gy ≠ 0 → ¬ y ∣ gy →
      (∀ o, mu θ K o ≠ 0 → o % 2 = 1 → x ∣ o) →
      ∃ j₁ j₂ : ℕ, mu θ K j₁ * mu θ K j₂ * mu θ K (j₁ + j₂ + 1) ≠ 0 := by
    intro x y gx gy hxy wx nx wy ny hB
    have ex : gx % 2 = 0 := by
      by_contra h
      exact nx (hB gx wx (by omega))
    by_cases hB1 : ∃ o, mu θ K o ≠ 0 ∧ o % 2 = 1 ∧ ¬ y ∣ o
    · obtain ⟨o, wo, oo, no⟩ := hB1
      exact chk x y hxy o gx gx wo wx wx (by omega) (fun h => nx h.2.1) (fun h => no h.1)
    · have ey : gy % 2 = 0 := by
        by_contra h
        exact hB1 ⟨gy, wy, by omega, ny⟩
      exact chk x y hxy g2 gx gy w2 wx wy (by omega) (fun h => nx h.2.1) (fun h => ny h.2.2)
  by_cases hA : (∃ o, mu θ K o ≠ 0 ∧ o % 2 = 1 ∧ ¬ p ∣ o) ∧
      (∃ o, mu θ K o ≠ 0 ∧ o % 2 = 1 ∧ ¬ q ∣ o)
  · obtain ⟨⟨op, wop, oop, nop⟩, ⟨oq, woq, ooq, noq⟩⟩ := hA
    exact chk p q hall op oq oq wop woq woq (by omega) (fun h => nop h.1) (fun h => noq h.2.1)
  · rw [not_and_or] at hA
    rcases hA with hB | hB
    · exact caseB p q gp gq hall wp np wq nq
        (fun o wo oo => by by_contra h; exact hB ⟨o, wo, oo, h⟩)
    · exact caseB q p gq gp (fun ℓ hℓ => by rcases hall ℓ hℓ with h | h | h <;> tauto)
        wq nq wp np (fun o wo oo => by by_contra h; exact hB ⟨o, wo, oo, h⟩)

/-- Condition (ii): m = pqrs, four distinct odd primes. -/
theorem case_ii {θ : ℂ} (hθ : IsPrimitiveRoot θ m) {K : Finset (Fin m)} (hap : ¬ Periodic K)
    {p q r s : ℕ} (hp : p.Prime) (hq : q.Prime) (hr : r.Prime) (hs : s.Prime)
    (hpo : Odd p) (hqo : Odd q) (hro : Odd r) (hso : Odd s)
    (hpq : p ≠ q) (hpr : p ≠ r) (hps : p ≠ s) (hqr : q ≠ r) (hqs : q ≠ s) (hrs : r ≠ s)
    (hm : m = p * q * r * s) :
    ∃ j₁ j₂ : ℕ, mu θ K j₁ * mu θ K j₂ * mu θ K (j₁ + j₂ + 1) ≠ 0 := by
  by_contra hgoal
  have hpm : p ∣ m := ⟨q * r * s, by rw [hm]; ring⟩
  have hqm : q ∣ m := ⟨p * r * s, by rw [hm]; ring⟩
  have hrm : r ∣ m := ⟨p * q * s, by rw [hm]; ring⟩
  have hsm : s ∣ m := ⟨p * q * r, by rw [hm]; ring⟩
  have hmo : m % 2 = 1 := by
    rw [hm]
    exact Nat.odd_iff.mp (((hpo.mul hqo).mul hro).mul hso)
  have hall : ∀ ℓ, ℓ.Prime → ℓ ∣ m → ℓ = p ∨ ℓ = q ∨ ℓ = r ∨ ℓ = s := by
    intro ℓ hℓ hd
    rw [hm] at hd
    rcases (Nat.Prime.dvd_mul hℓ).mp hd with hd | hd
    · rcases (Nat.Prime.dvd_mul hℓ).mp hd with hd | hd
      · rcases (Nat.Prime.dvd_mul hℓ).mp hd with hd | hd
        · exact Or.inl ((Nat.prime_dvd_prime_iff_eq hℓ hp).mp hd)
        · exact Or.inr (Or.inl ((Nat.prime_dvd_prime_iff_eq hℓ hq).mp hd))
      · exact Or.inr (Or.inr (Or.inl ((Nat.prime_dvd_prime_iff_eq hℓ hr).mp hd)))
    · exact Or.inr (Or.inr (Or.inr ((Nat.prime_dvd_prime_iff_eq hℓ hs).mp hd)))
  have NT : ∀ x y z, mu θ K x ≠ 0 → mu θ K y ≠ 0 → mu θ K z ≠ 0 →
      ¬ (p ∣ x ∧ p ∣ y ∧ p ∣ z) → ¬ (q ∣ x ∧ q ∣ y ∧ q ∣ z) → ¬ (r ∣ x ∧ r ∣ y ∧ r ∣ z) →
      ¬ (s ∣ x ∧ s ∣ y ∧ s ∣ z) → False := by
    intro x y z wx wy wz h1 h2 h3 h4
    apply hgoal
    refine triple hθ K wx wy wz (fun ℓ hℓ hℓm => ⟨?_, fun h => by subst h; omega⟩)
    rcases hall ℓ hℓ hℓm with rfl | rfl | rfl | rfl <;> assumption
  obtain ⟨gp, wp, np⟩ := exists_witness hθ hap hp hpm
  obtain ⟨gq, wq, nq⟩ := exists_witness hθ hap hq hqm
  obtain ⟨gr, wr, nr⟩ := exists_witness hθ hap hr hrm
  obtain ⟨gs, ws, ns⟩ := exists_witness hθ hap hs hsm
  have Sp : ∀ j, mu θ K j ≠ 0 → ¬ p ∣ j → q ∣ j ∧ r ∣ j ∧ s ∣ j := by
    intro j wj hj
    refine ⟨?_, ?_, ?_⟩
    · by_contra h
      exact NT j gr gs wj wr ws (fun h' => hj h'.1) (fun h' => h h'.1) (fun h' => nr h'.2.1)
        (fun h' => ns h'.2.2)
    · by_contra h
      exact NT j gq gs wj wq ws (fun h' => hj h'.1) (fun h' => nq h'.2.1) (fun h' => h h'.1)
        (fun h' => ns h'.2.2)
    · by_contra h
      exact NT j gq gr wj wq wr (fun h' => hj h'.1) (fun h' => nq h'.2.1) (fun h' => nr h'.2.2)
        (fun h' => h h'.1)
  have Sq : ∀ j, mu θ K j ≠ 0 → ¬ q ∣ j → p ∣ j ∧ r ∣ j ∧ s ∣ j := by
    intro j wj hj
    refine ⟨?_, ?_, ?_⟩
    · by_contra h
      exact NT j gr gs wj wr ws (fun h' => h h'.1) (fun h' => hj h'.1) (fun h' => nr h'.2.1)
        (fun h' => ns h'.2.2)
    · by_contra h
      exact NT j gp gs wj wp ws (fun h' => np h'.2.1) (fun h' => hj h'.1) (fun h' => h h'.1)
        (fun h' => ns h'.2.2)
    · by_contra h
      exact NT j gp gr wj wp wr (fun h' => np h'.2.1) (fun h' => hj h'.1) (fun h' => nr h'.2.2)
        (fun h' => h h'.1)
  obtain ⟨k₀, hk₀⟩ := exists_moved hap hp hpm
  obtain ⟨k₁, hk₁⟩ := exists_moved hap hq hqm
  refine gen_pair hθ K hpm hqm hpm hqm (fun j hj hpj => (Sp j hj hpj).1)
    ⟨1, by norm_num, fun j hj hpj => ?_⟩ ⟨1, by norm_num, fun j hj hqj => ?_⟩ hk₀ hk₁ ?_
  · obtain ⟨h1, h2, h3⟩ := Sp j hj hpj
    rw [hθ.pow_eq_one_iff_dvd]
    obtain ⟨t, rfl⟩ := prime_mul3_dvd hq hr hs hqr hqs hrs h1 h2 h3
    exact ⟨t, by rw [hm]; ring⟩
  · obtain ⟨h1, h2, h3⟩ := Sq j hj hqj
    rw [hθ.pow_eq_one_iff_dvd]
    obtain ⟨t, rfl⟩ := prime_mul3_dvd hp hr hs hpr hps hrs h1 h2 h3
    exact ⟨t, by rw [hm]; ring⟩
  · rw [Nat.Coprime.gcd_eq_one ((Nat.coprime_primes hp hq).mpr hpq)]
    exact Nat.modEq_one

omit [NeZero m] in
/-- The sign rule for condition (iv): the frequencies not divisible by ℓ all have the same
parity, so translation by 2ℓ acts on them by one sign. -/
theorem iv_S {θ : ℂ} (hθ : IsPrimitiveRoot θ m) (K : Finset (Fin m)) {a ℓ ℓ' ℓ'' : ℕ}
    (ha : a = 1 ∨ a = 2) (hm : m = 2 ^ a * ℓ * ℓ' * ℓ'')
    (hℓ' : ℓ'.Prime) (hℓ'' : ℓ''.Prime) (h2ℓ' : ℓ' ≠ 2) (h2ℓ'' : ℓ'' ≠ 2) (hne : ℓ' ≠ ℓ'')
    (CM : ∀ j, mu θ K j ≠ 0 → ¬ ℓ ∣ j → ℓ' ∣ j ∧ ℓ'' ∣ j)
    (C2 : ∀ o e, mu θ K o ≠ 0 → mu θ K e ≠ 0 → o % 2 = 1 → e % 2 = 0 → ¬ ℓ ∣ o →
      ¬ ℓ ∣ e → False) :
    ∃ ε : ℂ, ε * ε = 1 ∧ ∀ j, mu θ K j ≠ 0 → ¬ ℓ ∣ j → θ ^ (j * (2 * ℓ)) = ε := by
  by_cases hE : ∃ e, mu θ K e ≠ 0 ∧ e % 2 = 0 ∧ ¬ ℓ ∣ e
  · obtain ⟨e, we, he2, heℓ⟩ := hE
    refine ⟨1, one_mul 1, fun j wj hj => ?_⟩
    have hj2 : 2 ∣ j := by
      by_contra h
      exact C2 j e wj we (by omega) he2 hj heℓ
    obtain ⟨h1, h2⟩ := CM j wj hj
    obtain ⟨t, rfl⟩ := prime_mul3_dvd Nat.prime_two hℓ' hℓ'' (Ne.symm h2ℓ') (Ne.symm h2ℓ'')
      hne hj2 h1 h2
    rw [hθ.pow_eq_one_iff_dvd, hm]
    rcases ha with rfl | rfl
    · exact ⟨2 * t, by ring⟩
    · exact ⟨t, by ring⟩
  · have hsq : θ ^ (2 * ℓ * ℓ' * ℓ'') * θ ^ (2 * ℓ * ℓ' * ℓ'') = 1 := by
      rw [← pow_add, hθ.pow_eq_one_iff_dvd, hm]
      rcases ha with rfl | rfl
      · exact ⟨2, by ring⟩
      · exact ⟨1, by ring⟩
    refine ⟨θ ^ (2 * ℓ * ℓ' * ℓ''), hsq, fun j wj hj => ?_⟩
    have hj2 : j % 2 = 1 := by
      by_contra h
      exact hE ⟨j, wj, by omega, hj⟩
    obtain ⟨h1, h2⟩ := CM j wj hj
    obtain ⟨t, rfl⟩ := Nat.Coprime.mul_dvd_of_dvd_of_dvd
      ((Nat.coprime_primes hℓ' hℓ'').mpr hne) h1 h2
    have ht : t % 2 = 1 := by
      by_contra h
      have h2t : 2 ∣ t := by omega
      have : 2 ∣ ℓ' * ℓ'' * t := Dvd.dvd.mul_left h2t _
      omega
    obtain ⟨u, rfl⟩ : ∃ u, t = 2 * u + 1 := ⟨t / 2, by omega⟩
    rw [show ℓ' * ℓ'' * (2 * u + 1) * (2 * ℓ) =
        (2 * ℓ * ℓ' * ℓ'' + 2 * ℓ * ℓ' * ℓ'') * u + 2 * ℓ * ℓ' * ℓ'' by ring,
      pow_add, pow_mul, pow_add, hsq, one_pow, one_mul]

theorem gcd_two_mul {x y : ℕ} (hx : x.Prime) (hy : y.Prime) (hxy : x ≠ y) :
    Nat.gcd (2 * x) (2 * y) = 2 := by
  rw [Nat.gcd_mul_left, Nat.Coprime.gcd_eq_one ((Nat.coprime_primes hx hy).mpr hxy)]

/-- Condition (iv): m = 2^a pqr with a ∈ {1, 2} and distinct odd primes p, q, r. -/
theorem case_iv {θ : ℂ} (hθ : IsPrimitiveRoot θ m) {K : Finset (Fin m)} (hap : ¬ Periodic K)
    {a p q r : ℕ} (ha : a = 1 ∨ a = 2) (hp : p.Prime) (hq : q.Prime) (hr : r.Prime)
    (hpo : Odd p) (hqo : Odd q) (hro : Odd r) (hpq : p ≠ q) (hpr : p ≠ r) (hqr : q ≠ r)
    (hm : m = 2 ^ a * p * q * r) :
    ∃ j₁ j₂ : ℕ, mu θ K j₁ * mu θ K j₂ * mu θ K (j₁ + j₂ + 1) ≠ 0 := by
  by_contra hgoal
  have h2p : p ≠ 2 := by rintro rfl; have := Nat.odd_iff.mp hpo; omega
  have h2q : q ≠ 2 := by rintro rfl; have := Nat.odd_iff.mp hqo; omega
  have h2r : r ≠ 2 := by rintro rfl; have := Nat.odd_iff.mp hro; omega
  obtain ⟨c, hc⟩ : ∃ c, 2 ^ a = 2 * c := ⟨2 ^ (a - 1), by rcases ha with rfl | rfl <;> norm_num⟩
  have h2m : 2 ∣ m := ⟨c * p * q * r, by rw [hm, hc]; ring⟩
  have hpm : p ∣ m := ⟨2 ^ a * q * r, by rw [hm]; ring⟩
  have hqm : q ∣ m := ⟨2 ^ a * p * r, by rw [hm]; ring⟩
  have hrm : r ∣ m := ⟨2 ^ a * p * q, by rw [hm]; ring⟩
  have h2pm : 2 * p ∣ m := ⟨c * q * r, by rw [hm, hc]; ring⟩
  have h2qm : 2 * q ∣ m := ⟨c * p * r, by rw [hm, hc]; ring⟩
  have h2rm : 2 * r ∣ m := ⟨c * p * q, by rw [hm, hc]; ring⟩
  have hall : ∀ ℓ, ℓ.Prime → ℓ ∣ m → ℓ = 2 ∨ ℓ = p ∨ ℓ = q ∨ ℓ = r := by
    intro ℓ hℓ hd
    rw [hm] at hd
    rcases (Nat.Prime.dvd_mul hℓ).mp hd with hd | hd
    · rcases (Nat.Prime.dvd_mul hℓ).mp hd with hd | hd
      · rcases (Nat.Prime.dvd_mul hℓ).mp hd with hd | hd
        · exact Or.inl ((Nat.prime_dvd_prime_iff_eq hℓ Nat.prime_two).mp (hℓ.dvd_of_dvd_pow hd))
        · exact Or.inr (Or.inl ((Nat.prime_dvd_prime_iff_eq hℓ hp).mp hd))
      · exact Or.inr (Or.inr (Or.inl ((Nat.prime_dvd_prime_iff_eq hℓ hq).mp hd)))
    · exact Or.inr (Or.inr (Or.inr ((Nat.prime_dvd_prime_iff_eq hℓ hr).mp hd)))
  have NT : ∀ x y z, mu θ K x ≠ 0 → mu θ K y ≠ 0 → mu θ K z ≠ 0 → (x + y + z) % 2 = 1 →
      ¬ (p ∣ x ∧ p ∣ y ∧ p ∣ z) → ¬ (q ∣ x ∧ q ∣ y ∧ q ∣ z) → ¬ (r ∣ x ∧ r ∣ y ∧ r ∣ z) →
      False := by
    intro x y z wx wy wz ho h1 h2 h3
    apply hgoal
    refine triple hθ K wx wy wz (fun ℓ hℓ hℓm => ⟨?_, fun _ => ho⟩)
    rcases hall ℓ hℓ hℓm with rfl | rfl | rfl | rfl
    · intro h
      omega
    · exact h1
    · exact h2
    · exact h3
  obtain ⟨g2, w2, n2⟩ := exists_witness hθ hap Nat.prime_two h2m
  obtain ⟨gp, wp, np⟩ := exists_witness hθ hap hp hpm
  obtain ⟨gq, wq, nq⟩ := exists_witness hθ hap hq hqm
  obtain ⟨gr, wr, nr⟩ := exists_witness hθ hap hr hrm
  have H2 : ∀ x y, mu θ K x ≠ 0 → mu θ K y ≠ 0 → ¬ (p ∣ x ∧ p ∣ y) → ¬ (q ∣ x ∧ q ∣ y) →
      ¬ (r ∣ x ∧ r ∣ y) → False := by
    intro x y wx wy h1 h2 h3
    by_cases hx : x % 2 = 1
    · exact NT x y y wx wy wy (by omega) (fun h => h1 ⟨h.1, h.2.1⟩) (fun h => h2 ⟨h.1, h.2.1⟩)
        (fun h => h3 ⟨h.1, h.2.1⟩)
    · by_cases hy : y % 2 = 1
      · exact NT x x y wx wx wy (by omega) (fun h => h1 ⟨h.1, h.2.2⟩)
          (fun h => h2 ⟨h.1, h.2.2⟩) (fun h => h3 ⟨h.1, h.2.2⟩)
      · exact NT x y g2 wx wy w2 (by omega) (fun h => h1 ⟨h.1, h.2.1⟩)
          (fun h => h2 ⟨h.1, h.2.1⟩) (fun h => h3 ⟨h.1, h.2.1⟩)
  have CMp : ∀ j, mu θ K j ≠ 0 → ¬ p ∣ j → q ∣ j ∧ r ∣ j := fun j wj hj =>
    ⟨by_contra fun h => H2 j gr wj wr (fun h' => hj h'.1) (fun h' => h h'.1) (fun h' => nr h'.2),
     by_contra fun h => H2 j gq wj wq (fun h' => hj h'.1) (fun h' => nq h'.2) (fun h' => h h'.1)⟩
  have CMq : ∀ j, mu θ K j ≠ 0 → ¬ q ∣ j → p ∣ j ∧ r ∣ j := fun j wj hj =>
    ⟨by_contra fun h => H2 j gr wj wr (fun h' => h h'.1) (fun h' => hj h'.1) (fun h' => nr h'.2),
     by_contra fun h => H2 j gp wj wp (fun h' => np h'.2) (fun h' => hj h'.1) (fun h' => h h'.1)⟩
  have CMr : ∀ j, mu θ K j ≠ 0 → ¬ r ∣ j → p ∣ j ∧ q ∣ j := fun j wj hj =>
    ⟨by_contra fun h => H2 j gq wj wq (fun h' => h h'.1) (fun h' => nq h'.2) (fun h' => hj h'.1),
     by_contra fun h => H2 j gp wj wp (fun h' => np h'.2) (fun h' => h h'.1) (fun h' => hj h'.1)⟩
  have C2p : ∀ o e, mu θ K o ≠ 0 → mu θ K e ≠ 0 → o % 2 = 1 → e % 2 = 0 → ¬ p ∣ o →
      ¬ p ∣ e → False := by
    intro o e wo we ho he no ne
    by_cases hs : (gq + gr) % 2 = 0
    · exact NT o gq gr wo wq wr (by omega) (fun h => no h.1) (fun h => nq h.2.1)
        (fun h => nr h.2.2)
    · exact NT e gq gr we wq wr (by omega) (fun h => ne h.1) (fun h => nq h.2.1)
        (fun h => nr h.2.2)
  have C2q : ∀ o e, mu θ K o ≠ 0 → mu θ K e ≠ 0 → o % 2 = 1 → e % 2 = 0 → ¬ q ∣ o →
      ¬ q ∣ e → False := by
    intro o e wo we ho he no ne
    by_cases hs : (gp + gr) % 2 = 0
    · exact NT o gp gr wo wp wr (by omega) (fun h => np h.2.1) (fun h => no h.1)
        (fun h => nr h.2.2)
    · exact NT e gp gr we wp wr (by omega) (fun h => np h.2.1) (fun h => ne h.1)
        (fun h => nr h.2.2)
  have C2r : ∀ o e, mu θ K o ≠ 0 → mu θ K e ≠ 0 → o % 2 = 1 → e % 2 = 0 → ¬ r ∣ o →
      ¬ r ∣ e → False := by
    intro o e wo we ho he no ne
    by_cases hs : (gp + gq) % 2 = 0
    · exact NT o gp gq wo wp wq (by omega) (fun h => np h.2.1) (fun h => nq h.2.2)
        (fun h => no h.1)
    · exact NT e gp gq we wp wq (by omega) (fun h => np h.2.1) (fun h => nq h.2.2)
        (fun h => ne h.1)
  have Sp := iv_S hθ K ha hm hq hr h2q h2r hqr CMp C2p
  have Sq := iv_S hθ K ha (by rw [hm]; ring : m = 2 ^ a * q * p * r) hp hr h2p h2r hpr CMq C2q
  have Sr := iv_S hθ K ha (by rw [hm]; ring : m = 2 ^ a * r * p * q) hp hq h2p h2q hpq CMr C2r
  obtain ⟨kp, hkp⟩ := exists_moved hap hp hpm
  obtain ⟨kq, hkq⟩ := exists_moved hap hq hqm
  obtain ⟨kr, hkr⟩ := exists_moved hap hr hrm
  have hpar : kp.val % 2 = kq.val % 2 ∨ kp.val % 2 = kr.val % 2 ∨ kq.val % 2 = kr.val % 2 := by
    omega
  rcases hpar with h | h | h
  · refine gen_pair hθ K hpm hqm h2pm h2qm (fun j hj hpj => (CMp j hj hpj).1) Sp Sq hkp hkq ?_
    rw [gcd_two_mul hp hq hpq]
    exact h
  · refine gen_pair hθ K hpm hrm h2pm h2rm (fun j hj hpj => (CMp j hj hpj).2) Sp Sr hkp hkr ?_
    rw [gcd_two_mul hp hr hpr]
    exact h
  · refine gen_pair hθ K hqm hrm h2qm h2rm (fun j hj hqj => (CMq j hj hqj).2) Sq Sr hkq hkr ?_
    rw [gcd_two_mul hq hr hqr]
    exact h

end

set_option linter.unusedVariables false in
/-- Proposition P3: under each of the conditions (i)-(iv), every aperiodic vanishing set has
property (P3). The vanishing hypothesis `hv` is not needed in this form. -/
theorem P3_of_cond {m : ℕ} [NeZero m] {θ : ℂ} (hθ : IsPrimitiveRoot θ m) (hm1 : 1 < m)
    (hm : VT.CompCond m) (K : Finset (Fin m)) (hv : mu θ K 1 = 0) (hap : ¬ Periodic K) :
    ∃ j₁ j₂ : ℕ, mu θ K j₁ * mu θ K j₂ * mu θ K (j₁ + j₂ + 1) ≠ 0 := by
  rcases hm with ⟨hodd, hc⟩ |
      ⟨p, q, r, s, hp, hq, hr, hs, hpo, hqo, hro, hso, hpq, hpr, hps, hqr, hqs, hrs, hm⟩ |
      ⟨heven, hc⟩ | ⟨a, p, q, r, ha, hp, hq, hr, hpo, hqo, hro, hpq, hpr, hqr, hm⟩
  · exact case_i hθ hm1 hap hodd hc
  · exact case_ii hθ hap hp hq hr hs hpo hqo hro hso hpq hpr hps hqr hqs hrs hm
  · exact case_iii hθ hm1 hap heven hc
  · exact case_iv hθ hap ha hp hq hr hpo hqo hro hpq hpr hqr hm

end VT.Comp

#print axioms VT.Comp.P3_of_cond

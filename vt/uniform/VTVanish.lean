import Mathlib

/-! Vanishing sums of distinct m-th roots of unity, when m is a prime
power or a product of two distinct primes. Such a set is invariant under
translation by m/r for a prime r dividing its size. -/
noncomputable section
namespace VT.Grade
open Finset Polynomial

variable {m : ℕ} [NeZero m]

/-- The residue of d as an element of Fin m. -/
def fe (m : ℕ) [NeZero m] (d : ℕ) : Fin m := ⟨d % m, Nat.mod_lt _ (Nat.pos_of_neZero m)⟩

@[simp] theorem fe_val (d : ℕ) : (fe m d).val = d % m := rfl

theorem fe_add (a b : ℕ) : fe m (a + b) = fe m a + fe m b := by
  apply Fin.ext
  simp [fe, Fin.val_add, Nat.add_mod]

theorem fe_self (k : Fin m) : fe m k.val = k :=
  Fin.ext (Nat.mod_eq_of_lt k.isLt)

theorem pow_mod_eq {θ : ℂ} (hθ : θ ^ m = 1) (a : ℕ) : θ ^ (a % m) = θ ^ a := by
  conv_rhs => rw [← Nat.mod_add_div a m, pow_add, pow_mul, hθ, one_pow, mul_one]

theorem pow_congr {θ : ℂ} (hθ : θ ^ m = 1) {a b : ℕ} (h : a ≡ b [MOD m]) : θ ^ a = θ ^ b := by
  rw [← pow_mod_eq hθ a, ← pow_mod_eq hθ b]
  exact congrArg _ h

/-- Discrete Fourier coefficients on Fin m. -/
def tr (θ : ℂ) (f : Fin m → ℂ) (j : Fin m) : ℂ := ∑ k, f k * θ ^ (j.val * k.val)

theorem tr_shift {θ : ℂ} (hθ : θ ^ m = 1) (f : Fin m → ℂ) (D j : Fin m) :
    tr θ (fun k => f (k + D)) j * θ ^ (j.val * D.val) = tr θ f j := by
  unfold tr
  rw [sum_mul]
  have e : ∀ k : Fin m, f (k + D) * θ ^ (j.val * k.val) * θ ^ (j.val * D.val) =
      f (k + D) * θ ^ (j.val * (k + D).val) := by
    intro k
    rw [mul_assoc, ← pow_add, ← mul_add, Fin.val_add]
    congr 1
    exact pow_congr hθ (Nat.ModEq.mul_left _ (Nat.mod_modEq _ _).symm)
  simp_rw [e]
  exact Equiv.sum_comp (Equiv.addRight D) (fun k => f k * θ ^ (j.val * k.val))

theorem orth {θ : ℂ} (hθ : IsPrimitiveRoot θ m) (k l : Fin m) :
    ∑ j : Fin m, θ ^ (j.val * k.val) * (θ ^ (j.val * l.val))⁻¹ =
      if k = l then (m : ℂ) else 0 := by
  have hθ0 : θ ≠ 0 := hθ.ne_zero (NeZero.ne m)
  have e : ∀ j : Fin m, θ ^ (j.val * k.val) * (θ ^ (j.val * l.val))⁻¹ =
      (θ ^ k.val * (θ ^ l.val)⁻¹) ^ j.val := by
    intro j
    rw [mul_pow, inv_pow, ← pow_mul, ← pow_mul, mul_comm k.val, mul_comm l.val]
  simp_rw [e]
  rw [Fin.sum_univ_eq_sum_range (fun j => (θ ^ k.val * (θ ^ l.val)⁻¹) ^ j) m]
  split_ifs with h
  · subst h
    rw [mul_inv_cancel₀ (pow_ne_zero _ hθ0)]
    simp
  · have hz1 : θ ^ k.val * (θ ^ l.val)⁻¹ ≠ 1 := by
      intro h1
      apply h
      rw [mul_inv_eq_one₀ (pow_ne_zero _ hθ0)] at h1
      exact Fin.ext (hθ.pow_inj k.isLt l.isLt h1)
    have hzm : (θ ^ k.val * (θ ^ l.val)⁻¹) ^ m = 1 := by
      rw [mul_pow, inv_pow, ← pow_mul, ← pow_mul, mul_comm k.val, mul_comm l.val, pow_mul,
        pow_mul, hθ.pow_eq_one, one_pow, one_pow, inv_one, mul_one]
    have hg := geom_sum_mul (θ ^ k.val * (θ ^ l.val)⁻¹) m
    rw [hzm, sub_self] at hg
    exact (mul_eq_zero.mp hg).resolve_right (sub_ne_zero.mpr hz1)

theorem tr_inj {θ : ℂ} (hθ : IsPrimitiveRoot θ m) {f : Fin m → ℂ}
    (h : ∀ j, tr θ f j = 0) : f = 0 := by
  funext l
  have hsum : ∑ j : Fin m, tr θ f j * (θ ^ (j.val * l.val))⁻¹ = (m : ℂ) * f l := by
    unfold tr
    simp_rw [sum_mul]
    rw [sum_comm]
    simp_rw [mul_assoc, ← mul_sum, orth hθ]
    simp [mul_comm]
  have h0 : ∑ j : Fin m, tr θ f j * (θ ^ (j.val * l.val))⁻¹ = 0 := by simp [h]
  rw [h0] at hsum
  have hm : (m : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne m)
  simpa [hm] using hsum.symm

/-- A vanishing sum stays vanishing under every Galois conjugation. -/
theorem conj_vanish {θ : ℂ} (hθ : IsPrimitiveRoot θ m) (K : Finset (Fin m))
    (h : ∑ k ∈ K, θ ^ k.val = 0) {j : ℕ} (hj : j.Coprime m) :
    ∑ k ∈ K, θ ^ (j * k.val) = 0 := by
  have hm : 0 < m := Nat.pos_of_neZero m
  let P : ℚ[X] := ∑ k ∈ K, X ^ k.val
  have hP : aeval θ P = 0 := by simp [P, h]
  have hd : minpoly ℚ θ ∣ P := minpoly.dvd ℚ θ hP
  have hθj : IsPrimitiveRoot (θ ^ j) m := hθ.pow_of_coprime j hj
  rw [← cyclotomic_eq_minpoly_rat hθ hm, cyclotomic_eq_minpoly_rat hθj hm] at hd
  obtain ⟨Q, hQ⟩ := hd
  have hz : aeval (θ ^ j) P = 0 := by rw [hQ, map_mul, minpoly.aeval, zero_mul]
  simpa [P, pow_mul] using hz

def ind (K : Finset (Fin m)) (k : Fin m) : ℂ := if k ∈ K then 1 else 0

theorem tr_ind (θ : ℂ) (K : Finset (Fin m)) (j : Fin m) :
    tr θ (ind K) j = ∑ k ∈ K, θ ^ (j.val * k.val) := by
  simp [tr, ind]

theorem ind_eq_iff (K : Finset (Fin m)) (k l : Fin m) :
    ind K k = ind K l ↔ (k ∈ K ↔ l ∈ K) := by
  unfold ind
  split_ifs with h1 h2 h2 <;> simp [h1, h2]

theorem tr_unit {θ : ℂ} (hθ : IsPrimitiveRoot θ m) (K : Finset (Fin m))
    (h : ∑ k ∈ K, θ ^ k.val = 0) {j : Fin m} (hj : j.val.Coprime m) : tr θ (ind K) j = 0 := by
  rw [tr_ind]
  exact conj_vanish hθ K h hj

theorem tr_sub (θ : ℂ) (f g : Fin m → ℂ) (j : Fin m) :
    tr θ (fun k => f k - g k) j = tr θ f j - tr θ g j := by
  simp [tr, sub_mul, sum_sub_distrib]

/-- Prime power case: the set is periodic with period m/p. -/
theorem pp_case {θ : ℂ} (hθ : IsPrimitiveRoot θ m) {p e : ℕ} (hp : p.Prime)
    (hm : m = p ^ (e+1)) (K : Finset (Fin m)) (h : ∑ k ∈ K, θ ^ k.val = 0) (k : Fin m) :
    ind K k = ind K (k + fe m (p ^ e)) := by
  set D : Fin m := fe m (p ^ e)
  have hDv : D.val = p ^ e := by
    simp only [D, fe_val]
    apply Nat.mod_eq_of_lt
    rw [hm, pow_succ]
    have h1 := hp.one_lt
    have h2 := pow_pos hp.pos e
    nlinarith
  have hne (j : Fin m) : θ ^ (j.val * D.val) ≠ 0 := pow_ne_zero _ (hθ.ne_zero (NeZero.ne m))
  let g : Fin m → ℂ := fun k => ind K k - ind K (k + D)
  have hg : g = 0 := by
    apply tr_inj hθ
    intro j
    have hs := tr_shift hθ.pow_eq_one (ind K) D j
    have hsplit : tr θ g j = tr θ (ind K) j - tr θ (fun k => ind K (k + D)) j :=
      tr_sub θ (ind K) (fun k => ind K (k + D)) j
    by_cases hj : j.val.Coprime m
    · have h0 : tr θ (ind K) j = 0 := tr_unit hθ K h hj
      have h1 : tr θ (fun k => ind K (k + D)) j = 0 := by
        rw [h0] at hs
        exact (mul_eq_zero.mp hs).resolve_right (hne j)
      rw [hsplit, h0, h1, sub_zero]
    · have key : ∀ x : ℕ, x.Coprime (p ^ (e+1)) → x.Coprime m := fun x hx => hm ▸ hx
      have hpj : p ∣ j.val := by
        by_contra hpj
        exact hj (key _ (Nat.Coprime.pow_right _ ((Nat.Prime.coprime_iff_not_dvd hp).mpr hpj).symm))
      have h1 : θ ^ (j.val * D.val) = 1 := by
        rw [hθ.pow_eq_one_iff_dvd, hDv]
        obtain ⟨t, ht⟩ := hpj
        rw [ht, hm, pow_succ]
        exact ⟨t, by ring⟩
      rw [h1, mul_one] at hs
      rw [hsplit, hs, sub_self]
  have := congrFun hg k
  simpa [g, sub_eq_zero] using this

/-- A set invariant under translation by d, where m = r d, has size divisible by r. -/
theorem card_dvd_of_shift {r d : ℕ} (hm : m = r * d) (K : Finset (Fin m))
    (hK : ∀ k : Fin m, k ∈ K ↔ k + fe m d ∈ K) : r ∣ K.card := by
  let F : ℕ → ℕ := fun x => if fe m x ∈ K then 1 else 0
  have hF : ∀ x, F (x + d) = F x := by
    intro x
    simp only [F, fe_add, ← hK]
  have hFi : ∀ i x, F (d * i + x) = F x := by
    intro i
    induction i with
    | zero => intro x; simp
    | succ i ih =>
      intro x
      rw [show d * (i+1) + x = (d * i + x) + d by ring, hF, ih]
  have hsum : ∀ i, ∑ x ∈ range (d * i), F x = i * ∑ x ∈ range d, F x := by
    intro i
    induction i with
    | zero => simp
    | succ i ih =>
      rw [show d * (i+1) = d * i + d by ring, sum_range_add, ih]
      simp_rw [hFi]
      ring
  have hcard : K.card = ∑ x ∈ range m, F x := by
    rw [← Fin.sum_univ_eq_sum_range F m]
    simp only [F, fe_self]
    rw [sum_boole]
    simp
  rw [hcard, hm, mul_comm r d, hsum r]
  exact dvd_mul_right _ _

/-- Two distinct primes: the set is periodic with period p or with period q. -/
theorem pq_case {θ : ℂ} (hθ : IsPrimitiveRoot θ m) {p q : ℕ} (hp : p.Prime) (hq : q.Prime)
    (hpq : p ≠ q) (hm : m = p * q) (K : Finset (Fin m)) (h : ∑ k ∈ K, θ ^ k.val = 0) :
    (∀ k, ind K k = ind K (k + fe m p)) ∨ (∀ k, ind K k = ind K (k + fe m q)) := by
  set P : Fin m := fe m p
  set Q : Fin m := fe m q
  have hθm : θ ^ m = 1 := hθ.pow_eq_one
  have hne (x : ℕ) : θ ^ x ≠ 0 := pow_ne_zero _ (hθ.ne_zero (NeZero.ne m))
  let f := ind K
  let u : Fin m → ℂ := fun k => f k - f (k + P) - f (k + Q) + f (k + P + Q)
  have hu : u = 0 := by
    apply tr_inj hθ
    intro j
    have sP := tr_shift hθm f P j
    have sQ := tr_shift hθm f Q j
    have sPQ := tr_shift hθm f (P + Q) j
    have hPQ : θ ^ (j.val * (P + Q).val) = θ ^ (j.val * P.val) * θ ^ (j.val * Q.val) := by
      rw [← pow_add, ← mul_add, Fin.val_add]
      exact pow_congr hθm (Nat.ModEq.mul_left _ (Nat.mod_modEq _ _))
    have hsum : tr θ u j * (θ ^ (j.val * P.val) * θ ^ (j.val * Q.val)) =
        tr θ f j * ((θ ^ (j.val * P.val) - 1) * (θ ^ (j.val * Q.val) - 1)) := by
      have e : tr θ u j = tr θ f j - tr θ (fun k => f (k + P)) j - tr θ (fun k => f (k + Q)) j +
          tr θ (fun k => f (k + (P + Q))) j := by
        simp only [tr, u, add_assoc, ← sum_sub_distrib, ← sum_add_distrib, sub_mul, add_mul]
      rw [hPQ] at sPQ
      rw [e]
      linear_combination (-(θ ^ (j.val * Q.val))) * sP + (-(θ ^ (j.val * P.val))) * sQ + sPQ
    by_cases hj : j.val.Coprime m
    · rw [show tr θ f j = 0 from tr_unit hθ K h hj, zero_mul] at hsum
      exact (mul_eq_zero.mp hsum).resolve_right (mul_ne_zero (hne _) (hne _))
    · have key : ∀ x : ℕ, x.Coprime (p * q) → x.Coprime m := fun x hx => hm ▸ hx
      have hdiv : p ∣ j.val ∨ q ∣ j.val := by
        by_contra hc
        push Not at hc
        exact hj (key _ (Nat.Coprime.mul_right
          ((Nat.Prime.coprime_iff_not_dvd hp).mpr hc.1).symm
          ((Nat.Prime.coprime_iff_not_dvd hq).mpr hc.2).symm))
      have h1p := hp.one_lt
      have h1q := hq.one_lt
      have hPv : P.val = p := Nat.mod_eq_of_lt (by rw [hm]; nlinarith)
      have hQv : Q.val = q := Nat.mod_eq_of_lt (by rw [hm]; nlinarith)
      have hz : (θ ^ (j.val * P.val) - 1) * (θ ^ (j.val * Q.val) - 1) = 0 := by
        rcases hdiv with ⟨t, ht⟩ | ⟨t, ht⟩
        · have : θ ^ (j.val * Q.val) = 1 := by
            rw [hθ.pow_eq_one_iff_dvd, hQv, ht, hm]
            exact ⟨t, by ring⟩
          rw [this, sub_self, mul_zero]
        · have : θ ^ (j.val * P.val) = 1 := by
            rw [hθ.pow_eq_one_iff_dvd, hPv, ht, hm]
            exact ⟨t, by ring⟩
          rw [this, sub_self, zero_mul]
      rw [hz, mul_zero] at hsum
      exact (mul_eq_zero.mp hsum).resolve_right (mul_ne_zero (hne _) (hne _))
  have hu0 (k : Fin m) : f k - f (k + P) - f (k + Q) + f (k + P + Q) = 0 := congrFun hu k
  -- the p-difference is invariant under the q-shift and conversely
  have hDP (k : Fin m) : f k - f (k + P) = f (k + Q) - f (k + Q + P) := by
    have := hu0 k
    rw [add_right_comm k P Q] at this
    linear_combination this
  have hDQ (k : Fin m) : f k - f (k + Q) = f (k + P) - f (k + P + Q) := by
    have := hu0 k
    linear_combination this
  have iterP : ∀ t k, f (k + fe m (q * t)) - f (k + fe m (q * t) + P) = f k - f (k + P) := by
    intro t
    induction t with
    | zero => intro k; simp [fe, add_zero]
    | succ t ih =>
      intro k
      rw [show q * (t+1) = q * t + q by ring, fe_add, ← add_assoc, ← hDP, ih]
  have iterQ : ∀ t k, f (k + fe m (p * t)) - f (k + fe m (p * t) + Q) = f k - f (k + Q) := by
    intro t
    induction t with
    | zero => intro k; simp [fe, add_zero]
    | succ t ih =>
      intro k
      rw [show p * (t+1) = p * t + p by ring, fe_add, ← add_assoc, ← hDQ, ih]
  by_contra hcon
  push Not at hcon
  obtain ⟨⟨k0, hk0⟩, ⟨k1, hk1⟩⟩ := hcon
  have hk0' : f k0 - f (k0 + P) ≠ 0 := sub_ne_zero.mpr hk0
  have hk1' : f k1 - f (k1 + Q) ≠ 0 := sub_ne_zero.mpr hk1
  have hco : q.Coprime p := (Nat.coprime_primes hq hp).mpr (Ne.symm hpq)
  obtain ⟨x, hx0, hx1⟩ := Nat.chineseRemainder hco k0.val k1.val
  set y := x + m with hy
  have hy0 : y ≡ k0.val [MOD q] := by
    have : m ≡ 0 [MOD q] := Nat.modEq_zero_iff_dvd.mpr ⟨p, by rw [hm, mul_comm]⟩
    simpa using hx0.add this
  have hy1 : y ≡ k1.val [MOD p] := by
    have : m ≡ 0 [MOD p] := Nat.modEq_zero_iff_dvd.mpr ⟨q, hm⟩
    simpa using hx1.add this
  have hle0 : k0.val ≤ y := by have := k0.isLt; omega
  have hle1 : k1.val ≤ y := by have := k1.isLt; omega
  obtain ⟨t0, ht0⟩ := (Nat.modEq_iff_dvd' hle0).mp hy0.symm
  obtain ⟨t1, ht1⟩ := (Nat.modEq_iff_dvd' hle1).mp hy1.symm
  have hk0e : fe m y = k0 + fe m (q * t0) := by
    rw [← fe_self k0, ← fe_add, ← ht0, Nat.add_sub_cancel' hle0]
  have hk1e : fe m y = k1 + fe m (p * t1) := by
    rw [← fe_self k1, ← fe_add, ← ht1, Nat.add_sub_cancel' hle1]
  set k := fe m y
  have a1 : f k - f (k + P) ≠ 0 := by rw [hk0e, iterP]; exact hk0'
  have a2 : f k - f (k + Q) ≠ 0 := by rw [hk1e, iterQ]; exact hk1'
  have a3 := hu0 k
  simp only [f, ind] at a1 a2 a3
  revert a1 a2 a3
  split_ifs <;> norm_num

/-- Classification of vanishing 0/1 sums of m-th roots of unity. -/
theorem vanish_shift {θ : ℂ} (hθ : IsPrimitiveRoot θ m)
    (hsize : (∃ p e, p.Prime ∧ m = p ^ (e+1)) ∨
      ∃ p q, p.Prime ∧ q.Prime ∧ p ≠ q ∧ m = p * q)
    (K : Finset (Fin m)) (h : ∑ k ∈ K, θ ^ k.val = 0) :
    ∃ r d : ℕ, r.Prime ∧ m = r * d ∧ (∀ k : Fin m, k ∈ K ↔ k + fe m d ∈ K) ∧ r ∣ K.card := by
  rcases hsize with ⟨p, e, hp, hm⟩ | ⟨p, q, hp, hq, hpq, hm⟩
  · have hK : ∀ k : Fin m, k ∈ K ↔ k + fe m (p ^ e) ∈ K :=
      fun k => (ind_eq_iff K _ _).mp (pp_case hθ hp hm K h k)
    have hmr : m = p * p ^ e := by rw [hm, pow_succ, mul_comm]
    exact ⟨p, p ^ e, hp, hmr, hK, card_dvd_of_shift hmr K hK⟩
  · rcases pq_case hθ hp hq hpq hm K h with hP | hQ
    · have hK : ∀ k : Fin m, k ∈ K ↔ k + fe m p ∈ K :=
        fun k => (ind_eq_iff K _ _).mp (hP k)
      have hmr : m = q * p := by rw [hm, mul_comm]
      exact ⟨q, p, hq, hmr, hK, card_dvd_of_shift hmr K hK⟩
    · have hK : ∀ k : Fin m, k ∈ K ↔ k + fe m q ∈ K :=
        fun k => (ind_eq_iff K _ _).mp (hQ k)
      exact ⟨p, q, hp, hm, hK, card_dvd_of_shift hm K hK⟩

end VT.Grade

#print axioms VT.Grade.vanish_shift

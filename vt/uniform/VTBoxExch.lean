import VTExchange

/-! Exchange lemma for multisets of residues, odd modulus, at most five modes.

Two disjoint multisets I, J of residues mod n (n odd) with the same size k ≤ 5, the same
sum mod n and the same sum of n-th roots of unity are empty. Let s, t be the multisets of
roots. The power sum p₁ agrees by hypothesis. The power sum p₂ agrees because the Galois
automorphism ζ ↦ ζ² of ℚ(ζ) exists for odd n, so e₁ and e₂ agree (Newton). The product e_k
agrees by the index sums. Since all roots have modulus one, e_{k-i} = e_k · conj e_i, so every
e_j with j ≤ k agrees when k ≤ 5. Then s and t are the root multisets of the same monic
polynomial, so s = t, hence I = J, and disjointness forces I = 0.

A version for count vectors a, b : Fin n → ℕ follows. -/
noncomputable section
namespace VT.Box
open Polynomial

/-! ### Elementary symmetric functions of a multiset -/

section esymm
variable {R : Type*} [CommRing R]

theorem esymm_zero' (s : Multiset R) : s.esymm 0 = 1 := by
  simp [Multiset.esymm]

theorem esymm_one' (s : Multiset R) : s.esymm 1 = s.sum := by
  simp [Multiset.esymm, Multiset.powersetCard_one, Multiset.map_map]

theorem esymm_card (s : Multiset R) : s.esymm (Multiset.card s) = s.prod := by
  simp [Multiset.esymm]

theorem esymm_of_lt (s : Multiset R) {k : ℕ} (h : Multiset.card s < k) : s.esymm k = 0 := by
  simp [Multiset.esymm, Multiset.powersetCard_eq_empty _ h]

theorem esymm_cons_succ (a : R) (s : Multiset R) (k : ℕ) :
    (a ::ₘ s).esymm (k + 1) = s.esymm (k + 1) + a * s.esymm k := by
  simp [Multiset.esymm, Multiset.powersetCard_cons, Multiset.map_map, Multiset.prod_cons,
    Multiset.sum_map_mul_left]

/-- Newton's identity in degree two: 2 e₂ = p₁² - p₂. -/
theorem esymm_two_newton (s : Multiset R) :
    2 * s.esymm 2 = s.sum ^ 2 - (s.map (· ^ 2)).sum := by
  induction s using Multiset.induction with
  | empty => simp [Multiset.esymm]
  | cons a s ih =>
    rw [show (a ::ₘ s).esymm 2 = s.esymm 2 + a * s.esymm 1 from esymm_cons_succ a s 1,
      esymm_one', Multiset.sum_cons, Multiset.map_cons, Multiset.sum_cons]
    linear_combination ih

end esymm

/-- For a multiset of complex numbers of modulus one, e_i = e_k · conj e_j whenever
i + j = k is the size. -/
theorem esymm_conj (s : Multiset ℂ) (hs : ∀ x ∈ s, x * (starRingEnd ℂ) x = 1) :
    ∀ i j : ℕ, i + j = Multiset.card s →
      s.esymm i = s.prod * (starRingEnd ℂ) (s.esymm j) := by
  induction s using Multiset.induction with
  | empty =>
    intro i j hij
    rw [Multiset.card_zero] at hij
    obtain rfl : i = 0 := by omega
    obtain rfl : j = 0 := by omega
    simp [esymm_zero']
  | cons a s ih =>
    have ha : a * (starRingEnd ℂ) a = 1 := hs a (Multiset.mem_cons_self a s)
    have ih' := ih (fun x hx => hs x (Multiset.mem_cons_of_mem hx))
    intro i j hij
    rw [Multiset.card_cons] at hij
    rw [Multiset.prod_cons]
    cases j with
    | zero =>
      obtain rfl : i = Multiset.card s + 1 := by omega
      have h := esymm_card (a ::ₘ s)
      rw [Multiset.card_cons, Multiset.prod_cons] at h
      rw [h, esymm_zero', map_one, mul_one]
    | succ j =>
      cases i with
      | zero =>
        have hj : j = Multiset.card s := by omega
        subst hj
        rw [esymm_zero', esymm_cons_succ, esymm_of_lt s (k := Multiset.card s + 1) (by omega),
          esymm_card, zero_add, map_mul]
        have h0 := ih' 0 (Multiset.card s) (by simp)
        rw [esymm_zero', esymm_card] at h0
        linear_combination h0 - (s.prod * (starRingEnd ℂ) s.prod) * ha
      | succ i =>
        rw [esymm_cons_succ, esymm_cons_succ, map_add, map_mul]
        have h1 := ih' i (j + 1) (by omega)
        have h2 := ih' (i + 1) j (by omega)
        linear_combination h2 + a * h1 - (s.prod * (starRingEnd ℂ) (s.esymm j)) * ha

/-- Two multisets of the same size with the same elementary symmetric functions are equal. -/
theorem eq_of_esymm (s t : Multiset ℂ) (hc : Multiset.card s = Multiset.card t)
    (h : ∀ k, s.esymm k = t.esymm k) : s = t := by
  have hP : (s.map fun x => X - C x).prod = (t.map fun x => X - C x).prod := by
    ext k
    by_cases hk : k ≤ Multiset.card s
    · rw [Multiset.prod_X_sub_C_coeff s hk, Multiset.prod_X_sub_C_coeff t (hc ▸ hk), hc, h]
    · rw [coeff_eq_zero_of_natDegree_lt, coeff_eq_zero_of_natDegree_lt]
      · rw [natDegree_multiset_prod_X_sub_C_eq_card]; omega
      · rw [natDegree_multiset_prod_X_sub_C_eq_card]; omega
  have := congrArg Polynomial.roots hP
  rwa [roots_multiset_prod_X_sub_C, roots_multiset_prod_X_sub_C] at this

/-- Multisets of modulus-one complex numbers of size at most 2L+1 with the same product and
the same e_i for i ≤ L are equal. -/
theorem eq_of_low_esymm (s t : Multiset ℂ) (hs : ∀ x ∈ s, x * (starRingEnd ℂ) x = 1)
    (ht : ∀ x ∈ t, x * (starRingEnd ℂ) x = 1) (hc : Multiset.card s = Multiset.card t)
    (hp : s.prod = t.prod) (L : ℕ) (hL : Multiset.card s ≤ 2 * L + 1)
    (hlow : ∀ i ≤ L, s.esymm i = t.esymm i) : s = t := by
  apply eq_of_esymm s t hc
  intro k
  by_cases hk : k ≤ L
  · exact hlow k hk
  by_cases hk' : Multiset.card s < k
  · rw [esymm_of_lt s hk', esymm_of_lt t (hc ▸ hk')]
  · have e1 := esymm_conj s hs k (Multiset.card s - k) (by omega)
    have e2 := esymm_conj t ht k (Multiset.card s - k) (by omega)
    rw [e1, e2, hp, hlow _ (by omega)]

/-! ### The exchange lemma -/

variable {n : ℕ}

theorem prod_map_pow_val (ζ : ℂ) (I : Multiset (Fin n)) :
    (I.map fun i => ζ ^ i.val).prod = ζ ^ (I.map Fin.val).sum := by
  induction I using Multiset.induction with
  | empty => simp
  | cons a s ih => simp [ih, pow_add]

/-- The Galois step: for odd n the automorphism ζ ↦ ζ² carries an equality of two sums of
n-th roots of unity to the equality of the sums of their squares. -/
theorem sum_sq_eq [NeZero n] (hn : Odd n) {ζ : ℂ} (hζ : IsPrimitiveRoot ζ n) {I J : Multiset (Fin n)}
    (hμ : (I.map fun i => ζ ^ i.val).sum = (J.map fun j => ζ ^ j.val).sum) :
    ((I.map fun i => ζ ^ i.val).map (· ^ 2)).sum =
      ((J.map fun j => ζ ^ j.val).map (· ^ 2)).sum := by
  have hn0 : 0 < n := Nat.pos_of_neZero n
  let P : ℚ[X] := (I.map fun i => (X : ℚ[X]) ^ i.val).sum - (J.map fun j => (X : ℚ[X]) ^ j.val).sum
  have hP : aeval ζ P = 0 := by
    simp only [P, map_sub, map_multiset_sum, Multiset.map_map, Function.comp_def, map_pow,
      aeval_X]
    rw [sub_eq_zero]
    exact hμ
  have hd2 : minpoly ℚ ζ ∣ P := minpoly.dvd ℚ ζ hP
  have h2 : Nat.Coprime 2 n := Nat.coprime_two_left.mpr hn
  have hζ2 : IsPrimitiveRoot (ζ ^ 2) n := hζ.pow_of_coprime 2 h2
  rw [← cyclotomic_eq_minpoly_rat hζ hn0, cyclotomic_eq_minpoly_rat hζ2 hn0] at hd2
  obtain ⟨Q, hQ⟩ := hd2
  have hz : aeval (ζ ^ 2) P = 0 := by rw [hQ, map_mul, minpoly.aeval, zero_mul]
  simp only [P, map_sub, map_multiset_sum, Multiset.map_map, Function.comp_def, map_pow,
    aeval_X] at hz
  have e : ∀ i : Fin n, (ζ ^ i.val) ^ 2 = (ζ ^ 2) ^ i.val := fun i => by
    rw [← pow_mul, ← pow_mul, mul_comm]
  simp only [Multiset.map_map, Function.comp_def, e]
  exact sub_eq_zero.mp hz

/-- Exchange lemma: two disjoint multisets of at most five residues mod an odd n with the
same size, the same sum mod n and the same sum of n-th roots of unity are empty. -/
theorem exchange_multiset {n : ℕ} [NeZero n] (hn : Odd n) {ζ : ℂ} (hζ : IsPrimitiveRoot ζ n)
    {I J : Multiset (Fin n)} (hd : Disjoint I J) (hc : Multiset.card I = Multiset.card J)
    (h5 : Multiset.card I ≤ 5)
    (hs : (I.map Fin.val).sum ≡ (J.map Fin.val).sum [MOD n])
    (hμ : (I.map fun i => ζ ^ i.val).sum = (J.map fun j => ζ ^ j.val).sum) : I = 0 := by
  have hfi : Function.Injective (fun i : Fin n => ζ ^ i.val) :=
    fun a b h => VT.Comp.root_inj hζ h
  have hunit : ∀ K : Multiset (Fin n), ∀ x ∈ K.map (fun i => ζ ^ i.val),
      x * (starRingEnd ℂ) x = 1 := by
    intro K x hx
    obtain ⟨i, _, rfl⟩ := Multiset.mem_map.mp hx
    rw [VT.Comp.conj_root hζ, mul_inv_cancel₀ (pow_ne_zero _ (hζ.ne_zero (NeZero.ne n)))]
  have hprod : (I.map fun i => ζ ^ i.val).prod = (J.map fun j => ζ ^ j.val).prod := by
    rw [prod_map_pow_val, prod_map_pow_val]
    exact VT.Grade.pow_congr hζ.pow_eq_one hs
  have hp2 := sum_sq_eq hn hζ hμ
  have heq : I.map (fun i => ζ ^ i.val) = J.map (fun j => ζ ^ j.val) := by
    refine eq_of_low_esymm _ _ (hunit I) (hunit J) (by simp [hc]) hprod 2
      (by simp only [Multiset.card_map]; omega) ?_
    intro i hi
    interval_cases i
    · rw [esymm_zero', esymm_zero']
    · rw [esymm_one', esymm_one']
      exact hμ
    · have a := esymm_two_newton (I.map fun i => ζ ^ i.val)
      have b := esymm_two_newton (J.map fun j => ζ ^ j.val)
      have h2 : (2 : ℂ) * (I.map fun i => ζ ^ i.val).esymm 2 =
          2 * (J.map fun j => ζ ^ j.val).esymm 2 := by
        rw [a, b, hμ, hp2]
      exact mul_left_cancel₀ two_ne_zero h2
  have hIJ : I = J := Multiset.map_injective hfi heq
  subst hIJ
  by_contra hne
  obtain ⟨x, hx⟩ := Multiset.exists_mem_of_ne_zero hne
  exact Multiset.disjoint_left.mp hd hx hx

/-! ### Count-vector version -/

theorem sum_map_rep {β : Type*} [AddCommMonoid β] (g : Fin n → β) (c : Fin n → ℕ)
    (s : Finset (Fin n)) :
    ((∑ j ∈ s, Multiset.replicate (c j) j).map g).sum = ∑ j ∈ s, c j • g j := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert x s hx ih =>
    rw [Finset.sum_insert hx, Finset.sum_insert hx, Multiset.map_add, Multiset.sum_add, ih,
      Multiset.map_replicate, Multiset.sum_replicate]

/-- Exchange lemma for count vectors: two count vectors on Z/n (n odd) with the same sum of
n-th roots of unity, the same total, the same index sum mod n, and differing in at most five
units of mass on each side, are equal. -/
theorem exchange_counts {n : ℕ} [NeZero n] (hn : Odd n) {ζ : ℂ} (hζ : IsPrimitiveRoot ζ n)
    {a b : Fin n → ℕ} (hμ : ∑ j, (a j : ℂ) * ζ ^ j.val = ∑ j, (b j : ℂ) * ζ ^ j.val)
    (hc : ∑ j, a j = ∑ j, b j) (hs : ∑ j, a j * j.val ≡ ∑ j, b j * j.val [MOD n])
    (h5 : ∑ j, (a j - b j) ≤ 5) : a = b := by
  classical
  set I : Multiset (Fin n) := ∑ j, Multiset.replicate (a j - b j) j with hI
  set J : Multiset (Fin n) := ∑ j, Multiset.replicate (b j - a j) j with hJ
  have hmax : ∀ j, a j + (b j - a j) = b j + (a j - b j) := fun j => by omega
  have cI : Multiset.card I = ∑ j, (a j - b j) := by simp [hI]
  have cJ : Multiset.card J = ∑ j, (b j - a j) := by simp [hJ]
  have hdis : Disjoint I J := by
    rw [Multiset.disjoint_left]
    intro x hxI hxJ
    rw [hI, Multiset.mem_sum] at hxI
    rw [hJ, Multiset.mem_sum] at hxJ
    obtain ⟨j, _, hj⟩ := hxI
    obtain ⟨k, _, hk⟩ := hxJ
    rw [Multiset.mem_replicate] at hj hk
    obtain ⟨hj0, rfl⟩ := hj
    obtain ⟨hk0, hkx⟩ := hk
    subst hkx
    omega
  have hcard : Multiset.card I = Multiset.card J := by
    rw [cI, cJ]
    have := Finset.sum_congr rfl (fun j (_ : j ∈ Finset.univ) => hmax j)
    rw [Finset.sum_add_distrib, Finset.sum_add_distrib, hc] at this
    omega
  have hsI : (I.map Fin.val).sum = ∑ j, (a j - b j) * j.val := by
    rw [hI, sum_map_rep]; simp
  have hsJ : (J.map Fin.val).sum = ∑ j, (b j - a j) * j.val := by
    rw [hJ, sum_map_rep]; simp
  have hidx : (I.map Fin.val).sum ≡ (J.map Fin.val).sum [MOD n] := by
    rw [hsI, hsJ]
    have e : ∑ j, a j * j.val + ∑ j, (b j - a j) * j.val =
        ∑ j, b j * j.val + ∑ j, (a j - b j) * j.val := by
      rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl (fun j _ => ?_)
      rw [← add_mul, ← add_mul, hmax]
    have h1 : ∑ j, b j * j.val + ∑ j, (a j - b j) * j.val ≡
        ∑ j, b j * j.val + ∑ j, (b j - a j) * j.val [MOD n] := by
      rw [← e]
      exact Nat.ModEq.add_right _ hs
    exact Nat.ModEq.add_left_cancel' _ h1
  have hrI : (I.map fun i => ζ ^ i.val).sum = ∑ j, ((a j - b j : ℕ) : ℂ) * ζ ^ j.val := by
    rw [hI, sum_map_rep]; simp [nsmul_eq_mul]
  have hrJ : (J.map fun i => ζ ^ i.val).sum = ∑ j, ((b j - a j : ℕ) : ℂ) * ζ ^ j.val := by
    rw [hJ, sum_map_rep]; simp [nsmul_eq_mul]
  have hroot : (I.map fun i => ζ ^ i.val).sum = (J.map fun j => ζ ^ j.val).sum := by
    rw [hrI, hrJ]
    have e : ∑ j, (a j : ℂ) * ζ ^ j.val + ∑ j, ((b j - a j : ℕ) : ℂ) * ζ ^ j.val =
        ∑ j, (b j : ℂ) * ζ ^ j.val + ∑ j, ((a j - b j : ℕ) : ℂ) * ζ ^ j.val := by
      rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl (fun j _ => ?_)
      rw [← add_mul, ← add_mul]
      congr 1
      exact_mod_cast hmax j
    linear_combination hμ - e
  have h0 : I = 0 := exchange_multiset hn hζ hdis hcard (by rw [cI]; exact h5) hidx hroot
  have hz : ∑ j, (a j - b j) = 0 := by rw [← cI, h0, Multiset.card_zero]
  have hle : ∀ j, a j ≤ b j := by
    intro j
    have := (Finset.sum_eq_zero_iff.mp hz) j (Finset.mem_univ j)
    omega
  funext j
  by_contra hne
  have hlt : ∑ i, a i < ∑ i, b i :=
    Finset.sum_lt_sum (fun i _ => hle i) ⟨j, Finset.mem_univ j, lt_of_le_of_ne (hle j) hne⟩
  omega

/-- The count-vector version for two vanishing count vectors. -/
theorem exchange_counts_of_vanishing {n : ℕ} [NeZero n] (hn : Odd n) {ζ : ℂ}
    (hζ : IsPrimitiveRoot ζ n) {a b : Fin n → ℕ}
    (ha : ∑ j, (a j : ℂ) * ζ ^ j.val = 0) (hb : ∑ j, (b j : ℂ) * ζ ^ j.val = 0)
    (hc : ∑ j, a j = ∑ j, b j) (hs : ∑ j, a j * j.val ≡ ∑ j, b j * j.val [MOD n])
    (h5 : ∑ j, (a j - b j) ≤ 5) : a = b :=
  exchange_counts hn hζ (by rw [ha, hb]) hc hs h5

end VT.Box

#print axioms VT.Box.exchange_multiset
#print axioms VT.Box.exchange_counts
#print axioms VT.Box.exchange_counts_of_vanishing

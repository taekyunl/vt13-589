import VTArithGalois

/-! Spectral facts for count vectors on Z/n.

For a : Fin n → ℕ let ν(t) = Σ_j a_j ζ^{t j}. The vanishing of ν(t) depends only on
gcd(t, n) (Galois). If ν(t) = 0 for every t prime to ℓ, where ℓ ∣ n, then a is invariant under
translation by n/ℓ (Fourier inversion), and for odd ℓ the index sum Σ_j a_j j is divisible by ℓ,
because each coset r + (n/ℓ)Z/n contributes ℓ r + (n/ℓ) ℓ(ℓ-1)/2. -/
noncomputable section
namespace VT.Box
open Finset Polynomial VT.Grade

variable {n : ℕ} [NeZero n]

/-- ν(t) = Σ_j a_j ζ^{t j}. -/
def nu (ζ : ℂ) (a : Fin n → ℕ) (t : ℕ) : ℂ := ∑ j, (a j : ℂ) * ζ ^ (t * j.val)

/-- ν(t) depends only on t mod n. -/
theorem nu_congr {ζ : ℂ} (hζ : ζ ^ n = 1) (a : Fin n → ℕ) {t t' : ℕ} (h : t ≡ t' [MOD n]) :
    nu ζ a t = nu ζ a t' := by
  unfold nu
  refine Finset.sum_congr rfl (fun j _ => ?_)
  rw [pow_congr hζ (Nat.ModEq.mul_right _ h)]

/-- A vanishing ν(t) stays vanishing under multiplication of t by a unit. -/
theorem nu_galois {ζ : ℂ} (hζ : IsPrimitiveRoot ζ n) (a : Fin n → ℕ) {t : ℕ}
    (h : nu ζ a t = 0) {u : ℕ} (hu : u.Coprime n) : nu ζ a (u * t) = 0 := by
  have hn : 0 < n := Nat.pos_of_neZero n
  let P : ℚ[X] := ∑ j : Fin n, (a j : ℚ[X]) * X ^ (t * j.val)
  have hP : aeval ζ P = 0 := by simpa [P, nu] using h
  have hd : minpoly ℚ ζ ∣ P := minpoly.dvd ℚ ζ hP
  have hζu : IsPrimitiveRoot (ζ ^ u) n := hζ.pow_of_coprime u hu
  rw [← cyclotomic_eq_minpoly_rat hζ hn, cyclotomic_eq_minpoly_rat hζu hn] at hd
  obtain ⟨Q, hQ⟩ := hd
  have hz : aeval (ζ ^ u) P = 0 := by rw [hQ, map_mul, minpoly.aeval, zero_mul]
  have e : nu ζ a (u * t) = aeval (ζ ^ u) P := by
    simp only [nu, P, map_sum, map_mul, map_natCast, map_pow, aeval_X, ← pow_mul, mul_assoc]
  rw [e, hz]

/-- The vanishing of ν(t) depends only on gcd(t, n). -/
theorem nu_orbit {ζ : ℂ} (hζ : IsPrimitiveRoot ζ n) (a : Fin n → ℕ) {t t' : ℕ}
    (h : Nat.gcd t n = Nat.gcd t' n) (ht : nu ζ a t ≠ 0) : nu ζ a t' ≠ 0 := by
  intro h0
  obtain ⟨u, hu, hmod⟩ := VT.Comp.exists_unit_of_gcd (m := n) h.symm
  apply ht
  rw [← nu_congr hζ.pow_eq_one a hmod]
  exact nu_galois hζ a h0 hu

/-- If n = ℓ M and ν(t) = 0 for every t not divisible by ℓ, then a is invariant under
translation by M. -/
theorem shift_of_common_prime {ζ : ℂ} (hζ : IsPrimitiveRoot ζ n) (a : Fin n → ℕ) {ℓ M : ℕ}
    (hnM : n = ℓ * M) (h : ∀ t, ¬ ℓ ∣ t → nu ζ a t = 0) (k : Fin n) :
    a (k + fe n M) = a k := by
  let f : Fin n → ℂ := fun k => (a k : ℂ)
  have htr : ∀ j : Fin n, tr ζ f j = nu ζ a j.val := fun j => rfl
  have hne (j : Fin n) : ζ ^ (j.val * (fe n M).val) ≠ 0 :=
    pow_ne_zero _ (hζ.ne_zero (NeZero.ne n))
  let g : Fin n → ℂ := fun k => f k - f (k + fe n M)
  have hg : g = 0 := by
    apply tr_inj hζ
    intro j
    have hs := tr_shift hζ.pow_eq_one f (fe n M) j
    have hsplit : tr ζ g j = tr ζ f j - tr ζ (fun k => f (k + fe n M)) j :=
      tr_sub ζ f (fun k => f (k + fe n M)) j
    by_cases hj : ℓ ∣ j.val
    · have h1 : ζ ^ (j.val * (fe n M).val) = 1 := by
        rw [fe_val, pow_congr hζ.pow_eq_one (Nat.ModEq.mul_left _ (Nat.mod_modEq M n)),
          hζ.pow_eq_one_iff_dvd]
        obtain ⟨c, hc⟩ := hj
        exact ⟨c, by rw [hc, hnM]; ring⟩
      rw [h1, mul_one] at hs
      rw [hsplit, hs, sub_self]
    · have h0 : tr ζ f j = 0 := by rw [htr]; exact h _ hj
      have h1 : tr ζ (fun k => f (k + fe n M)) j = 0 := by
        rw [h0] at hs
        exact (mul_eq_zero.mp hs).resolve_right (hne j)
      rw [hsplit, h0, h1, sub_zero]
  have := congrFun hg k
  simp only [g, f, Pi.zero_apply, sub_eq_zero] at this
  exact_mod_cast this.symm

/-- If ℓ is an odd prime dividing n and ν(t) = 0 for every t not divisible by ℓ, then ℓ
divides the index sum Σ_j a_j j. (Primality of ℓ is not used.) -/
theorem index_sum_of_common_prime {ζ : ℂ} (hζ : IsPrimitiveRoot ζ n) (a : Fin n → ℕ) {ℓ : ℕ}
    (_hℓ : ℓ.Prime) (hodd : Odd ℓ) (hdvd : ℓ ∣ n) (h : ∀ t, ¬ ℓ ∣ t → nu ζ a t = 0) :
    ℓ ∣ ∑ j, a j * j.val := by
  obtain ⟨M, hnM⟩ := hdvd
  have hsh := shift_of_common_prime hζ a hnM h
  let F : ℕ → ℕ := fun x => a (fe n x)
  have hF : ∀ x, F (x + M) = F x := by
    intro x
    simp only [F, fe_add, hsh]
  have hFi : ∀ i x, F (M * i + x) = F x := by
    intro i
    induction i with
    | zero => intro x; simp
    | succ i ih =>
      intro x
      rw [show M * (i + 1) + x = (M * i + x) + M by ring, hF, ih]
  have hsum : ∀ i, ∑ x ∈ range (M * i), F x * x =
      M * (∑ k ∈ range i, k) * (∑ y ∈ range M, F y) + i * ∑ y ∈ range M, F y * y := by
    intro i
    induction i with
    | zero => simp
    | succ i ih =>
      rw [show M * (i + 1) = M * i + M by ring, sum_range_add, ih, sum_range_succ]
      have e : ∀ y, F (M * i + y) * (M * i + y) = M * i * F y + F y * y := by
        intro y
        rw [hFi]
        ring
      simp_rw [e]
      rw [sum_add_distrib, ← mul_sum]
      ring
  have htot : ∑ j : Fin n, a j * j.val = ∑ x ∈ range n, F x * x := by
    rw [← Fin.sum_univ_eq_sum_range]
    simp only [F, fe_self]
  have hk : ℓ ∣ ∑ k ∈ range ℓ, k := by
    obtain ⟨c, rfl⟩ := hodd
    have h2 := sum_range_id_mul_two (2 * c + 1)
    have h3 : (2 * c + 1) * (2 * c + 1 - 1) = (2 * c + 1) * c * 2 := by
      rw [show 2 * c + 1 - 1 = 2 * c by omega]
      ring
    rw [h3] at h2
    rw [Nat.eq_of_mul_eq_mul_right (by norm_num) h2]
    exact dvd_mul_right _ _
  rw [htot, hnM, mul_comm ℓ M, hsum ℓ]
  exact dvd_add (Dvd.dvd.mul_right (Dvd.dvd.mul_left hk M) _) (dvd_mul_right _ _)

end VT.Box

#print axioms VT.Box.nu_orbit
#print axioms VT.Box.shift_of_common_prime
#print axioms VT.Box.index_sum_of_common_prime

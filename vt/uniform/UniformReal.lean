import VTGapDefs

/-!
Realization of an active prime cover by steps adding to one.  The case of three
steps benefits from an extra choice: at a given prime the first and last step
may not both be one.  To achieve both objectives it suffices to double at most
one step at each prime and then use a common normalization.
-/

noncomputable section
namespace VT.Uniform
open Finset VT.Box
open scoped Fin.CommRing

variable {w : ℕ} [NeZero w] {ζ : ℂ} {a : Fin w → ℕ}

/-- Every prime dividing the odd length is covered by an active frequency. -/
theorem active_cover (ho : Odd w) (hζ : IsPrimitiveRoot ζ w)
    (hidx : VT.Gap.idx a ≡ 1 [MOD w]) :
    ∀ p ∈ w.primeFactors, ∃ t : Fin w, nu ζ a t.val ≠ 0 ∧ ¬ p ∣ t.val := by
  intro p hp
  obtain ⟨hpr, hd, _⟩ := Nat.mem_primeFactors.mp hp
  by_contra hbad
  apply hpr.not_dvd_one
  apply (hidx.dvd_iff hd).mp
  apply index_sum_of_common_prime hζ a hpr (ho.of_dvd_nat hd) hd
  intro t ht
  by_contra hne
  refine hbad ⟨⟨t % w, Nat.mod_lt t (Nat.pos_of_neZero w)⟩, ?_, ?_⟩
  · rw [nu_congr hζ.pow_eq_one a (Nat.mod_modEq t w)]
    exact hne
  · exact fun h => ht (((Nat.mod_modEq t w).dvd_iff hd).mp h)

section Realize

variable {ι : Type*} [DecidableEq ι] (f : ι → ℕ) (S : Finset ι)

private def twiceAt (i t : ι) : ℕ := if t = i then 2 else 1

private lemma sum_twiceAt (i : ι) (hi : i ∈ S) :
    ∑ t ∈ S, twiceAt i t * f t = (∑ t ∈ S, f t) + f i := by
  have he (t : ι) : twiceAt i t * f t = f t + (if t = i then f t else 0) := by
    by_cases h : t = i <;> simp [twiceAt, h, two_mul]
  simp_rw [he]
  rw [sum_add_distrib, sum_ite_eq', if_pos hi]

private lemma twiceAt_unit {p : ℕ} (hp : p.Prime) (ho : Odd p) (i t : ι) :
    ¬ p ∣ twiceAt i t := by
  unfold twiceAt
  split
  · intro h
    exact ho.not_two_dvd_nat (by rw [show p = 2 from
      (Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp h])
  · exact hp.not_dvd_one

/-- Form a unit sum at a single odd prime. If two distinguished indices are
different and the first is in the set, they cannot both equal the new sum. -/
private lemma choose_local {p : ℕ} (hp : p.Prime) (ho : Odd p)
    (hc : ∃ t ∈ S, ¬ p ∣ f t) (x z : ι) :
    ∃ u : ι → ℕ, (∀ t, ¬ p ∣ u t) ∧ ¬ p ∣ (∑ t ∈ S, u t * f t) ∧
      (x ∈ S → x ≠ z → u x * f x ≡ (∑ t ∈ S, u t * f t) [MOD p] →
        ¬ u z * f z ≡ (∑ t ∈ S, u t * f t) [MOD p]) := by
  let T := ∑ t ∈ S, f t
  by_cases ht : p ∣ T
  · have hsel : ∃ i ∈ S, ¬ p ∣ f i ∧ (x ∈ S → i ≠ x → p ∣ f x) := by
      by_cases hx : x ∈ S ∧ ¬ p ∣ f x
      · exact ⟨x, hx.1, hx.2, fun _ hn => False.elim (hn rfl)⟩
      · obtain ⟨i, hi, hu⟩ := hc
        exact ⟨i, hi, hu, fun hmem _ => by_contra fun h => hx ⟨hmem, h⟩⟩
    obtain ⟨i, hi, hu, hx⟩ := hsel
    refine ⟨twiceAt i, twiceAt_unit hp ho i, ?_, ?_⟩
    · rw [sum_twiceAt f S i hi]
      exact fun h => hu ((Nat.dvd_add_iff_right ht).mpr h)
    · intro hxS _ he
      rw [sum_twiceAt f S i hi] at he
      exfalso
      apply hu
      by_cases hix : i = x
      · subst i
        simp [twiceAt, two_mul] at he
        exact (Nat.ModEq.add_right_cancel (Nat.ModEq.refl (n := p) (f x)) he).dvd_iff
          (dvd_refl p) |>.mpr ht
      · exact (Nat.dvd_add_iff_right ht).mpr ((he.dvd_iff (dvd_refl p)).mp
          (dvd_mul_of_dvd_right (hx hxS hix) _))
  · by_cases hx : x ∈ S ∧ x ≠ z ∧ f x ≡ T [MOD p] ∧ f z ≡ T [MOD p]
    · obtain ⟨hxS, hxz, hxe, hze⟩ := hx
      refine ⟨twiceAt x, twiceAt_unit hp ho x, ?_, ?_⟩
      · rw [sum_twiceAt f S x hxS]
        have he : T + f x ≡ 2 * T [MOD p] := by rw [two_mul]; exact hxe.add_left T
        intro hd
        exact ((hp.dvd_mul.mp ((he.dvd_iff (dvd_refl p)).mp hd)).elim
          (by simpa [twiceAt] using (twiceAt_unit hp ho x x)) ht)
      · intro _ _ _ h
        rw [sum_twiceAt f S x hxS] at h
        simp only [twiceAt, if_neg (Ne.symm hxz), one_mul] at h
        have h' : T + f x ≡ T + 0 [MOD p] := by
          rw [add_zero]
          exact h.symm.trans hze
        have h0 := Nat.ModEq.add_left_cancel (Nat.ModEq.refl (n := p) T) h'
        exact ht ((hxe.dvd_iff (dvd_refl p)).mp (Nat.modEq_zero_iff_dvd.mp h0))
    · refine ⟨fun _ => 1, fun _ => hp.not_dvd_one, ?_, ?_⟩
      · simpa only [one_mul] using ht
      · simp only [one_mul]
        exact fun hmem hn hex hez => hx ⟨hmem, hn, hex, hez⟩

/-- Chinese remainder over distinct primes is sufficient, since multiplication
by a unit preserves the entire gcd class, including prime powers. -/
private lemma choose_units (ho : Odd w)
    (hc : ∀ p ∈ w.primeFactors, ∃ t ∈ S, ¬ p ∣ f t) (x z : ι) :
    ∃ u : ι → ℕ, (∀ t, (u t).Coprime w) ∧
      (∑ t ∈ S, u t * f t).Coprime w ∧
      (x ∈ S → x ≠ z → ∀ p ∈ w.primeFactors,
        u x * f x ≡ (∑ t ∈ S, u t * f t) [MOD p] →
        ¬ u z * f z ≡ (∑ t ∈ S, u t * f t) [MOD p]) := by
  have hloc := fun p hp => choose_local f S (Nat.prime_of_mem_primeFactors hp)
    (ho.of_dvd_nat (Nat.mem_primeFactors.mp hp).2.1) (hc p hp) x z
  choose! v hv using hloc
  have hne : ∀ p ∈ w.primeFactors, p ≠ 0 :=
    fun p hp => (Nat.prime_of_mem_primeFactors hp).ne_zero
  have hpair : (w.primeFactors : Set ℕ).Pairwise (Function.onFun Nat.Coprime id) :=
    fun _ hp _ hq h => (Nat.coprime_primes (Nat.prime_of_mem_primeFactors hp)
      (Nat.prime_of_mem_primeFactors hq)).mpr h
  let u := fun t => Nat.chineseRemainderOfFinset (fun p => v p t) id w.primeFactors hne hpair
  have hsum (p) (hp : p ∈ w.primeFactors) :
      ∑ t ∈ S, (u t).val * f t ≡ ∑ t ∈ S, v p t * f t [MOD p] :=
    Nat.ModEq.sum fun t _ => ((u t).property p hp).mul_right (f t)
  refine ⟨fun t => (u t).val, ?_, ?_, ?_⟩
  · intro t
    apply Nat.coprime_of_dvd
    intro p hpr hd hw
    have hp := Nat.mem_primeFactors.mpr ⟨hpr, hw, NeZero.ne w⟩
    exact (hv p hp).1 t ((((u t).property p hp).dvd_iff (dvd_refl p)).mp hd)
  · apply Nat.coprime_of_dvd
    intro p hpr hd hw
    have hp := Nat.mem_primeFactors.mpr ⟨hpr, hw, NeZero.ne w⟩
    exact (hv p hp).2.1 (((hsum p hp).dvd_iff (dvd_refl p)).mp hd)
  · intro hx hne p hp he hz
    have hg (i) : v p i * f i ≡ (u i).val * f i [MOD p] :=
      ((u i).property p hp).symm.mul_right _
    exact (hv p hp).2.2 hx hne (((hg x).trans he).trans (hsum p hp))
      (((hg z).trans hz).trans (hsum p hp))

/-- Realize a cover as a family with the same gcd classes and sum one. -/
theorem realize_gcd_cover (ho : Odd w)
    (hc : ∀ p ∈ w.primeFactors, ∃ t ∈ S, ¬ p ∣ f t) (x z : ι) :
    ∃ b : ι → Fin w, (∀ t, (f t).gcd w = (b t).val.gcd w) ∧
      (∑ t ∈ S, b t) = 1 ∧
      (x ∈ S → x ≠ z → ∀ p ∈ w.primeFactors,
        (b x).val ≡ 1 [MOD p] → ¬ (b z).val ≡ 1 [MOD p]) := by
  obtain ⟨u, hu, hs, hpair⟩ := choose_units f S ho hc x z
  let T := ∑ i ∈ S, u i * f i
  obtain ⟨c, hc, hnorm⟩ := VT.Comp.exists_unit_of_gcd
    (m := w) (j := T) (j' := 1) (hs.gcd_eq_one.trans (Nat.gcd_one_left w).symm)
  let b := fun i => (Nat.cast (c * (u i * f i)) : Fin w)
  have he (i) : (b i).val ≡ c * (u i * f i) [MOD w] := by
    rw [show (b i).val = _ from Fin.val_natCast _ w]
    exact Nat.mod_modEq _ _
  refine ⟨b, ?_, ?_, ?_⟩
  · intro i
    rw [(he i).gcd_eq, hc.gcd_mul_left_cancel, (hu i).gcd_mul_left_cancel]
  · have hw : (Nat.cast (c * T) : Fin w) = (Nat.cast 1 : Fin w) := by
      apply Fin.ext
      rw [Fin.val_natCast, Fin.val_natCast]
      exact hnorm
    rw [Nat.cast_one] at hw
    unfold T at hw
    rw [mul_sum, Nat.cast_sum] at hw
    exact hw
  · intro hx hn p hp heq heq'
    have hd := (Nat.mem_primeFactors.mp hp).2.1
    have lift (i) (h : (b i).val ≡ 1 [MOD p]) : u i * f i ≡ T [MOD p] := by
      exact Nat.ModEq.cancel_left_of_coprime (hc.of_dvd_right hd).symm.gcd_eq_one
        (((Nat.ModEq.of_dvd hd (he i)).symm.trans h).trans (Nat.ModEq.of_dvd hd hnorm.symm))
    exact hpair hx hn p hp (lift x heq) (lift z heq')

end Realize

/-- Realization of a cover by active frequencies, preserving an extra
separation property needed by the order-three mixed difference. -/
theorem realize_active_pair (ho : Odd w) (hζ : IsPrimitiveRoot ζ w)
    (S : Finset (Fin w)) (ha : ∀ t ∈ S, nu ζ a t.val ≠ 0)
    (hc : ∀ p ∈ w.primeFactors, ∃ t ∈ S, ¬ p ∣ t.val) (x z : Fin w) :
    ∃ b : Fin w → Fin w, (∀ t ∈ S, nu ζ a (b t).val ≠ 0) ∧
      (∑ t ∈ S, b t) = 1 ∧
      (x ∈ S → x ≠ z → ∀ p ∈ w.primeFactors,
        (b x).val ≡ 1 [MOD p] → ¬ (b z).val ≡ 1 [MOD p]) := by
  obtain ⟨b, hg, hs, hp⟩ := realize_gcd_cover Fin.val S ho hc x z
  exact ⟨b, fun t ht => nu_orbit hζ a (hg t) (ha t ht), hs, hp⟩

/-- Every active cover gives active increments adding to one. -/
theorem realize_active (ho : Odd w) (hζ : IsPrimitiveRoot ζ w)
    (S : Finset (Fin w)) (ha : ∀ t ∈ S, nu ζ a t.val ≠ 0)
    (hc : ∀ p ∈ w.primeFactors, ∃ t ∈ S, ¬ p ∣ t.val) :
    ∃ b : Fin w → Fin w, (∀ t ∈ S, nu ζ a (b t).val ≠ 0) ∧ (∑ t ∈ S, b t) = 1 := by
  obtain ⟨b, hb, hs, _⟩ := realize_active_pair ho hζ S ha hc 0 0
  exact ⟨b, hb, hs⟩

end VT.Uniform

#print axioms VT.Uniform.active_cover
#print axioms VT.Uniform.realize_gcd_cover
#print axioms VT.Uniform.realize_active_pair
#print axioms VT.Uniform.realize_active

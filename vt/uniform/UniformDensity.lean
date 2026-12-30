import VTGapDefs

/-! For k ≥ 4, the active residues are so sparse that projection onto
all nonzero binary directions cannot absorb the whole leading term.
The product of any k−2 distinct odd primes is at least 5 · 3^(k−3).
This deliberately coarse bound suffices, including the endpoint k=4. -/

namespace VT.Uniform
open Finset

private theorem density_coefficient {k : ℕ} (hk : 4 ≤ k) :
    (2 ^ (k - 1) - 1) * 2 < 5 * 3 ^ (k - 3) := by
  obtain ⟨r,hr⟩ : ∃ r : ℕ, k = r + 4 := ⟨k - 4, by omega⟩
  rw [hr, show r + 4 - 1 = r + 3 by omega, show r + 4 - 3 = r + 1 by omega]
  clear hr hk
  induction r with
  | zero => decide
  | succ r ih =>
    rw [show r.succ + 3 = (r + 3) + 1 by omega, pow_succ,
      show r.succ + 1 = (r + 1) + 1 by omega, pow_succ 3 (r+1)]
    have hp : 0 < (3 : ℕ) ^ (r + 1) := by positivity
    omega

private theorem density_gap {k w d : ℕ} (hw : Odd w) (hk : 4 ≤ k)
    (T : Finset ℕ) (hs : T ⊆ w.primeFactors) (ht : k - 2 ≤ T.card)
    (hd : 0 < d) (hdv : ∀ p ∈ T, p ∣ d) : 5 * 3 ^ (k - 3) ≤ d := by
  have hodd (p : ℕ) (hp : p ∈ T) : 3 ≤ p ∧ p % 2 = 1 := by
    have h := Nat.prime_of_mem_primeFactors (hs hp)
    have hp2 := h.two_le
    have hdw := Nat.dvd_of_mem_primeFactors (hs hp)
    rcases h.eq_two_or_odd with rfl | h1
    · obtain ⟨x,hx⟩ := hw
      omega
    · omega
  obtain ⟨p,hp,hp3⟩ := exists_mem_ne (show 1 < T.card by omega) 3
  have hp5 : 5 ≤ p := by
    have := hodd p hp
    omega
  have hsub : T ⊆ d.primeFactors := fun q hq =>
    Nat.mem_primeFactors.mpr ⟨Nat.prime_of_mem_primeFactors (hs hq), hdv q hq, hd.ne'⟩
  calc
    5 * 3 ^ (k - 3) ≤ p * 3 ^ (T.erase p).card := by
      apply Nat.mul_le_mul hp5
      apply Nat.pow_le_pow_right (by decide)
      rw [card_erase_of_mem hp]
      omega
    _ = p * ∏ _q ∈ T.erase p, (3 : ℕ) := by rw [prod_const]
    _ ≤ p * ∏ q ∈ T.erase p, q :=
      Nat.mul_le_mul_left p (prod_le_prod' fun q hq => (hodd q (mem_of_mem_erase hq)).1)
    _ = ∏ q ∈ T, q := mul_prod_erase T (fun q => q) hp
    _ ≤ d := Nat.le_of_dvd hd ((prod_dvd_prod_of_subset T d.primeFactors (fun q => q) hsub).trans
      (Nat.prod_primeFactors_dvd d))

/-- Packing disjoint intervals into the representatives 0,…,w−1 of the
cyclic group. Taking a=b in the hypothesis handles the right endpoint. -/
theorem spacing_density {w k : ℕ} [NeZero w] (hw : Odd w) (hk : 4 ≤ k)
    (A : Finset (Fin w))
    (h : ∀ a ∈ A, ∀ b ∈ A,
      k - 2 ≤ (w.primeFactors.filter (fun p => p ∣ a.val ∧ p ∣ b.val)).card) :
    A.card * (5 * 3 ^ (k - 3)) ≤ w := by
  let D := 5 * 3 ^ (k - 3)
  have gap (a : Fin w) (ha : a ∈ A) (b : Fin w) (hb : b ∈ A)
      (hlt : a.val < b.val) : D ≤ b.val - a.val := by
    refine density_gap hw hk _ (filter_subset _ _) (h a ha b hb) (Nat.sub_pos_of_lt hlt) ?_
    intro p hp
    obtain ⟨hp1,hp2⟩ := (mem_filter.mp hp).2
    exact Nat.dvd_sub hp2 hp1
  have edge (a : Fin w) (ha : a ∈ A) : D ≤ w - a.val := by
    refine density_gap hw hk _ (filter_subset _ _) (h a ha a ha) (Nat.sub_pos_of_lt a.isLt) ?_
    intro p hp
    obtain ⟨hp1,hp2,_⟩ := mem_filter.mp hp
    exact Nat.dvd_sub (Nat.dvd_of_mem_primeFactors hp1) hp2
  suffices (A ×ˢ range D).card ≤ (range w).card by
    simpa only [card_product, card_range, D] using this
  apply card_le_card_of_injOn (fun t : Fin w × ℕ => t.1.val + t.2)
  · rintro ⟨a,i⟩ hi
    obtain ⟨ha,hi⟩ := mem_product.mp hi
    have ha' := edge a ha
    have hi' : i < D := mem_range.mp hi
    change a.val + i ∈ range w
    exact mem_range.mpr (by omega)
  · rintro ⟨a,i⟩ hi ⟨b,j⟩ hj he
    obtain ⟨ha,hi⟩ := mem_product.mp hi
    obtain ⟨hb,hj⟩ := mem_product.mp hj
    have hi' : i < D := mem_range.mp hi
    have hj' : j < D := mem_range.mp hj
    change a.val + i = b.val + j at he
    rcases lt_trichotomy a.val b.val with hab | hab | hba
    · have := gap a ha b hb hab
      omega
    · exact Prod.ext (Fin.ext hab) (show i = j by omega)
    · have := gap b hb a ha hba
      omega

/-- Numerical hypothesis for the union of all binary-direction projections. -/
theorem active_density {w k : ℕ} [NeZero w] (hw : Odd w) (hk : 4 ≤ k)
    (A : Finset (Fin w))
    (h : ∀ a ∈ A, ∀ b ∈ A,
      k - 2 ≤ (w.primeFactors.filter (fun p => p ∣ a.val ∧ p ∣ b.val)).card) :
    (2 ^ (k - 1) - 1) * (2 * A.card) < w := by
  by_cases hb : A.card = 0
  · simpa [hb] using Nat.pos_of_neZero w
  rw [← mul_assoc, mul_comm _ A.card]
  exact lt_of_lt_of_le (Nat.mul_lt_mul_of_pos_left (density_coefficient hk) (Nat.pos_of_ne_zero hb))
    (spacing_density hw hk A h)

end VT.Uniform

#print axioms VT.Uniform.active_density

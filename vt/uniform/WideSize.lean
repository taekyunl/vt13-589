import CrossWeight

/-! Equipartition of the residues for dyadic modulus, by nearest hops. -/
namespace VT.Wide
open VT.Cross VT.Sloane VT.Cyclic Finset Del

def bin (n a : ℕ) := (words Bool n).filter fun x => score x % (n+1) = a % (n+1)

theorem bin_down {n : ℕ} (hn : 0 < n) (hk : ∃ k : ℕ, n+1 = 2^k) (a b : ℕ) :
    (bin n (a+b)).card ≤ (bin n a).card := by
  induction b with
  | zero => exact le_rfl
  | succ b ih =>
    apply le_trans _ ih
    refine pred_bound hn hk _ _ (filter_subset _ _) ?_
    intro x z hz hx
    obtain ⟨hl,_,he,_⟩ := pred_spec hn hx
    exact mem_filter.mpr ⟨mem_words.mpr hl,
      Nat.ModEq.add_right_cancel' 1 (he.symm.trans (mem_filter.mp hz).2)⟩

theorem bin_card {n : ℕ} (hk : ∃ k : ℕ, n+1 = 2^k) {a : ℕ} (ha : a < n+1) :
    (bin n a).card = (vtZero n).card := by
  rw [card_vtZero, show VT.zero n = bin n 0 by simp [bin,VT.zero]]
  by_cases hn : 0 < n
  · refine le_antisymm (by simpa using bin_down hn hk 0 a) ?_
    have h := bin_down hn hk a (n+1-a)
    rw [Nat.add_sub_of_le ha.le, show bin n (n+1) = bin n 0 by simp [bin]] at h
    exact h
  · rw [show a = 0 by omega]

theorem size {n : ℕ} (hk : ∃ k : ℕ, n+1 = 2^k) :
    (n+1) * (vtZero n).card = 2^n := by
  have H : (words Bool n).card = 2^n := by
    unfold words
    rw [card_image_of_injective _ List.ofFn_injective]
    simp
  rw [← H, card_eq_sum_card_fiberwise (s := words Bool n)
    (t := range (n+1)) (f := fun x => score x % (n+1))
    (by intro x _; exact mem_range.mpr (Nat.mod_lt _ (by omega)))]
  trans ∑ _ ∈ range (n+1), (vtZero n).card
  · simp
  · refine sum_congr rfl fun a ha => ?_
    have h := bin_card hk (mem_range.mp ha)
    unfold bin at h
    rw [Nat.mod_eq_of_lt (mem_range.mp ha)] at h
    exact h.symm

end VT.Wide
#print axioms VT.Wide.size

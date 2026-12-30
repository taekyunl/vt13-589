import Project589

/-! A single vector can price completions of many different prefixes.
A blocked output is removed from the budget exactly once. -/
namespace VT.Finish589
open Del Finset Normal13
set_option maxHeartbeats 4000000

structure ResidualPrice (W : Finset Word) (h : Bool) (k : ℕ) (p : Word → ℕ) (a : ℕ) : Prop where
  cover : ∀ x ∈ words Bool 13, ¬ shallow h x → Disjoint (ball x) (W.biUnion ball) →
    a ≤ pay p x
  total : W.card * a + (∑ y ∈ missing 12 W, p y) < (k+1) * a

theorem priced_layer {C : Finset Word} (L : C ⊆ words Bool 13) (H : Correct C)
    {h : Bool} {k a : ℕ} {p : Word → ℕ} (cert : ResidualPrice (front C h) h k p a) :
    C.card ≤ k := by
  let W := front C h
  have inc : W ⊆ C := filter_subset _ _
  have ok : Correct W := fun x hx z hz => H x (inc hx) z (inc hz)
  have b : ∀ x ∈ C \ W, a ≤ pay p x := by
    intro x hx
    obtain ⟨i,o⟩ := mem_sdiff.mp hx
    apply cert.cover x (L i) (fun g => o (mem_filter.mpr ⟨i,g⟩))
    apply disjoint_left.mpr
    intro y hy hy'
    obtain ⟨z,hz,yz⟩ := mem_biUnion.mp hy'
    exact o ((H x i z (inc hz) y hy yz).symm ▸ hz)
  have f := sum_le_sum b
  rw [sum_const,smul_eq_mul] at f
  have eq := sum_sdiff inc (f:=pay p)
  have c := partition_outputs L H p
  have w := partition_outputs (n:=12) (inc.trans L) ok p
  simp_rw [← pay_eq] at c w
  have u : (C \ W).card * a ≤ ∑ y ∈ missing 12 W, p y := by omega
  have card : (C \ W).card + W.card = C.card := by
    rw [card_sdiff_of_subset inc,Nat.sub_add_cancel (card_le_card inc)]
  have s : C.card * a < (k+1)*a := by
    rw [← card,Nat.add_mul,Nat.add_comm]
    exact lt_of_le_of_lt (Nat.add_le_add_left u _) cert.total
  have := Nat.lt_of_mul_lt_mul_right s
  omega

def SmallFront (W : Finset Word) (h : Bool) (m : ℕ) : Prop :=
  W ⊆ words Bool 13 ∧ Correct W ∧ (∀ x ∈ W, shallow h x) ∧
  (∀ x ∈ W, wt x ≠ 1 ∧ wt x ≠ 12 ∧ bits x ∉ forbidden) ∧
  constant h ∈ W ∧ (inside W h).card ≤ m

theorem reduce_small {m k : ℕ}
    (classified : ∀ (h : Bool) (W : Finset Word), SmallFront W h m →
      ∃ p a, ResidualPrice W h k p a)
    {C : Finset Word} (L : C ⊆ words Bool 13) (H : Correct C) (N : Normal C)
    (few : endHoles C ≤ m) : C.card ≤ k := by
  have e : ∃ h, (inside C h).card ≤ m := by
    rw [endHoles,min_le_iff] at few
    rcases few with f|f
    · exact ⟨false,by simpa [inside,innerRow] using f⟩
    · exact ⟨true,by simpa [inside,innerRow] using f⟩
  obtain ⟨h,hh⟩ := e
  have sub : front C h ⊆ C := filter_subset _ _
  have t : SmallFront (front C h) h m := by
    refine ⟨sub.trans L,fun x hx z hz => H x (sub hx) z (sub hz),
      fun _ hx => (mem_filter.mp hx).2,fun x hx => N.2 x (sub hx),?_,?_⟩
    · exact mem_filter.mpr ⟨N.1 h,by cases h <;> decide +kernel⟩
    · rw [front_inside]
      exact hh
  obtain ⟨p,a,hp⟩ := classified h _ t
  exact priced_layer L H hp

#print axioms priced_layer
#print axioms reduce_small
end VT.Finish589

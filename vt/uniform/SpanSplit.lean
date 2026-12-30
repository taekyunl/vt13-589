import SpanLedger
namespace VT.Span
open Del Finset VT.Axis VT.Rounded

def wing (C : Finset Word) (p e : Word → ℕ)
    (R : ℕ → Row) (I : Finset ℕ) (hi : Bool) : ℕ :=
  (∑ x ∈ C with (if hi then 8 ≤ wt x else wt x ≤ 5), e x) +
  (∑ y ∈ missing 12 C with (if hi then 8 ≤ wt y else wt y ≤ 4), p y) +
  ∑ i ∈ I, (R i).factor * pending 12 C (R i)

theorem paired (C : Finset Word) (p e : Word → ℕ) (k : ℕ)
    (R : ℕ → Row) {I J : Finset ℕ} (sep : Disjoint I J) (good : I ∪ J ⊆ range k) :
    wing C p e R I false + wing C p e R J true ≤
    (∑ x ∈ C, e x) + (∑ x ∈ missing 12 C, p x) + events 12 C R k := by
  have two (T : Finset Word) (f : Word → ℕ) (m : ℕ) (hm : m ≤ 5) :
      (∑ x ∈ T with wt x ≤ m, f x) + (∑ x ∈ T with 8 ≤ wt x, f x) ≤ ∑ x ∈ T, f x := by
    have hd : Disjoint (T.filter fun x => wt x ≤ m) (T.filter fun x => 8 ≤ wt x) := by
      apply disjoint_left.mpr
      intro x a b
      have h₁ := (mem_filter.mp a).2
      have h₂ := (mem_filter.mp b).2
      omega
    rw [← sum_union hd]
    exact sum_le_sum_of_subset (union_subset (filter_subset _ _) (filter_subset _ _))
  have he := two C e 5 le_rfl
  have hp := two (missing 12 C) p 4 (by decide)
  have hr : (∑ i ∈ I, (R i).factor * pending 12 C (R i)) +
      (∑ i ∈ J, (R i).factor * pending 12 C (R i)) ≤ events 12 C R k := by
    rw [← sum_union sep]
    exact sum_le_sum_of_subset good
  simp only [wing,Bool.false_eq_true,↓reduceIte]
  apply le_trans _ (Nat.add_le_add (Nat.add_le_add he hp) hr)
  exact le_of_eq (by ac_rfl)

theorem deduct (C : Finset Word) (p d e : Word → ℕ)
    (k : ℕ) (R : ℕ → Row) {I J : Finset ℕ} (sep : Disjoint I J)
    (good : I ∪ J ⊆ range k) (ok : ∀ y ∈ missing 12 C, d y ≤ p y) :
    (∑ y ∈ missing 12 C, d y) +
    wing C (fun y => p y - d y) e R I false + wing C (fun y => p y - d y) e R J true ≤
      (∑ x ∈ C, e x) + (∑ x ∈ missing 12 C, p x) + events 12 C R k := by
  have h := paired C (fun y => p y - d y) e k R sep good
  have ep : (∑ y ∈ missing 12 C, d y) + (∑ y ∈ missing 12 C, (p y - d y)) =
      ∑ x ∈ missing 12 C, p x := by
    rw [← sum_add_distrib]
    exact sum_congr rfl fun y hy => Nat.add_sub_of_le (ok y hy)
  omega

/-- A residual lower bound on each end implies a bound on the weighted missing outputs. -/
theorem joint {C : Finset Word} {a B u : ℕ} (p d e : Word → ℕ)
    (k : ℕ) (R : ℕ → Row) {I J : Finset ℕ} (sep : Disjoint I J)
    (good : I ∪ J ⊆ range k) (ok : ∀ y ∈ missing 12 C, d y ≤ p y)
    (price : C.card * a + ((∑ x ∈ C, e x) + (∑ x ∈ missing 12 C, p x) +
      events 12 C R k) ≤ B)
    (lo : u < wing C (fun y => p y - d y) e R I false)
    (hi : u < wing C (fun y => p y - d y) e R J true) :
    C.card * a + (∑ y ∈ missing 12 C, d y) + 2*(u+1) ≤ B := by
  have := deduct C p d e k R sep good ok
  omega

end VT.Span
#print axioms VT.Span.paired
#print axioms VT.Span.deduct
#print axioms VT.Span.joint

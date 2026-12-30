import WideOps

/-! Squaring the open-chain operator. When the last edge is appended,
only one earlier edge can meet its source. All disjoint pairs cancel. -/
namespace VT.Wide
open Finset VT.Cross
variable {n : ℕ}

private theorem twice_op (F : Op n) : F + F = 0 := by
  apply LinearMap.ext
  intro f
  funext x
  change F f x + F f x = 0
  rw [← two_mul, show (2 : ZMod 2) = 0 by decide, zero_mul]

private theorem separated_sum {i m d : ℕ} (hd : 0 < d) (hi : i < m)
    (hm : m + d ≤ n+1) (hne : i + d ≠ m) :
    edge n i (i+d) * edge n m (m+d) + edge n m (m+d) * edge n i (i+d) = 0 := by
  rw [edge_comm (by omega : i < i+d) (by omega : m < m+d)
      (by omega : i+d ≤ n+1) hm hne (by omega) (by omega) (by omega)]
  exact twice_op _

private theorem prefix_square {d : ℕ} (hd : 0 < d) (hdn : d < n+1) (m : ℕ) (hm : m + d ≤ n+2) :
    (∑ i ∈ range m, edge n i (i+d)) * (∑ i ∈ range m, edge n i (i+d)) =
    ∑ i ∈ range (m-d), edge n i (i+(d+d)) := by
  induction m with
  | zero => simp
  | succ m ih =>
    have hmd : m + d ≤ n+1 := by omega
    rw [sum_range_succ, add_mul, mul_add, mul_add,
        edge_square (by omega : m < m+d) hmd (by omega), add_zero, add_assoc,
        ih (by omega), sum_mul, mul_sum, ← sum_add_distrib]
    by_cases h : d ≤ m
    · rw [sum_eq_single_of_mem (m-d) (mem_range.mpr (by omega : m-d < m)) (by
          intro i hi hne
          have hi' := mem_range.mp hi
          exact separated_sum hd hi' hmd (by omega))]
      rw [Nat.succ_sub h, sum_range_succ, Nat.sub_add_cancel h,
          edge_touch (by omega : m-d < m) (by omega : m < m+d) hmd]
      rw [show m-d+(d+d) = m+d by omega]
    · rw [show m.succ-d = 0 by omega, show m-d = 0 by omega]
      rw [sum_eq_zero (s := range m) (by
          intro i hi
          exact separated_sum hd (mem_range.mp hi) hmd (by omega)), add_zero]

theorem T_square {d : ℕ} (hd : 0 < d) (h : d+d ≤ n+1) :
    T n d * T n d = T n (d+d) := by
  unfold T
  rw [prefix_square hd (by omega) _ (by omega), Nat.sub_sub]

theorem T_inj (hk : ∃ k : ℕ, n+1 = 2^k) : Function.Injective (T n 1) := by
  intro f g eq
  have propagate (k : ℕ) (h : 2^k ≤ n+1) : T n (2^k) f = T n (2^k) g := by
    induction k with
    | zero => simpa using eq
    | succ k ih =>
      rw [pow_succ, mul_two] at h ⊢
      rw [← T_square (by positivity) h, Module.End.mul_apply, Module.End.mul_apply,
          ih (by omega)]
  obtain ⟨k,hk⟩ := hk
  have ht := propagate k hk.ge
  rw [← hk, T_end, Module.End.one_apply, Module.End.one_apply] at ht
  exact ht

end VT.Wide
#print axioms VT.Wide.T_square
#print axioms VT.Wide.T_inj

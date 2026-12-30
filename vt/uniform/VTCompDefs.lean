import Mathlib

/-! Shared definitions for the composite-moduli part (Section 7 of the paper). -/
noncomputable section
namespace VT.Comp
open Finset

variable {m : ℕ} [NeZero m]

/-- `mu θ K j` is the character sum μ_K(j) = ∑_{k ∈ K} θ^{j k}. -/
def mu (θ : ℂ) (K : Finset (Fin m)) (j : ℕ) : ℂ := ∑ k ∈ K, θ ^ (j * k.val)

/-- K is invariant under a nonzero translation of Z/m. -/
def Periodic (K : Finset (Fin m)) : Prop := ∃ d : Fin m, d ≠ 0 ∧ ∀ k, k ∈ K ↔ k + d ∈ K

end VT.Comp

/-- The conditions (i)-(iv) of Theorem 1.3 on the modulus m = n+1. -/
def VT.CompCond (m : ℕ) : Prop :=
  (Odd m ∧ m.primeFactors.card ≤ 3) ∨
  (∃ p q r s : ℕ, p.Prime ∧ q.Prime ∧ r.Prime ∧ s.Prime ∧ Odd p ∧ Odd q ∧ Odd r ∧ Odd s ∧
    p ≠ q ∧ p ≠ r ∧ p ≠ s ∧ q ≠ r ∧ q ≠ s ∧ r ≠ s ∧ m = p * q * r * s) ∨
  (Even m ∧ m.primeFactors.card ≤ 3) ∨
  (∃ a p q r : ℕ, (a = 1 ∨ a = 2) ∧ p.Prime ∧ q.Prime ∧ r.Prime ∧ Odd p ∧ Odd q ∧ Odd r ∧
    p ≠ q ∧ p ≠ r ∧ q ≠ r ∧ m = 2 ^ a * p * q * r)

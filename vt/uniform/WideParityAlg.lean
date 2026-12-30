import Mathlib

/-! The operator identity in characteristic two. Multiplication is composition,
with the rightmost factor acting first. -/
namespace VT.WideParity
section Algebra
variable {R : Type} [Ring R]
variable (A B T : R)
local notation "P" => (A + B)

/-- At r = 2^j, the commutator with the leading-zero operator is A P^(r-1) B. -/
theorem dyadic_op (h2 : ∀ a : R, a + a = 0)
    (hp : T * P = P * T) (ha : T * A = A * T + A * B)
    (hb : T * B = B * T + A * B) (j : ℕ) :
    let r := 2^j
    let W := P^(r-1)
    (T^r * A = A * T^r + A * W * B) ∧
    (T^r * B = B * T^r + A * W * B) ∧
    ((T+B)^r = T^r + W * B) := by
  induction j with
  | zero => simp [ha,hb]
  | succ j ih =>
    let r := 2^j
    let W := P^(r-1)
    let S := T^r
    have hpos : r ≥ 1 := Nat.one_le_pow _ _ (by decide)
    have hs : 2^(j+1) = r+r := by simp [r,pow_succ,Nat.mul_two]
    have hw : P^(r+r-1) = W * P * W := by
      unfold W
      rw [← pow_succ, ← pow_add]
      congr 1
      omega
    have hc : S * W = W * S :=
      ((show Commute T P from hp).pow_pow r (r-1)).eq
    change (S * A = A * S + A * W * B) ∧ (S * B = B * S + A * W * B) ∧
      ((T+B)^r = S + W * B) at ih
    obtain ⟨hA,hB,hU⟩ := ih
    have hM : S * (A * W * B) =
        A * W * B * S + A * (W * P * W) * B := by
      calc
        _ = (S * A) * W * B := by simp only [mul_assoc]
        _ = (A * S + A * W * B) * W * B := by rw [hA]
        _ = A * W * (S * B) + A * W * B * W * B := by
          rw [add_mul, add_mul, mul_assoc A S, hc]
          simp only [mul_assoc]
        _ = _ := by rw [hB]; noncomm_ring
    have hstep (X : R) (hx : S * X = X * S + A * W * B) :
        S * S * X = X * (S * S) + A * (W * P * W) * B := by
      rw [mul_assoc S S, hx, mul_add, ← mul_assoc S X, hx, add_mul, hM]
      rw [← add_assoc, add_assoc (X * S * S), h2]
      simp only [add_zero, mul_assoc]
    dsimp only
    rw [hs, pow_add, pow_add, hw, hU]
    refine ⟨hstep A hA, hstep B hB, ?_⟩
    change (S + W * B) * (S + W * B) = S * S + W * P * W * B
    rw [add_mul, mul_add, mul_add, ← mul_assoc S W, hc, mul_assoc W S, hB, mul_add]
    have hh := h2 (W * B * S)
    rw [← mul_assoc W B S]
    calc
      _ = S * S + W * P * W * B + (W * B * S + W * B * S) := by noncomm_ring
      _ = _ := by rw [hh,add_zero]

end Algebra
end VT.WideParity

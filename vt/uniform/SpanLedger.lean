import AxisGroups

namespace VT.Span
open Del Finset VT.Axis VT.Rounded

def pending (n : ℕ) (C : Finset Word) (r : Row) :=
  ((∑ y ∈ missing n C, r.f y) + ∑ x ∈ C, pay r.f x % r.divisor) / r.divisor

theorem charge_gap {n : ℕ} {C : Finset Word}
    (L : C ⊆ words Bool (n+1)) (H : Correct C) (r : Row) :
    (∑ x ∈ C, charge x r) + r.factor * pending n C r =
      r.factor * (cube n r.f / r.divisor) := by
  by_cases hd : r.divisor = 0
  · simp [charge,pending,hd]
  have e := partition_outputs L H r.f
  simp_rw [← pay_eq, ← cube_eq] at e
  have ep : (∑ x ∈ C, pay r.f x) =
      (∑ x ∈ C, pay r.f x % r.divisor) +
        r.divisor * ∑ x ∈ C, pay r.f x / r.divisor := by
    rw [mul_sum,← sum_add_distrib]
    exact sum_congr rfl fun x _ => (Nat.mod_add_div _ _).symm
  simp only [charge,← mul_sum, pending]
  rw [← mul_add, ← e, ep]
  rw [show ∀ a b c : ℕ, a + r.divisor*b + c = (c+a) + r.divisor*b from by intros; omega]
  rw [Nat.add_mul_div_left _ _ (Nat.pos_of_ne_zero hd),add_comm]

def events (n : ℕ) (C : Finset Word) (R : ℕ → Row) (k : ℕ) :=
  ∑ i ∈ range k, (R i).factor * pending n C (R i)

theorem sparse_gap {n : ℕ} {C : Finset Word} (L : C ⊆ words Bool (n+1))
    (H : Correct C) (R : ℕ → Row) (k : ℕ) (hint : Word → ℕ) :
    (∑ x ∈ C, sparse R x 64 k (hint x)) + events n C R k ≤ sumBudget R n k := by
  apply le_trans (Nat.add_le_add_right (sum_le_sum (s := C)
    (fun x _ => sparse_le R x 64 k (hint x))) _)
  rw [sum_comm,events,← sum_add_distrib]
  simp_rw [charge_gap L H]
  induction k with
  | zero => simp [sumBudget]
  | succ k ih =>
    rw [sum_range_succ,sumBudget]
    exact Nat.add_le_add ih le_rfl

def extra (p : Word → ℕ) (q : ℕ → ℕ × ℕ) (k : ℕ) (u : Word → ℕ)
    (G : Groups) (g : ℕ) (v : Word → ℕ) (a : ℕ) (x : Word) :=
  pay p x + sparse (Fan13.Support.getRow q) x 64 k (u x) + readGroups G x 64 g (v x) - a

def bill (p : Word → ℕ) (q : ℕ → ℕ × ℕ) (k : ℕ) (u : Word → ℕ)
    (G : Groups) (g : ℕ) (v : Word → ℕ) (a : ℕ) (C : Finset Word) :=
  (∑ x ∈ C, extra p q k u G g v a x) + (∑ y ∈ missing 12 C, p y) +
    events 12 C (Fan13.Support.getRow q) k

theorem bound (p : Word → ℕ) (q : ℕ → ℕ × ℕ) (s : ℕ → List ℕ)
    (k : ℕ) (u : Word → ℕ) (G : Groups) (g : ℕ) (v : Word → ℕ) (a B : ℕ)
    (ver : cube 13 (Axis.check p (Fan13.Support.getRow q) k u G g v a 0) = 0)
    (valid : Fan13.Support.checked q s k = true)
    (cost : cube 12 p + Fan13.Support.total q s k + groupCap G g = B)
    (gg : Good G g) {C : Finset Word} (L : C ⊆ words Bool 13) (H : Correct C) :
    C.card * a + bill p q k u G g v a C ≤ B := by
  let R := Fan13.Support.getRow q
  rw [cube_eq] at ver cost
  have ok (x : Word) (hx : x ∈ C) :
      a + extra p q k u G g v a x ≤ pay p x + sparse R x 64 k (u x) + readGroups G x 64 g (v x) := by
    have hh := (single_le_sum (f := Axis.check p R k u G g v a 0)
      (fun _ _ => Nat.zero_le _) (L hx)).trans ver.le
    unfold Axis.check at hh
    simp only [Axis.mass,ite_self,add_zero] at hh
    unfold extra
    dsimp [R] at *
    split at hh <;> omega
  have ht := sum_le_sum ok
  rw [sum_add_distrib,sum_const,smul_eq_mul,sum_add_distrib,sum_add_distrib] at ht
  have hp := partition_outputs L H p
  simp_rw [← pay_eq] at hp
  have hs := (sparse_gap L H R k u).trans (Fan13.Support.upper q s _ valid)
  have hc := gg C L H v
  unfold bill
  dsimp [R] at *
  omega
end VT.Span
#print axioms VT.Span.charge_gap
#print axioms VT.Span.bound

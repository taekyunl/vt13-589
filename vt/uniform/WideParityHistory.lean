import WideParityBase

/-! A deletion history chooses a distinct output at each step.
Positions for bitAt start at zero. -/
namespace VT.WideParity
open Del Finset

def histories : ℕ → Word → ℕ
  | 0, _ => 1
  | t+1, x => ∑ y ∈ ball x, histories t y

def bitAt (x : Word) (i : ℕ) : K := if x[i]? = some true then 1 else 0

lemma T_power_empty (j : ℕ) :
    (T^(2^j)) emptyWord = (A * P^(2^j-1)) emptyWord := by
  induction j with
  | zero => simpa using T_empty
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
      ((show Commute T P from T_P).pow_pow r (r-1)).eq
    have ha : S * A = A * S + A * W * B := (power_rules j).1
    change S emptyWord = (A * W) emptyWord at ih
    rw [hs,pow_add,hw]
    change (S*S) emptyWord = (A * (W * P * W)) emptyWord
    rw [Module.End.mul_apply, ih, ← Module.End.mul_apply, ← mul_assoc S A, ha,
      add_mul,mul_assoc A S W,hc,← mul_assoc A W S, LinearMap.add_apply,
      Module.End.mul_apply (A*W) S, ih, ← Module.End.mul_apply]
    have hm : A * W * (A * W) + A * W * B * W = A * (W * P * W) := by
      unfold P
      noncomm_ring
    exact congrArg (fun D : E => D emptyWord) hm

lemma P_cons (f : V) (c : Bool) (x : Word) : P f (c::x) = f x := by
  cases c <;> simp [P,A,B]

lemma P_power (f : V) (x : Word) (k : ℕ) (hk : k ≤ x.length) :
    (P^k) f x = f (x.drop k) := by
  induction k generalizing x with
  | zero => simp
  | succ k ih =>
    cases x with
    | nil => simp at hk
    | cons c x =>
      rw [pow_succ', Module.End.mul_apply, P_cons, List.drop_succ_cons]
      exact ih x (by simpa using hk)

lemma full (x : Word) (k : ℕ) (hk : x.length = k) : (P^k) emptyWord x = 1 := by
  subst k
  rw [P_power _ _ _ le_rfl]
  simp [emptyWord]

lemma histories_op (t k : ℕ) (x : Word) (hx : x.length = k+t) :
    (histories t x : K) = (U^t) ((P^k) emptyWord) x := by
  induction t generalizing x with
  | zero => simpa [histories] using (full x k (by simpa using hx)).symm
  | succ t ih =>
    rw [histories, Nat.cast_sum, pow_succ', Module.End.mul_apply,U_apply]
    exact sum_congr rfl fun y hy => ih y (by have := length_ball hy; omega)

lemma shifted_bit (b : Bool) (i j : ℕ) (x : Word) (hx : x.length = i+j+1) :
    (P^i) (L b ((P^j) emptyWord)) x =
      (if b then 0 else 1) + bitAt x i := by
  rw [P_power _ _ _ (by omega)]
  have he : bitAt x i = bitAt (x.drop i) 0 := by
    simp [bitAt,List.getElem?_drop]
  rw [he]
  have hl : (x.drop i).length = j+1 := by rw [List.length_drop]; omega
  cases h : x.drop i with
  | nil => rw [h] at hl; simp at hl
  | cons c y =>
    rw [h] at hl
    have hy : y.length = j := by simpa using hl
    rw [L_cons,full _ _ hy]
    cases b <;> cases c <;> simp [bitAt]
    exact (twoK _).symm

/-- For every length n at least r and every power r of two, the parity of
r successive deletions only depends on the two mirror bits r and n+1-r. -/
theorem history_parity (j : ℕ) (x : Word) (hx : 2^j ≤ x.length) :
    (histories (2^j) x : K) =
      1 + bitAt x (2^j-1) + bitAt x (x.length-2^j) := by
  let r := 2^j
  let k := x.length-r
  have hr : r ≥ 1 := Nat.one_le_pow _ _ (by decide)
  have hlen : x.length = k+r := by unfold k r; omega
  have hc : T^r * P^k = P^k * T^r :=
    ((show Commute T P from T_P).pow_pow r k).eq
  have hpow : U^r = T^r + P^(r-1) * B := (power_rules j).2.2
  rw [histories_op r k x hlen, hpow, LinearMap.add_apply, Pi.add_apply,
    ← Module.End.mul_apply (T^r), hc, Module.End.mul_apply (P^k)]
  have ht : (T^r) emptyWord = (A * P^(r-1)) emptyWord := T_power_empty j
  rw [ht, Module.End.mul_apply A, Module.End.mul_apply (P^(r-1))]
  unfold A B
  rw [shifted_bit false k (r-1) x (by omega), shifted_bit true (r-1) k x (by omega)]
  change 1 + bitAt x k + (0 + bitAt x (r-1)) = 1 + bitAt x (r-1) + bitAt x k
  abel

#print axioms history_parity
end VT.WideParity

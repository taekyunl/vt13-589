import Next13Residual

/-! A residual price upper bound can also forbid individual candidates at equality. -/
namespace VT.Residual
open Del Finset

def surcharge (keep : Word → Bool) (e : ℕ) (x : Word) : ℕ :=
  if keep x then 0 else e+1

def audit (blocked price : Word → ℕ) (a e : ℕ) (keep : Word → Bool) (x : Word) : ℕ :=
  if 0 < pay blocked x ∨ a + surcharge keep e x ≤ pay price x then 0 else 1

theorem core_card (n : ℕ) (g : Word → Bool) :
    (core n g).card = cube (n+1) (fun x => if g x then 1 else 0) := by
  rw [cube_eq,← sum_filter,sum_const,smul_eq_mul,mul_one]
  rfl

theorem residual_keep {n : ℕ} {C : Finset Word}
    (L : C ⊆ words Bool (n+1)) (H : Correct C)
    (blocked price : Word → ℕ) (a k t e : ℕ) (g keep : Word → Bool)
    (hs : core n g ⊆ C) (hc : k + t ≤ C.card)
    (hh : cube (n+1) (fun x => if g x then pay blocked x else 0) = cube n blocked)
    (hk : cube (n+1) (fun x => if g x then 1 else 0) = k)
    (hr : cube (n+1) (audit blocked price a e keep) = 0)
    (hb : cube n price ≤ t*a + e) :
    ∀ x ∈ C \ core n g, keep x = true := by
  let R := C \ core n g
  have hsize := card_sdiff_add_card_eq_card hs
  rw [core_card,hk] at hsize
  have hmul : t*a ≤ R.card*a := Nat.mul_le_mul_right _ (by unfold R; omega)
  rw [cube_eq,← sum_filter,cube_eq] at hh
  change ∑ x ∈ core n g, pay blocked x = _ at hh
  have he := partition_outputs L H blocked
  simp_rw [← pay_eq] at he
  have hu := sum_sdiff hs (f:=fun x => pay blocked x)
  have hsub : R ⊆ C := sdiff_subset
  have hl : R ⊆ words Bool (n+1) := hsub.trans L
  rw [cube_eq] at hr hb
  have hp (x : Word) (hx : x ∈ R) : a + surcharge keep e x ≤ pay price x := by
    have hz := single_le_sum (f:=fun x => pay blocked x) (fun _ _ => Nat.zero_le _) hx
    have ht : ¬ 0 < pay blocked x := by unfold R at hz; omega
    have hv := (single_le_sum (f:=audit blocked price a e keep)
      (fun _ _ => Nat.zero_le _) (hl hx)).trans hr.le
    simpa [audit,ht] using hv
  have hu' := sum_le_sum hp
  rw [sum_add_distrib,sum_const,smul_eq_mul] at hu'
  have hR : Correct R := fun x hx y hy => H x (hsub hx) y (hsub hy)
  have htot := partition_outputs hl hR price
  simp_rw [← pay_eq] at htot
  intro x hx
  have hz := single_le_sum (f:=surcharge keep e) (fun _ _ => Nat.zero_le _) (show x ∈ R from hx)
  by_contra hn
  rw [surcharge,if_neg hn] at hz
  omega

#print axioms residual_keep
end VT.Residual

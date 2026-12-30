import UniformBody
noncomputable section
namespace VT.Uniform
open Finset
open scoped Fin.CommRing
variable {w d k : ℕ} [NeZero w] {ζ : ℂ}

def ch (ζ : ℂ) (t : Fin w) := ζ ^ t.val

theorem ch_add (hζ : IsPrimitiveRoot ζ w) (x y : Fin w) :
    ch ζ (x+y) = ch ζ x * ch ζ y := by
  rw [ch, Fin.val_add, VT.Grade.pow_congr hζ.pow_eq_one (Nat.mod_modEq _ _),pow_add]
  rfl

theorem ch_sub (hζ : IsPrimitiveRoot ζ w) (x y : Fin w) :
    ch ζ (x-y) = ch ζ x * (ch ζ y)⁻¹ := by
  have h := ch_add hζ (x-y) y
  rw [sub_add_cancel] at h
  rw [h, mul_inv_cancel_right₀ (show ch ζ y ≠ 0 from pow_ne_zero _ (hζ.ne_zero (NeZero.ne _)))]

theorem ch_mul (hζ : IsPrimitiveRoot ζ w) (x y : Fin w) :
    ch ζ (x*y) = ζ ^ (x.val*y.val) := by
  rw [ch, Fin.val_mul, VT.Grade.pow_congr hζ.pow_eq_one (Nat.mod_modEq _ _)]

theorem ch_sum {I : Type} (hζ : IsPrimitiveRoot ζ w) (s : Finset I) (t : I → Fin w) :
    ch ζ (∑ i ∈ s, t i) = ∏ i ∈ s, ch ζ (t i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [ch]
  | @insert a s ha ih => rw [sum_insert ha,prod_insert ha,ch_add hζ,ih]

def phase (x : Word w d) (u v : Word w (d+1)) : Fin w :=
  v 0 + ∑ i : Fin d, x i * (v i.succ - u i.succ)

def diagTerm (ζ : ℂ) (a : ExpVec w) (x : Word w d) : ℂ :=
  ∑ u : Word w (d+1), ∑ v : Word w (d+1), ch ζ (phase x u v) * entry a a u v

def generic (v u : Word w (d+1)) : Prop :=
  ∀ S : Finset (Fin d), S.Nonempty → ∑ i ∈ S, v i.succ ≠ ∑ i ∈ S, u i.succ

end VT.Uniform

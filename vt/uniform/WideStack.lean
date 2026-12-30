import WideSquare
import WideSupport

/-! Triangular elimination for an arbitrary number of consecutive grades.
    Additional vanishing conditions above gap two are explicit. -/
namespace VT.Wide
open Finset VT.Cross VT.Sloane
variable {n : ℕ}

def Inside (C : Finset (Vec n)) (f : Amp n) : Prop := ∀ x, f x ≠ 0 → x ∈ C

def Vanish (C : Finset (Vec n)) (d : ℕ) : Prop :=
  ∀ f : Amp n, Inside C f → ∀ x ∈ C, ((T n 1)^d) f x = 0

theorem short_vanish {C : Finset (Vec n)} (hc : CorrectsSingleDeletion C)
    {d : ℕ} (hd : 0 < d) (hu : d ≤ 2) (hn : d < n+1) : Vanish C d := by
  intro f hf x hx
  have hh : T n 1 ^ d = T n d := by
    interval_cases d
    · rw [pow_one]
    · rw [pow_two,T_square (by decide) (by omega)]
  rw [hh]
  by_contra h
  obtain ⟨y,hy,he,i,j,he'⟩ := T_spec hd hu hn f x h
  have eq := hc x hx y (hf _ hy) i j he'
  subst y
  have h0 : 0 ≡ d [MOD n+1] := Nat.ModEq.add_left_cancel' (sc x) (by simpa using he)
  unfold Nat.ModEq at h0
  rw [Nat.mod_eq_of_lt hn] at h0
  simp at h0
  omega

def AtGrade (a : ℕ) (f : Amp n) : Prop := ∀ x, f x ≠ 0 → sc x ≡ a [MOD n+1]

theorem transport (hn : 0 < n) {a : ℕ} {f : Amp n} (h : AtGrade (a+1) f) :
    AtGrade a (T n 1 f) := by
  intro x hx
  obtain ⟨y,hy,he,_⟩ := T_spec (by decide) (by decide) (by omega) f x hx
  exact Nat.ModEq.add_right_cancel' 1 (he.symm.trans (h y hy))

def pack (F : ℕ → Amp n) (k : ℕ) : Amp n :=
  ∑ i ∈ range (k+1), ((T n 1)^i) (F i)

theorem pack_succ (F : ℕ → Amp n) (k : ℕ) :
    pack F (k+1) = F 0 + T n 1 (pack (fun i => F (i+1)) k) := by
  unfold pack
  rw [sum_range_succ',map_sum,add_comm]
  simp only [pow_zero,Module.End.one_apply,pow_succ',Module.End.mul_apply]

theorem pack_grade (hn : 0 < n) (a k : ℕ) (F : ℕ → Amp n)
    (hF : ∀ i ≤ k, AtGrade (a+i) (F i)) : AtGrade a (pack F k) := by
  induction k generalizing a F with
  | zero => simpa [pack] using hF 0 le_rfl
  | succ k ih =>
    rw [pack_succ]
    have h := transport hn (ih (a+1) (fun i => F (i+1)) (by
      intro i hi
      rw [show a+1+i = a+(i+1) by omega]
      exact hF _ (by omega)))
    intro x hx
    by_cases he : F 0 x = 0
    · exact h _ (by simpa [he] using hx)
    exact hF 0 (by omega) x he

theorem pack_head {C : Finset (Vec n)} {k : ℕ}
    (hv : ∀ d, 0 < d → d ≤ k → Vanish C d)
    (F : ℕ → Amp n) (hf : ∀ i ≤ k, Inside C (F i)) (x : Vec n) (hx : x ∈ C) :
    pack F k x = F 0 x := by
  rw [pack, Finset.sum_apply, sum_eq_single_of_mem 0 (mem_range.mpr (by omega))]
  · simp
  · intro i hi hi0
    have hh := Nat.le_of_lt_succ (mem_range.mp hi)
    exact hv i (by omega) hh (F i) (hf i hh) x hx

theorem unpack {C : Finset (Vec n)} (hk : ∃ r : ℕ, n+1 = 2^r) (k : ℕ)
    (hv : ∀ d, 0 < d → d ≤ k → Vanish C d)
    (F G : ℕ → Amp n) (hf : ∀ i ≤ k, Inside C (F i)) (hg : ∀ i ≤ k, Inside C (G i))
    (he : pack F k = pack G k) : ∀ i ≤ k, F i = G i := by
  induction k generalizing F G with
  | zero =>
    intro i hi
    rw [show i = 0 by omega]
    simpa [pack] using he
  | succ k ih =>
    have h0 : F 0 = G 0 := by
      funext x
      by_cases hx : x ∈ C
      · rw [← pack_head hv F hf x hx,← pack_head hv G hg x hx,he]
      have H : F 0 x = 0 := by by_contra h; exact hx (hf 0 (by omega) _ h)
      have K : G 0 x = 0 := by by_contra h; exact hx (hg 0 (by omega) _ h)
      exact H.trans K.symm
    rw [pack_succ, pack_succ G, h0, add_right_inj] at he
    rintro (_|i) hi
    · exact h0
    · exact ih (fun d hd h => hv d hd (by omega)) (fun j => F (j+1)) (fun j => G (j+1))
        (fun j hj => hf _ (by omega)) (fun j hj => hg _ (by omega))
        (T_inj hk he) i (by omega)

end VT.Wide
#print axioms VT.Wide.unpack

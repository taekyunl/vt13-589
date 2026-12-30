import Fan13Data
import RigidPairs

namespace VT.Fan13.Support
open Del Finset VT.Rounded
def make : List ℕ → ℕ
  | [] => 0
  | a::l => 2^a ||| make l
theorem inside (i : ℕ) (l : List ℕ) (h : ((make l >>> i) % 2) ≠ 0) :
    i ∈ l := by
  have ht : (make l).testBit i = true := by
    rw [Nat.testBit_eq_decide_div_mod_eq, ← Nat.shiftRight_eq_div_pow]
    exact decide_eq_true (by omega)
  clear h
  induction l with
  | nil => simp [make] at ht
  | cons x l ih =>
    simp only [make,Nat.testBit_or,Nat.testBit_two_pow,Bool.or_eq_true,decide_eq_true_eq] at ht
    exact List.mem_cons.mpr (ht.imp (by intro e;omega) ih)

theorem small (l : List ℕ) :
    cube 12 (fun y => (make l >>> bits y) % 2) ≤ l.length := by
  let S := (words Bool 12).filter (fun y => (make l >>> bits y) % 2 ≠ 0)
  have h : S.image bits ⊆ l.toFinset := by
    intro i hi
    obtain ⟨y,hy,rfl⟩ := mem_image.mp hi
    exact List.mem_toFinset.mpr (inside _ _ (mem_filter.mp hy).2)
  have inj : Set.InjOn bits (↑S : Set Word) := by
    intro x hx y hy
    exact Residual.label_unique
      ((mem_words.mp (mem_filter.mp hx).1).trans (mem_words.mp (mem_filter.mp hy).1).symm)
  rw [cube_eq]
  trans ∑ y ∈ words Bool 12, if (make l >>> bits y) % 2 ≠ 0 then 1 else (0:ℕ)
  · apply sum_le_sum
    intro y _
    split <;> omega
  · rw [← sum_filter,sum_const,smul_eq_mul,mul_one]
    change S.card ≤ _
    rw [← card_image_of_injOn inj]
    exact (card_le_card h).trans (List.toFinset_card_le l)


def source (i : ℕ) : ℕ × ℕ := raw[i]?.getD (0,0)
def getRow (q : ℕ → ℕ × ℕ) (i : ℕ) : Row :=
  ⟨fun y => ((q i).1 >>> bits y) % 2,(q i).2,2⟩
variable (q : ℕ → ℕ × ℕ)

def checked (support : ℕ → List ℕ) : ℕ → Bool
  | 0 => true
  | k+1 => checked support k && make (support k) == (q k).1
def total (support : ℕ → List ℕ) : ℕ → ℕ
  | 0 => 0
  | k+1 => total support k + (q k).2 * ((support k).length / 2)
theorem upper (support : ℕ → List ℕ) (k : ℕ) (h : checked q support k = true) :
    sumBudget (getRow q) 12 k ≤ total q support k := by
  induction k with
  | zero => exact le_rfl
  | succ k ih =>
    rw [checked,Bool.and_eq_true,beq_iff_eq] at h
    rw [sumBudget,total]
    refine Nat.add_le_add (ih h.1) ?_
    have hh := small (support k)
    rw [h.2] at hh
    exact Nat.mul_le_mul_left (q k).2 (Nat.div_le_div_right hh)
end VT.Fan13.Support
#print axioms VT.Fan13.Support.upper

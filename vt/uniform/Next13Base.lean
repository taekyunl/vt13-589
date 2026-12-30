import VTBase
/-! Kernel evaluation of the weighted output costs, adapted from VTCheck, VTHoles and VTSparse. -/
namespace VT
open Finset Del
def bits : Word → ℕ
  | [] => 0
  | b::x => b.toNat + 2 * bits x

/-- Skip deletions except at the end of a run, and charge each remaining
output once. No finite-set operations enter the evaluation. -/
def pay (f : Word → ℕ) : Word → ℕ
  | [] => 0
  | b::x => (if x.head? = some b then 0 else f x) + pay (fun y => f (b::y)) x

theorem pay_eq (f : Word → ℕ) (x : Word) :
    pay f x = ∑ y ∈ ball x, f y := by
  induction x generalizing f with
  | nil => simp [pay]
  | cons b x ih =>
    have hi : Function.Injective (List.cons b) := fun _ _ h => (List.cons.inj h).2
    rw [pay, ball, ih]
    split
    · rw [zero_add, sum_image hi.injOn]
    · rename_i h
      have hn : x ∉ (ball x).image (List.cons b) := by
        intro hm
        obtain ⟨z,_,hz⟩ := mem_image.mp hm
        exact h (by rw [← hz]; rfl)
      rw [sum_insert hn, sum_image hi.injOn]

def cube : ℕ → (Word → ℕ) → ℕ
  | 0, f => f []
  | n+1, f => cube n (fun y => f (false::y)) + cube n (fun y => f (true::y))

theorem cube_eq (n : ℕ) (f : Word → ℕ) :
    cube n f = ∑ x ∈ words Bool n, f x := by
  induction n generalizing f with
  | zero =>
    have h : words Bool 0 = {[]} := by ext; simp
    simp [cube, h]
  | succ n ih =>
    have h : words Bool (n+1) =
        ((words Bool n).image (List.cons false)) ∪ ((words Bool n).image (List.cons true)) := by
      ext x
      cases x with
      | nil => simp
      | cons b y => cases b <;> simp
    have hd : Disjoint ((words Bool n).image (List.cons false))
        ((words Bool n).image (List.cons true)) := by
      rw [disjoint_left]
      intro x hx hy
      obtain ⟨y,_,rfl⟩ := mem_image.mp hx
      simp at hy
    have hi (b : Bool) : Function.Injective (List.cons b) := fun _ _ h => (List.cons.inj h).2
    rw [cube, ih, ih, h, sum_union hd, sum_image (hi false).injOn, sum_image (hi true).injOn]


end VT


/-! Uncovered outputs are accounted for before rounding. -/
namespace VT
open Del Finset
def missing (n : ℕ) (C : Finset Word) := words Bool n \ C.biUnion ball

theorem partition_outputs {n : ℕ} {C : Finset Word}
    (L : C ⊆ words Bool (n+1)) (H : Correct C)
    {R : Type*} [AddCommMonoid R] (f : Word → R) :
    (∑ x ∈ C, ∑ y ∈ ball x, f y) + (∑ y ∈ missing n C, f y) =
      ∑ y ∈ words Bool n, f y := by
  have hd : (C : Set Word).PairwiseDisjoint ball := by
    intro x hx z hz hne
    exact disjoint_left.mpr fun y hy hy' => hne (H x hx z hz y hy hy')
  have hs : C.biUnion ball ⊆ words Bool n := by
    intro y hy
    obtain ⟨x,hx,hy⟩ := mem_biUnion.mp hy
    exact mem_words.mpr (Nat.succ.inj ((length_ball hy).trans (mem_words.mp (L hx))))
  unfold missing
  rw [← sum_biUnion hd, add_comm, sum_sdiff hs]

namespace Rounded
structure Row where
  f : Word → ℕ
  factor : ℕ
  divisor : ℕ

def value (x : Word) : List Row → ℕ
  | [] => 0
  | r::rs => r.factor * (pay r.f x / r.divisor) + value x rs

def bound (n : ℕ) : List Row → ℕ
  | [] => 0
  | r::rs => r.factor * (cube n r.f / r.divisor) + bound n rs

theorem one_row {n : ℕ} {C : Finset Word} (L : C ⊆ words Bool (n+1)) (H : Correct C)
    (f : Word → ℕ) (k : ℕ) :
    (∑ x ∈ C, pay f x / k) ≤ cube n f / k := by
  by_cases hk : k = 0
  · simp [hk]
  rw [Nat.le_div_iff_mul_le (Nat.pos_of_ne_zero hk),sum_mul]
  refine (sum_le_sum (s := C) (fun x _ => Nat.div_mul_le_self (pay f x) k)).trans ?_
  simp_rw [pay_eq,cube_eq]
  exact (Nat.le_add_right _ _).trans (partition_outputs L H f).le

theorem total {n : ℕ} {C : Finset Word} (L : C ⊆ words Bool (n+1)) (H : Correct C)
    (rows : List Row) : (∑ x ∈ C, value x rows) ≤ bound n rows := by
  induction rows with
  | nil => simp [value,bound]
  | cons r rs ih =>
    simp only [value,bound,sum_add_distrib,← mul_sum]
    exact Nat.add_le_add (Nat.mul_le_mul_left _ (one_row L H _ _)) ih

def fail (p : Word → ℕ) (d a : ℕ) (rs : List Row) (x : Word) : ℕ :=
  if a ≤ pay (fun y => d + p y) x + value x rs then 0 else 1

theorem via_table {n : ℕ} {C : Finset Word} (L : C ⊆ words Bool (n+1)) (H : Correct C)
    (p : Word → ℕ) (d a : ℕ) (rs : List Row) (b : ℕ)
    (h : cube (n+1) (fail p d a rs) = 0)
    (hb : cube n (fun y => d + p y) + bound n rs = b) :
    C.card * a + (missing n C).card * d ≤ b := by
  rw [cube_eq] at h
  have hs (x : Word) (hx : x ∈ C) : a ≤ pay (fun y => d + p y) x + value x rs := by
    have hv := (single_le_sum (f := fail p d a rs) (fun _ _ => Nat.zero_le _) (L hx)).trans h.le
    unfold fail at hv
    split at hv <;> omega
  have hu := sum_le_sum hs
  rw [sum_const,smul_eq_mul,sum_add_distrib] at hu
  simp_rw [pay_eq] at hu
  have hm : (missing n C).card * d ≤ ∑ y ∈ missing n C, (d + p y) := by
    simp [sum_add_distrib]
  rw [← hb,cube_eq,← partition_outputs L H]
  have := total L H rs
  omega

end Rounded
end VT
#print axioms VT.partition_outputs
#print axioms VT.Rounded.via_table


/-! Sparse evaluation of sums of rounded inequalities. A list of decreasing
indices may be proposed separately for each word. Incorrect hints can
only weaken the bound. -/
namespace VT.Rounded
open Del Finset

def charge (x : Word) (r : Row) : ℕ := r.factor * (pay r.f x / r.divisor)

def sparse (R : ℕ → Row) (x : Word) : ℕ → ℕ → ℕ → ℕ
  | 0, _, _ => 0
  | t+1, k, ix =>
    let i := ix % 1024
    if 0 < i ∧ i ≤ k then
      charge x (R (i-1)) + sparse R x t (i-1) (ix / 1024)
    else 0

theorem sparse_le (R : ℕ → Row) (x : Word) (t k ix : ℕ) :
    sparse R x t k ix ≤ ∑ i ∈ range k, charge x (R i) := by
  induction t generalizing k ix with
  | zero => simp [sparse]
  | succ t ih =>
    rw [sparse]
    split
    · rename_i h
      refine le_trans ?_ (sum_le_sum_of_subset (f := fun i => charge x (R i))
        (range_mono (show ix % 1024 - 1 + 1 ≤ k by omega)))
      rw [sum_range_succ,add_comm]
      exact Nat.add_le_add (ih _ _) le_rfl
    · exact Nat.zero_le _

def sumBudget (R : ℕ → Row) (n : ℕ) : ℕ → ℕ
  | 0 => 0
  | k+1 => sumBudget R n k + (R k).factor * (cube n (R k).f / (R k).divisor)

theorem sparse_total {n : ℕ} {C : Finset Word} (L : C ⊆ words Bool (n+1))
    (H : Correct C) (R : ℕ → Row) (t k : ℕ) (hint : Word → ℕ) :
    (∑ x ∈ C, sparse R x t k (hint x)) ≤ sumBudget R n k := by
  refine (sum_le_sum (fun x _ => sparse_le R x t k (hint x))).trans ?_
  rw [sum_comm]
  induction k with
  | zero => simp [sumBudget]
  | succ k ih =>
    rw [sum_range_succ,sumBudget]
    simp only [charge,← mul_sum] at ih ⊢
    exact Nat.add_le_add ih (Nat.mul_le_mul_left _ (one_row L H _ _))

def bad (p : Word → ℕ) (d a : ℕ) (R : ℕ → Row) (t k : ℕ)
    (hint : Word → ℕ) (x : Word) : ℕ :=
  if a ≤ pay (fun y => d + p y) x + sparse R x t k (hint x) then 0 else 1

theorem via_sparse {n : ℕ} {C : Finset Word} (L : C ⊆ words Bool (n+1)) (H : Correct C)
    (p : Word → ℕ) (d a : ℕ) (R : ℕ → Row) (t k : ℕ) (hint : Word → ℕ) (b : ℕ)
    (h : cube (n+1) (bad p d a R t k hint) = 0)
    (hb : cube n (fun y => d + p y) + sumBudget R n k = b) :
    C.card * a + (missing n C).card * d ≤ b := by
  rw [cube_eq] at h
  have hs (x : Word) (hx : x ∈ C) : a ≤ pay (fun y => d + p y) x + sparse R x t k (hint x) := by
    have hv := (single_le_sum (f := bad p d a R t k hint) (fun _ _ => Nat.zero_le _) (L hx)).trans h.le
    unfold bad at hv
    split at hv <;> omega
  have hu := sum_le_sum hs
  rw [sum_const,smul_eq_mul,sum_add_distrib] at hu
  simp_rw [pay_eq] at hu
  have hm : (missing n C).card * d ≤ ∑ y ∈ missing n C, (d + p y) := by
    simp [sum_add_distrib]
  rw [← hb,cube_eq,← partition_outputs L H]
  have := sparse_total L H R t k hint
  omega

end VT.Rounded
#print axioms VT.Rounded.via_sparse

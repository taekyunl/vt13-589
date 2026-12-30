import WideThree

/-! A one-step injection in a product of chains, at every rank
strictly above its middle. B precedes A within a slot. -/
namespace VT.Wide
open Finset

def height (A B : ℕ → ℕ) (i : ℕ) : ℤ :=
  (∑ j ∈ range (i+1), (B j : ℤ)) - ∑ j ∈ range i, (A j : ℤ)

structure Peak (m : ℕ) (A B : ℕ → ℕ) (i : ℕ) : Prop where
  lt : i < m
  best : ∀ j < m, height A B j ≤ height A B i
  first : ∀ j < i, height A B j < height A B i

theorem peak_exists (m : ℕ) (A B : ℕ → ℕ)
    (h : (∑ j ∈ range m, A j) < ∑ j ∈ range m, B j) :
    ∃ i, Peak m A B i ∧ 0 < B i := by
  have hm : 0 < m := by by_contra! he; simp [Nat.eq_zero_of_le_zero he] at h
  obtain ⟨k,hk,hmax⟩ := exists_max_image (range m) (height A B) ⟨0,mem_range.mpr hm⟩
  have he : ∃ i : ℕ, i < m ∧ height A B i = height A B k :=
    ⟨k,mem_range.mp hk,rfl⟩
  let i := Nat.find he
  obtain ⟨hi,heq⟩ : i < m ∧ height A B i = height A B k := Nat.find_spec he
  have hf : ∀ j < i, height A B j < height A B i := by
    intro j hj
    rw [heq]
    exact lt_of_le_of_ne (hmax j (mem_range.mpr (by omega)))
      (fun e => Nat.find_min he hj ⟨by omega,e⟩)
  refine ⟨i,⟨hi,fun j hj => (hmax j (mem_range.mpr hj)).trans_eq heq.symm,hf⟩,?_⟩
  by_cases h0 : i = 0
  · have hlast : 0 < height A B (m-1) := by
      have he : (∑ j ∈ range m, (A j : ℤ)) < ∑ j ∈ range m, (B j : ℤ) := by
        exact_mod_cast h
      have hl : (∑ j ∈ range m, (A j : ℤ)) =
          (∑ j ∈ range (m-1), (A j : ℤ)) + A (m-1) := by
        rw [← sum_range_succ, Nat.sub_add_cancel hm]
      unfold height
      rw [Nat.sub_add_cancel hm]
      omega
    have hp := hlast.trans_le ((hmax _ (mem_range.mpr (by omega))).trans_eq heq.symm)
    simpa [height,h0] using hp
  · have hs := hf (i-1) (by omega)
    unfold height at hs
    rw [Nat.sub_add_cancel (show 1 ≤ i by omega),sum_range_succ] at hs
    have hl : (∑ j ∈ range i, (A j : ℤ)) =
        (∑ j ∈ range (i-1), (A j : ℤ)) + A (i-1) := by
      rw [← sum_range_succ,Nat.sub_add_cancel (by omega)]
    omega

def Move (A B X Y : ℕ → ℕ) (i : ℕ) : Prop :=
  ∀ j, X j = A j + (if i = j then 1 else 0) ∧ B j = Y j + (if i = j then 1 else 0)

theorem moved {A B X Y : ℕ → ℕ} {i : ℕ} (h : Move A B X Y i) (k : ℕ) :
    height A B k = height X Y k + (if i ≤ k then 1 else 0) + (if i < k then 1 else 0) := by
  have diff (m : ℕ) (P Q : ℕ → ℕ) (hp : ∀ j, P j = Q j + (if i = j then 1 else 0)) :
      (∑ j ∈ range m, (P j : ℤ)) = (∑ j ∈ range m, (Q j : ℤ)) +
        (if i < m then 1 else 0) := by
    simp only [hp,Nat.cast_add,Nat.cast_ite,Nat.cast_zero,Nat.cast_one,sum_add_distrib]
    simp
  unfold height
  rw [diff _ B Y (fun j => (h j).2),diff _ X A (fun j => (h j).1)]
  simp only [Nat.lt_succ_iff]
  ring

theorem move_no_lt {A B A' B' X Y : ℕ → ℕ} {m i j : ℕ}
    (hi : Peak m A B i) (hj : Peak m A' B' j)
    (h : Move A B X Y i) (h' : Move A' B' X Y j) : ¬ i < j := by
  intro hij
  have e := hi.best j hj.lt
  have e' := hj.first i hij
  rw [moved h,moved h] at e
  rw [moved h',moved h'] at e'
  split_ifs at e e' <;> omega

theorem move_unique {A B A' B' X Y : ℕ → ℕ} {m i j : ℕ}
    (hi : Peak m A B i) (hj : Peak m A' B' j)
    (h : Move A B X Y i) (h' : Move A' B' X Y j) : A = A' ∧ B = B' := by
  have he := le_antisymm (le_of_not_gt (move_no_lt hj hi h' h)) (le_of_not_gt (move_no_lt hi hj h h'))
  subst j
  constructor <;> funext k <;> have := h k <;> have := h' k <;> omega

end VT.Wide
#print axioms VT.Wide.peak_exists
#print axioms VT.Wide.move_unique

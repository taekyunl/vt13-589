import Mathlib

/-! Exclusion on a power-of-two circle in characteristic two. -/
namespace VT.Cyclic
open Finset

variable {m : ℕ} [NeZero m]

def step (i : Fin m) : Fin m := i + 1

def act (F : Finset (Fin m) → ZMod 2) (s : Finset (Fin m)) : ZMod 2 :=
  ∑ i ∈ s, if step i ∈ s then 0 else F (insert (step i) (s.erase i))

open scoped Fin.CommRing

variable {ι : Type} [Fintype ι] [DecidableEq ι]

/-- Move just one labelled particle by d. -/
private def jump (d : ℕ) (t : ι → Fin m) (i j : ι) : Fin m :=
  if j = i then t j + (Nat.cast d : Fin m) else t j

omit [Fintype ι] in
private theorem jump_comm (d : ℕ) (t : ι → Fin m) (i j : ι) :
    jump d (jump d t i) j = jump d (jump d t j) i := by
  funext k
  simp only [jump]
  split_ifs <;> rfl

omit [Fintype ι] in
private theorem jump_double (d : ℕ) (t : ι → Fin m) (i : ι) :
    jump d (jump d t i) i = jump (d+d) t i := by
  funext k
  by_cases h : k = i <;> simp [jump,h, add_assoc]

private theorem offdiag_zero (A : ι → ι → ZMod 2) (hA : ∀ i j, A i j = A j i) :
    (∑ i : ι, ∑ j ∈ univ.erase i, A i j) = 0 := by
  classical
  rw [sum_sigma']
  refine sum_involution (fun p _ => ⟨p.2,p.1⟩) ?_ ?_ ?_ ?_
  · intro p _
    exact (congrArg (A p.1 p.2 + ·) (hA p.2 p.1)).trans (CharTwo.add_self_eq_zero _)
  · intro p hp _ he
    exact (mem_erase.mp (mem_sigma.mp hp).2).1 (congrArg Sigma.fst he)
  · intro p hp
    exact mem_sigma.mpr ⟨mem_univ _,mem_erase.mpr
      ⟨(mem_erase.mp (mem_sigma.mp hp).2).1.symm,mem_univ _⟩⟩
  · intro p _
    rfl

private theorem double_zero {d : ℕ} (g : (ι → Fin m) → ZMod 2)
    (h : ∀ t, (∑ i, g (jump d t i)) = 0) (t : ι → Fin m) :
    (∑ i, g (jump (d+d) t i)) = 0 := by
  have hc : (∑ i, ∑ j ∈ univ.erase i, g (jump d (jump d t i) j)) = 0 :=
    offdiag_zero (fun i j => g (jump d (jump d t i) j)) (fun i j => congrArg g (jump_comm d t i j))
  calc
    _ = (∑ i, g (jump (d+d) t i)) + (∑ i, ∑ j ∈ univ.erase i, g (jump d (jump d t i) j)) :=
      by rw [hc, add_zero]
    _ = ∑ i, ∑ j, g (jump d (jump d t i) j) := by
      rw [← sum_add_distrib]
      refine sum_congr rfl fun i _ => ?_
      rw [← jump_double]
      exact add_sum_erase univ (fun j => g (jump d (jump d t i) j)) (mem_univ i)
    _ = 0 := sum_eq_zero fun i _ => h _

private theorem labelled_zero (hk : ∃ k : ℕ, m = 2^k) (ho : Odd (Fintype.card ι))
    (g : (ι → Fin m) → ZMod 2) (h : ∀ t, (∑ i, g (jump 1 t i)) = 0) (t : ι → Fin m) :
    g t = 0 := by
  have hd : ∀ (k : ℕ) (t : ι → Fin m), (∑ i, g (jump (2^k) t i)) = 0 := by
    intro k
    induction k with
    | zero => simpa only [pow_zero] using h
    | succ k ih =>
      rw [pow_succ, mul_two]
      exact double_zero g ih
  obtain ⟨k,he⟩ := hk
  have hs := hd k t
  have hj : ∀ i, jump m t i = t := by
    intro i
    funext j
    simp [jump]
  simp only [← he, hj, sum_const, card_univ, nsmul_eq_mul] at hs
  obtain ⟨l,hl⟩ := ho
  have h2 : (2 : ZMod 2) = 0 := by decide
  simpa only [hl, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_one, h2,
    zero_mul, zero_add, one_mul] using hs

/-- The labelled coefficient is zero when particles collide. -/
private def lifted (F : Finset (Fin m) → ZMod 2) (t : ι → Fin m) : ZMod 2 :=
  if (univ.image t).card = Fintype.card ι then F (univ.image t) else 0

omit [NeZero m] [DecidableEq ι] in
private theorem lifted_noninj (F : Finset (Fin m) → ZMod 2) {t : ι → Fin m}
    (h : ¬ Function.Injective t) : lifted F t = 0 := by
  unfold lifted
  rw [if_neg]
  simpa only [← card_univ, card_image_iff, coe_univ, Set.injOn_univ] using h

omit [NeZero m] [DecidableEq ι] in
private theorem lifted_inj (F : Finset (Fin m) → ZMod 2) {t : ι → Fin m}
    (h : Function.Injective t) : lifted F t = F (univ.image t) := by
  rw [lifted, card_image_of_injective _ h, card_univ, if_pos rfl]

private theorem jump_image (t : ι → Fin m) (i : ι) :
    univ.image (jump 1 t i) = insert (step (t i)) ((univ.erase i).image t) := by
  have he : (univ.erase i).image (jump 1 t i) = (univ.erase i).image t := by
    refine image_congr fun j hj => ?_
    simp [jump,(mem_erase.mp hj).1]
  have h := image_insert (jump 1 t i) i (univ.erase i)
  rw [insert_erase (mem_univ i), he] at h
  simpa [jump, step] using h

omit [NeZero m] in
private theorem collision {t : ι → Fin m} {i j : ι} (he : t i = t j) (hn : i ≠ j) :
    (univ.erase i).image t = univ.image t := by
  apply Subset.antisymm (image_mono t (erase_subset _ _))
  intro x hx
  obtain ⟨k,_,rfl⟩ := mem_image.mp hx
  by_cases hk : k = i
  · subst k
    exact mem_image.mpr ⟨j,mem_erase.mpr ⟨hn.symm,mem_univ _⟩,he.symm⟩
  exact mem_image.mpr ⟨k,mem_erase.mpr ⟨hk,mem_univ _⟩,rfl⟩

private theorem sum_collision (F : Finset (Fin m) → ZMod 2) {t : ι → Fin m}
    (h : ¬ Function.Injective t) : (∑ i, lifted F (jump 1 t i)) = 0 := by
  unfold Function.Injective at h
  push Not at h
  obtain ⟨i,j,he,hn⟩ := h
  have hdist : univ.image (jump 1 t i) = univ.image (jump 1 t j) := by
    rw [jump_image, jump_image, collision he hn, collision he.symm hn.symm, he]
  have hval : lifted F (jump 1 t i) = lifted F (jump 1 t j) := by
    unfold lifted
    rw [hdist]
  rw [← sum_subset (subset_univ ({i,j} : Finset ι)) ?_, sum_pair hn, hval,
    CharTwo.add_self_eq_zero]
  intro k _ hk
  simp only [mem_insert, mem_singleton, not_or] at hk
  apply lifted_noninj
  intro h
  exact hn (h (by simp [jump, Ne.symm hk.1, Ne.symm hk.2, he]))

private theorem step_ne (hm : 2 ≤ m) (i : Fin m) : step i ≠ i := by
  intro he
  have h : (1 : Fin m) = 0 := add_left_cancel (show i+1 = i+0 by simpa [step] using he)
  exact (show m ≠ 1 by omega) (Fin.one_eq_zero_iff.mp h)

private theorem lifted_jump (hm : 2 ≤ m) (F : Finset (Fin m) → ZMod 2)
    {t : ι → Fin m} (hin : Function.Injective t) (i : ι) :
    lifted F (jump 1 t i) = if step (t i) ∈ univ.image t then 0
      else F (insert (step (t i)) ((univ.image t).erase (t i))) := by
  have hi : t i ∈ univ.image t := mem_image_of_mem t (mem_univ i)
  have hp : 0 < Fintype.card ι := Fintype.card_pos_iff.mpr ⟨i⟩
  rw [lifted, jump_image, image_erase hin]
  by_cases hs : step (t i) ∈ univ.image t
  · have he := mem_erase.mpr ⟨step_ne hm _, hs⟩
    rw [if_pos hs, insert_eq_of_mem he, card_erase_of_mem hi,
      card_image_of_injective _ hin, card_univ, if_neg (by omega)]
  · have he : step (t i) ∉ (univ.image t).erase (t i) := fun h => hs (mem_erase.mp h).2
    rw [if_neg hs, card_insert_of_notMem he, card_erase_of_mem hi,
      card_image_of_injective _ hin, card_univ, if_pos (by omega)]

private theorem sum_lifted (hm : 2 ≤ m) (ho : Odd (Fintype.card ι))
    (F : Finset (Fin m) → ZMod 2) (h : ∀ s, Odd s.card → act F s = 0) (t : ι → Fin m) :
    (∑ i, lifted F (jump 1 t i)) = 0 := by
  by_cases hin : Function.Injective t
  · have ht : Odd (univ.image t).card := by rwa [card_image_of_injective _ hin, card_univ]
    have hs := h _ ht
    rw [act, sum_image hin.injOn] at hs
    simpa only [lifted_jump hm F hin] using hs
  · exact sum_collision F hin

/-- On an odd-cardinality layer of a nontrivial power-of-two cycle the
exclusion operator has trivial kernel. Label the particles and extend
by zero on collisions. In characteristic two the cross terms cancel
under each squaring, until the jump size equals the circumference. -/
theorem odd_vanish {m : ℕ} [NeZero m] (hk : ∃ k : ℕ, m = 2^k) (hm : 2 ≤ m)
    (F : Finset (Fin m) → ZMod 2) (h : ∀ s, Odd s.card → act F s = 0) :
    ∀ s, Odd s.card → F s = 0 := by
  intro s hs
  have ho : Odd (Fintype.card s) := by simpa using hs
  let t : s → Fin m := Subtype.val
  have ht : Function.Injective t := Subtype.val_injective
  have he : univ.image t = s := by
    ext i
    simp [t]
  have hz := labelled_zero hk ho (lifted F) (sum_lifted hm ho F h) t
  rwa [lifted_inj F ht, he] at hz

end VT.Cyclic

#print axioms VT.Cyclic.odd_vanish

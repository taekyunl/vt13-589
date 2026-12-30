/-
The two definitions vtZero and CorrectsSingleDeletion and the target proposition
are adapted from Google DeepMind's FormalConjectures/Arxiv/math.0207197/VTOptimality.lean
at https://github.com/google-deepmind/formal-conjectures/blob/5f2098d5aa4410777edbbc2d49b5b8671eec7835/FormalConjectures/Arxiv/math.0207197/VTOptimality.lean
Changes include a fresh namespace, the local import and equivalence proofs.

Copyright 2026 The Formal Conjectures Authors.
Licensed under the Apache License, Version 2.0 (the "License").
You may not use this file except in compliance with the License.
You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software
distributed under the License is distributed on an "AS IS" BASIS,
WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied.
See the License for the specific language governing permissions and
limitations under the License.
-/
import VTBase

/-! Equivalence of Sloane's Conjecture 2.6 on Fin n → Bool with the
list formulation, including the empty word. -/
namespace VT.Sloane
open Del Finset

def vtZero (n : ℕ) : Finset (Fin n → Bool) :=
  Finset.univ.filter fun x ↦ (∑ i : Fin n, if x i then i.val + 1 else 0) % (n + 1) = 0

def CorrectsSingleDeletion {n : ℕ} (C : Finset (Fin n → Bool)) : Prop :=
  ∀ x ∈ C, ∀ y ∈ C, ∀ i j : Fin n,
    (List.ofFn x).eraseIdx i.val = (List.ofFn y).eraseIdx j.val → x = y

variable {n : ℕ}

lemma wt_ofFn (x : Fin n → Bool) : wt (List.ofFn x) = ∑ i, (x i).toNat := by
  induction n with
  | zero => simp [wt]
  | succ n ih =>
    rw [List.ofFn_succ, wt, ih, Fin.sum_univ_succ]
    exact Nat.add_comm _ _

lemma score_ofFn (x : Fin n → Bool) :
    score (List.ofFn x) = ∑ i : Fin n, if x i then i.val + 1 else 0 := by
  induction n with
  | zero => simp [score]
  | succ n ih =>
    have htail : (∑ i : Fin n, if x i.succ then i.succ.val + 1 else 0) =
        (∑ i : Fin n, if x i.succ then i.val + 1 else 0) +
          ∑ i : Fin n, (x i.succ).toNat := by
      rw [← sum_add_distrib]
      refine sum_congr rfl fun i _ => ?_
      cases x i.succ <;> simp
    rw [Fin.sum_univ_succ, List.ofFn_succ, score, ih, wt, wt_ofFn, htail]
    dsimp
    cases x 0 <;> simp
    omega

private lemma erase_mem {x : Word} {i : ℕ} (hi : i < x.length) :
    x.eraseIdx i ∈ ball x := by
  induction x generalizing i with
  | nil => simp at hi
  | cons b x ih =>
    cases i with
    | zero => exact left b x
    | succ i =>
      simpa only [List.eraseIdx_cons_succ] using
        prepend b (ih (i:=i) (by simpa using hi))

private lemma erase_at (u v : Word) (b : Bool) :
    (u ++ b :: v).eraseIdx u.length = u ++ v := by
  induction u with
  | nil => rfl
  | cons c u ih => simp [ih]

lemma ball_ofFn_iff {x : Fin n → Bool} {z : Word} :
    z ∈ ball (List.ofFn x) ↔ ∃ i : Fin n, (List.ofFn x).eraseIdx i.val = z := by
  constructor
  · intro h
    obtain ⟨u,v,b,he,rfl⟩ := mem_ball.mp h
    have hl := congrArg List.length he
    simp only [List.length_ofFn, List.length_append, List.length_cons] at hl
    exact ⟨⟨u.length, by omega⟩, by rw [he]; exact erase_at u v b⟩
  · rintro ⟨i,rfl⟩
    exact erase_mem (by simp)

def asWords (C : Finset (Fin n → Bool)) : Finset Word := C.image List.ofFn

@[simp] theorem card_asWords (C : Finset (Fin n → Bool)) : (asWords C).card = C.card :=
  card_image_of_injective _ List.ofFn_injective

theorem asWords_subset (C : Finset (Fin n → Bool)) : asWords C ⊆ words Bool n := by
  intro y hy
  obtain ⟨x,_,rfl⟩ := mem_image.mp hy
  simp

theorem asWords_vtZero (n : ℕ) : asWords (vtZero n) = VT.zero n := by
  ext y
  constructor
  · intro h
    obtain ⟨x,hx,rfl⟩ := mem_image.mp h
    exact mem_zero.mpr ⟨List.length_ofFn, by rw [score_ofFn]; exact (mem_filter.mp hx).2⟩
  · intro h
    obtain ⟨hy,h0⟩ := mem_zero.mp h
    obtain ⟨x,_,rfl⟩ := mem_image.mp (show y ∈ words Bool n from mem_words.mpr hy)
    rw [score_ofFn] at h0
    exact mem_image.mpr ⟨x,mem_filter.mpr ⟨mem_univ _,h0⟩,rfl⟩

theorem asWords_surj {C : Finset Word} (hC : C ⊆ words Bool n) :
    ∃ B : Finset (Fin n → Bool), asWords B = C := by
  refine ⟨univ.filter (fun x => List.ofFn x ∈ C), ?_⟩
  ext y
  constructor
  · intro h
    obtain ⟨x,hx,rfl⟩ := mem_image.mp h
    exact (mem_filter.mp hx).2
  · intro h
    obtain ⟨x,_,rfl⟩ := mem_image.mp (hC h)
    exact mem_image.mpr ⟨x,mem_filter.mpr ⟨mem_univ _,h⟩,rfl⟩

theorem correct_iff (C : Finset (Fin n → Bool)) :
    CorrectsSingleDeletion C ↔ Correct (asWords C) := by
  constructor
  · intro h u hu v hv y hy hy'
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hu
    obtain ⟨z,hz,rfl⟩ := mem_image.mp hv
    obtain ⟨i,hi⟩ := ball_ofFn_iff.mp hy
    obtain ⟨j,hj⟩ := ball_ofFn_iff.mp hy'
    exact congrArg List.ofFn (h x hx z hz i j (hi.trans hj.symm))
  · intro h x hx z hz i j he
    apply List.ofFn_injective
    exact h _ (mem_image_of_mem List.ofFn hx) _ (mem_image_of_mem List.ofFn hz) _
      (ball_ofFn_iff.mpr ⟨i,rfl⟩) (ball_ofFn_iff.mpr ⟨j,he.symm⟩)

theorem vtZero_correct (n : ℕ) : CorrectsSingleDeletion (vtZero n) := by
  rw [correct_iff, asWords_vtZero]
  exact zero_correct n

@[simp] theorem card_vtZero (n : ℕ) : (vtZero n).card = (VT.zero n).card := by
  rw [← asWords_vtZero, card_asWords]

/-- At each length, the list formulation is equivalent to the complete
conclusion of vtZero_optimal in the Formal Conjectures statement. -/
theorem optimal_iff (n : ℕ) :
    VT.Optimal n ↔ CorrectsSingleDeletion (vtZero n) ∧
      ∀ C : Finset (Fin n → Bool), CorrectsSingleDeletion C → C.card ≤ (vtZero n).card := by
  constructor
  · intro h
    refine ⟨vtZero_correct n, fun C hc => ?_⟩
    rw [card_vtZero, ← card_asWords C]
    exact h _ (asWords_subset C) ((correct_iff C).mp hc)
  · intro h C hC hc
    obtain ⟨B,rfl⟩ := asWords_surj hC
    rw [card_asWords, ← card_vtZero]
    exact h.2 B ((correct_iff B).mpr hc)

theorem all_lengths_iff :
    (∀ n, VT.Optimal n) ↔ ∀ n : ℕ, CorrectsSingleDeletion (vtZero n) ∧
      ∀ C : Finset (Fin n → Bool), CorrectsSingleDeletion C → C.card ≤ (vtZero n).card :=
  forall_congr' optimal_iff

end VT.Sloane

#print axioms VT.Sloane.vtZero_correct
#print axioms VT.Sloane.optimal_iff
#print axioms VT.Sloane.all_lengths_iff

import Mathlib

namespace Del

variable {α : Type} [DecidableEq α]

def ball : List α → Finset (List α)
  | [] => ∅
  | a :: x => if x.head? = some a then (ball x).image (List.cons a)
      else insert x ((ball x).image (List.cons a))

@[simp] theorem ball_nil : ball ([] : List α) = ∅ := rfl

def words (α : Type) [DecidableEq α] [Fintype α] (n : ℕ) : Finset (List α) :=
  Finset.univ.image (fun f : Fin n → α => List.ofFn f)

@[simp] theorem mem_words [Fintype α] {x : List α} {n : ℕ} :
    x ∈ words α n ↔ x.length = n := by
  simp only [words, Finset.mem_image, Finset.mem_univ, true_and]
  constructor
  · rintro ⟨f, rfl⟩
    simp
  · rintro rfl
    exact ⟨x.get, List.ofFn_get x⟩

@[simp] theorem card_words (α : Type) [DecidableEq α] [Fintype α] (n : ℕ) :
    (words α n).card = Fintype.card α ^ n := by
  unfold words
  rw [Finset.card_image_of_injective _ List.ofFn_injective]
  simp

theorem mem_ball {x y : List α} :
    y ∈ ball x ↔ ∃ u v : List α, ∃ a : α, x = u ++ a :: v ∧ y = u ++ v := by
  induction x generalizing y with
  | nil => simp
  | cons a x ih =>
    have hx : x ∈ ball (a :: x) := by
      rw [ball]
      split
      · rename_i h
        cases x with
        | nil => simp at h
        | cons b w =>
          simp at h
          subst b
          exact Finset.mem_image.mpr ⟨w, ih.mpr ⟨[], w, a, rfl, rfl⟩, rfl⟩
      · exact Finset.mem_insert_self _ _
    constructor
    · intro h
      have hy : y = x ∨ y ∈ (ball x).image (List.cons a) := by
        rw [ball] at h
        split at h
        · exact .inr h
        · exact Finset.mem_insert.mp h
      rcases hy with rfl | h
      · exact ⟨[], y, a, rfl, rfl⟩
      obtain ⟨w, hw, rfl⟩ := Finset.mem_image.mp h
      obtain ⟨u, v, b, rfl, rfl⟩ := ih.mp hw
      exact ⟨a :: u, v, b, rfl, rfl⟩
    · rintro ⟨_ | ⟨c,u⟩, v, b, h, rfl⟩
      · simp at h
        exact h.2 ▸ hx
      · simp at h
        obtain ⟨rfl, rfl⟩ := h
        have hh : a :: (u ++ v) ∈ (ball (u ++ b :: v)).image (List.cons a) := Finset.mem_image.mpr
          ⟨u ++ v, ih.mpr ⟨u, v, b, rfl, rfl⟩, rfl⟩
        rw [ball]
        split
        · exact hh
        · exact Finset.mem_insert_of_mem hh

theorem length_ball {x y : List α} (h : y ∈ ball x) :
    y.length + 1 = x.length := by
  obtain ⟨u,v,b,rfl,rfl⟩ := mem_ball.mp h
  simp [add_assoc]

end Del

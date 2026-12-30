import MidWord

/-! Two successive insertions of a one can be made in either order.
The labels are the numbers of zeros to the left of the inserted ones. -/
namespace VT.Rise
open Del Finset VT.Wide

def width (u : Word) := u.length + 1 - wt u
def put (u : Word) (i : ℕ) := parent u (wt u + 1 + i)
def fan (u : Word) := (range (width u)).image (put u)

theorem put_spec {u : Word} {i : ℕ} (hi : i < width u) :
    u ∈ ball (put u i) ∧ (put u i).length = u.length + 1 ∧
      wt (put u i) = wt u + 1 ∧ width (put u i) = width u ∧
      score (put u i) = score u + (wt u + 1 + i) := by
  unfold width at *
  unfold put
  obtain ⟨h,s,w⟩ := parent_spec u (wt u + 1 + i) (by omega)
  rw [if_neg (by omega)] at w
  have := length_ball h
  exact ⟨h,this.symm,w,by omega,s⟩

theorem put_run {u : Word} {i : ℕ} (hi : i < width u) (j : ℕ) :
    run true (put u i) j = run true u j + if i = j then 1 else 0 := by
  induction u generalizing i j with
  | nil =>
    have : i = 0 := by simp [width,wt] at hi; omega
    cases j <;> simp [this,put,parent,wt,run]
  | cons b u ih =>
    cases b with
    | true =>
      have h : i < width u := by simp [width,wt] at hi ⊢; omega
      have he : put (true::u) i = true::put u i := by
        unfold put
        rw [parent,wt]
        simp only [Bool.toNat_true]
        rw [if_neg (by omega),if_neg (by omega)]
        congr 2
        omega
      rw [he]
      cases j with
      | zero => simp [run,ih h 0]; omega
      | succ j => simpa [run] using ih h (j+1)
    | false =>
      cases i with
      | zero =>
        have he : put (false::u) 0 = true::false::u := by
          unfold put
          rw [parent,wt]
          simp
        rw [he]
        cases j <;> simp [run]
      | succ i =>
        have h : i < width u := by simp [width,wt] at hi ⊢; omega
        have he : put (false::u) (i+1) = false::put u i := by
          unfold put
          rw [parent,wt]
          simp only [Bool.toNat_false]
          rw [if_neg (by omega),if_neg (by omega)]
          congr 2
        rw [he]
        cases j with
        | zero => simp [run]
        | succ j => simpa [run] using ih h j

theorem put_comm {u : Word} {i j : ℕ} (hi : i < width u) (hj : j < width u) :
    put (put u i) j = put (put u j) i := by
  have pi := put_spec hi
  have pj := put_spec hj
  have h : j < width (put u i) := pi.2.2.2.1.symm ▸ hj
  have g : i < width (put u j) := pj.2.2.2.1.symm ▸ hi
  apply run_inj true
  · rw [(put_spec h).2.1,(put_spec g).2.1,pi.2.1,pj.2.1]
  intro l
  rw [put_run h,put_run g,put_run hi,put_run hj]
  omega

theorem put_inj {u : Word} {i j : ℕ} (hi : i < width u) (hj : j < width u)
    (he : put u i = put u j) : i = j := by
  have s := (put_spec hi).2.2.2.2
  rw [he,(put_spec hj).2.2.2.2] at s
  omega

theorem fan_card (u : Word) : (fan u).card = width u := by
  unfold fan
  rw [card_image_of_injOn,card_range]
  exact fun _ h _ g => put_inj (mem_range.mp h) (mem_range.mp g)

theorem mem_fan {x u : Word} : x ∈ fan u ↔ u ∈ ball x ∧ wt x = wt u + 1 := by
  unfold fan
  constructor
  · rintro hx
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hx
    have := put_spec (mem_range.mp hi)
    exact ⟨this.1,this.2.2.1⟩
  · rintro ⟨h,w⟩
    obtain ⟨d,hd,rfl⟩ := as_parent h
    have v := (parent_spec u d hd).2.2
    split at v
    · omega
    refine mem_image.mpr ⟨d-(wt u+1),mem_range.mpr (by unfold width; omega),?_⟩
    unfold put
    rw [show wt u + 1 + (d-(wt u+1)) = d by omega]

theorem wt_ball {x u : Word} (h : u ∈ ball x) :
    wt x = wt u ∨ wt x = wt u + 1 := by
  obtain ⟨d,hd,rfl⟩ := as_parent h
  rw [(parent_spec u d hd).2.2]
  split <;> simp

end VT.Rise

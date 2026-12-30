import VTLevel
namespace VT.Level
open Del Finset

private theorem wt_append (x z : Word) : wt (x ++ z) = wt x + wt z := by
  induction x with
  | nil => simp [wt]
  | cons b x ih => simp only [List.cons_append,wt,ih]; omega

private theorem score_append (x z : Word) :
    score (x ++ z) = score x + score z + x.length * wt z := by
  induction x with
  | nil => simp [score]
  | cons b x ih =>
    simp only [List.cons_append,score,wt,wt_append,ih,List.length_cons, Nat.add_mul, one_mul]
    omega

theorem wt_reverse (x : Word) : wt x.reverse = wt x := by
  induction x with
  | nil => rfl
  | cons b x ih => simp [wt_append,ih,wt]

theorem score_reverse (x : Word) : score x.reverse + score x = (x.length+1) * wt x := by
  induction x with
  | nil => simp [score,wt]
  | cons b x ih =>
    simp only [List.reverse_cons,score_append,List.length_reverse,score,wt,List.length_cons]
    nlinarith

theorem count_rev (n k : ℕ) (s : ℤ) :
    count n k s = count n k (((n:ℤ)+1)*k - s) := by
  unfold count
  refine card_bij' (fun x _ => x.reverse) (fun x _ => x.reverse) ?_ ?_
    (fun _ _ => List.reverse_reverse _) (fun _ _ => List.reverse_reverse _)
  all_goals
    intro x hx
    simp only [mem_filter,mem_words,List.length_reverse,wt_reverse] at hx ⊢
    have h := score_reverse x
    rw [hx.1,hx.2.1] at h
    have h' : (score x.reverse : ℤ) + score x = ((n:ℤ)+1)*k := by exact_mod_cast h
    exact ⟨hx.1,hx.2.1,by omega⟩

theorem split_head (n k : ℕ) (s : ℤ) :
    count (n+1) (k+1) (s+(↑k+1)) = count n k s + count n (k+1) s := by
  let f (n k : ℕ) (s : ℤ) := (words Bool n).filter fun x =>
    wt x = k ∧ (score x : ℤ) = s
  have he : f (n+1) (k+1) (s+(↑k+1)) =
      ((f n k s).image (List.cons true)) ∪ ((f n (k+1) s).image (List.cons false)) := by
    ext x
    cases x with
    | nil => simp [f]
    | cons b x =>
      cases b <;> simp [f,score,wt] <;> omega
  have hi (b : Bool) : Function.Injective (List.cons (α:=Bool) b) :=
    fun _ _ h => (List.cons.inj h).2
  have hd : Disjoint ((f n k s).image (List.cons true))
      ((f n (k+1) s).image (List.cons false)) := by
    rw [disjoint_left]
    intro x hx hy
    obtain ⟨z,_,rfl⟩ := mem_image.mp hx
    simp at hy
  change (f (n+1) (k+1) (s+(↑k+1))).card = (f n k s).card + (f n (k+1) s).card
  rw [he,card_union_of_disjoint hd,card_image_of_injective _ (hi true),
    card_image_of_injective _ (hi false)]

end VT.Level
#print axioms VT.Level.count_rev
#print axioms VT.Level.split_head

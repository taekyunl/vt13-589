import WideRunProps
import WideRuns
import WidePeak

/-! For each jump r, match the entire low-weight region simultaneously.
    No hypothesis on the original checksum or on n is needed. -/
namespace VT.Wide
open Finset Del

lemma join_weight (x z : Word) : wt (x ++ z) = wt x + wt z := by
  induction x with
  | nil => simp [wt]
  | cons b x ih => simp only [List.cons_append,wt,ih]; omega

lemma rev_weight (x : Word) : wt x.reverse = wt x := by
  induction x with
  | nil => rfl
  | cons b x ih => simp [join_weight,ih,wt]

def Up (n r : ℕ) (x z : Word) : Prop :=
  ∃ L R U V : Word, ∃ i : ℕ, x = L.reverse ++ R ∧ z = U.reverse ++ V ∧
    L.length + 1 = r ∧ U.length = r ∧ R.length = n + 1 - r ∧ V.length = n-r ∧
    Peak (n+1) (run true L) (run false R) i ∧
    Move (run true L) (run false R) (run true U) (run false V) i

theorem up_unique {n r : ℕ} {x x' z : Word}
    (h : Up n r x z) (h' : Up n r x' z) : x = x' := by
  obtain ⟨L,R,U,V,i,rfl,rfl,hL,hU,hR,_,hi,hm⟩ := h
  obtain ⟨L',R',U',V',j,rfl,he,hL',hU',hR',_,hj,hm'⟩ := h'
  have hu : U.reverse = U'.reverse := by
    simpa [← hU, show U'.length = U.length by omega] using congrArg (List.take r) he
  have huu := List.reverse_injective hu
  subst U'
  have hv : V = V' := List.append_cancel_left he
  subst V'
  obtain ⟨hl,hr⟩ := move_unique hi hj hm hm'
  have hl' := run_inj true (x:=L) (y:=L') (by omega) (congrFun hl)
  have hr' := run_inj false (x:=R) (y:=R') (by omega) (congrFun hr)
  rw [hl',hr']

theorem up_exists {n r : ℕ} {x : Word} (hx : x.length = n)
    (h₁ : wt x < r) (h₂ : wt x + r ≤ n) :
    ∃ z : Word, Up n r x z ∧ z.length = n ∧ wt z = wt x + 1 ∧
      score z = score x + r ∧ ∃ y ∈ ball x, y ∈ ball z := by
  let L := (x.take (r-1)).reverse
  let R := x.drop (r-1)
  have hx' : x = L.reverse ++ R := by simp [L,R]
  have hL : L.length+1 = r := by simp [L,hx]; omega
  have hR : R.length = n+1-r := by simp [R,hx]; omega
  have hw : wt x = wt L + wt R := by
    calc
      _ = wt (L.reverse ++ R) := congrArg wt hx'
      _ = _ := by rw [join_weight,rev_weight]
  have hb : (∑ j ∈ range (n+1),run true L j) < ∑ j ∈ range (n+1),run false R j := by
    rw [run_true_sum _ _ (by omega),run_false_sum _ _ (by omega)]
    omega
  obtain ⟨i,hp,hi⟩ := peak_exists _ _ _ hb
  have hlim : i ≤ L.length - wt L := by have := run_false_pos hi; omega
  obtain ⟨hl,hr,hw₁,hw₂,he,hb'⟩ := transfer_spec L R i hlim hi
  let U := (transfer L R i).1
  let V := (transfer L R i).2
  refine ⟨U.reverse ++ V,⟨L,R,U,V,i,hx',rfl,hL,hl.trans hL, hR,?_,hp,
    transfer_runs L R i hlim hi⟩,?_,?_,?_,?_⟩
  · unfold V; omega
  · simp only [List.length_append,List.length_reverse,U,V]; omega
  · rw [join_weight,rev_weight,hw]; unfold U V; omega
  · rw [← hx',hL] at he
    exact he
  · rw [← hx'] at hb'
    exact hb'

end VT.Wide
#print axioms VT.Wide.up_unique
#print axioms VT.Wide.up_exists

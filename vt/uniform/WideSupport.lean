import WideOps
/-! The first and second open steps are supported on erasure conflicts. -/
namespace VT.Wide
open Finset VT.Cross VT.Sloane
variable {n : ℕ}

def sc (x : Vec n) := score (List.ofFn x)

theorem change_bit (x : Vec n) (i : Fin n) (b : Bool) :
    sc (Function.update x i b) + (if x i then i.val+1 else 0) =
      sc x + (if b then i.val+1 else 0) := by
  unfold sc
  rw [score_ofFn,score_ofFn, ← add_sum_erase _ _ (mem_univ i), ← add_sum_erase _ (fun j =>
    if x j then j.val+1 else 0) (mem_univ i)]
  have eq : (∑ j ∈ univ.erase i, if Function.update x i b j then j.val+1 else 0) =
      ∑ j ∈ univ.erase i, if x j then j.val+1 else 0 := by
    refine sum_congr rfl fun j hj => ?_
    rw [Function.update_of_ne (mem_erase.mp hj).1]
  rw [eq,Function.update_self]
  omega

def Clash (x y : Vec n) : Prop := ∃ a b : Fin n,
  (List.ofFn x).eraseIdx a.val = (List.ofFn y).eraseIdx b.val

theorem edge_spec {i j : ℕ} (h : i < j) (hj : j ≤ n+1)
    (hd : j-i ≤ 2) (ht : j-i < n+1) (f : Amp n) (x : Vec n)
    (hx : edge n i j f x ≠ 0) :
    ∃ y, f y ≠ 0 ∧ sc y ≡ sc x + (j-i) [MOD n+1] ∧ Clash x y := by
  rw [edge,Module.End.mul_apply] at hx
  by_cases hi : i = 0
  · subst i
    let q : Fin n := ⟨j-1,by omega⟩
    have hj' : j ≤ n := by omega
    rw [site, dif_neg (by omega),Module.End.one_apply,
      site, dif_pos ⟨h,hj'⟩] at hx
    change localOp q false f x ≠ 0 at hx
    rw [local_apply] at hx
    split at hx
    next hq =>
      refine ⟨Function.update x q true,hx,?_,flip_conflict _ _ q
        (fun k hk => Function.update_of_ne hk _ _)⟩
      have e := change_bit x q true
      simp only [hq,Bool.false_eq_true,↓reduceIte,Nat.add_zero] at e
      rw [e, show q.val+1 = j-0 by simp [q]; omega]
    next => contradiction
  let p : Fin n := ⟨i-1, by omega⟩
  let z := Function.update x p false
  rw [site,dif_pos ⟨by omega,by omega⟩] at hx
  change localOp p true (site n j false f) x ≠ 0 at hx
  rw [local_apply] at hx
  have hp : x p = true := by by_contra hf; simp [hf] at hx
  rw [if_pos hp] at hx
  change site n j false f z ≠ 0 at hx
  have e : sc z + i = sc x := by
    have e' := change_bit x p false
    simpa [z,hp,show p.val+1 = i by simp [p]; omega] using e'
  by_cases hu : j ≤ n
  · let q : Fin n := ⟨j-1,by omega⟩
    have hn : q ≠ p := by simp [q,p,Fin.ext_iff]; omega
    rw [site,dif_pos ⟨by omega,hu⟩] at hx
    change localOp q false f z ≠ 0 at hx
    rw [local_apply] at hx
    have hq : z q = false := by by_contra hf; simp [hf] at hx
    rw [if_pos hq] at hx
    have hq' : x q = false := by simpa [z,hn] using hq
    refine ⟨Function.update z q true,hx,?_,swap_conflict _ _ p q ?_ ?_ ?_ ?_ ?_⟩
    · have e' := change_bit z q true
      simp [hq,show q.val+1 = j by simp [q]; omega] at e'
      rw [e', show sc z + j = sc x + (j-i) by omega]
    · simp [p,q,Nat.dist]; omega
    · simp [hp,hq']
    · simp [hn.symm,z,hq']
    · simp [hp]
    · intro k h₁ h₂; simp [z,h₁,h₂]
  · rw [site,dif_neg (by omega),Module.End.one_apply] at hx
    refine ⟨z,hx,?_,flip_conflict _ _ p (fun k hk => Function.update_of_ne hk _ _)⟩
    rw [show sc x + (j-i) = sc z + (n+1) by omega]
    unfold Nat.ModEq
    simp

theorem T_spec {d : ℕ} (hd : 0 < d) (hs : d ≤ 2) (hn : d < n+1)
    (f : Amp n) (x : Vec n) (hx : T n d f x ≠ 0) :
    ∃ y, f y ≠ 0 ∧ sc y ≡ sc x + d [MOD n+1] ∧ Clash x y := by
  rw [T,LinearMap.sum_apply,Finset.sum_apply] at hx
  obtain ⟨i,hi,he⟩ := exists_ne_zero_of_sum_ne_zero hx
  have := mem_range.mp hi
  simpa using edge_spec (i:=i) (j:=i+d) (by omega) (by omega) (by omega) (by omega) f x he

end VT.Wide
#print axioms VT.Wide.T_spec

import VTOdd
import VTCycle

/-! A Hall inequality using only oriented nearest-neighbor conflicts. -/
namespace VT.Cyclic
open Del Finset
variable {n : ℕ}

def Pred (n : ℕ) (x z : Word) : Prop :=
  ∃ s : Finset (Fin (n+1)), Odd s.card ∧ proj s = x ∧
    ∃ i ∈ s, i+1 ∉ s ∧ proj (insert (i+1) (s.erase i)) = z

private def extByZero (S : Finset Word) (f : S → ZMod 2)
    (s : Finset (Fin (n+1))) : ZMod 2 :=
  if h : proj s ∈ S then f ⟨proj s,h⟩ else 0

private theorem act_sub (F G : Finset (Fin (n+1)) → ZMod 2)
    (s : Finset (Fin (n+1))) :
    act (fun t => F t - G t) s = act F s - act G s := by
  unfold act
  rw [← sum_sub_distrib]
  refine sum_congr rfl fun i _ => ?_
  split <;> simp

theorem pred_bound (hn : 0 < n) (hk : ∃ k : ℕ, n+1 = 2^k)
    (S T : Finset Word) (L : S ⊆ words Bool n)
    (H : ∀ x z, z ∈ S → Pred n x z → x ∈ T) : S.card ≤ T.card := by
  classical
  have liftT (x : Word) : ∃ s : Finset (Fin (n+1)), x.length = n → Odd s.card ∧ proj s = x := by
    by_cases hl : x.length = n
    · obtain ⟨s,hs,he⟩ := proj_surj x hl
      exact ⟨s,fun _ => ⟨hs, he⟩⟩
    exact ⟨∅, fun h => False.elim (hl h)⟩
  choose repr repr_spec using liftT
  let encode : (S → ZMod 2) → (T → ZMod 2) :=
    fun f x => act (extByZero S f) (repr x.val)
  have hi : Function.Injective encode := by
    intro f g e
    let F := extByZero (n:=n) S f
    let G := extByZero (n:=n) S g
    have hact (s : Finset (Fin (n+1))) (hs : Odd s.card) : act F s = act G s := by
      by_cases ha : proj s ∈ T
      · have eq := congrFun e ⟨proj s,ha⟩
        change act F (repr (proj s)) = act G (repr (proj s)) at eq
        obtain ⟨ho,he⟩ := repr_spec (proj s) (proj_length _)
        rwa [proj_inj ho hs he] at eq
      unfold act
      refine sum_congr rfl fun i hi => ?_
      split
      · rfl
      · rename_i h
        have hz : proj (insert (step i) (s.erase i)) ∉ S :=
          fun hmem => ha (H _ _ hmem ⟨s,hs,rfl,i,hi,h,rfl⟩)
        simp [F,G,extByZero,hz]
    have key := odd_vanish hk (by omega) (fun t => F t - G t)
      (fun s hs => by rw [act_sub,hact s hs,sub_self])
    funext x
    obtain ⟨s,hs,he⟩ := proj_surj x.val (mem_words.mp (L x.property))
    have heq : F s = G s := sub_eq_zero.mp (key s hs)
    simpa [F,G,extByZero,he,x.property] using heq
  have hk' := Fintype.card_le_of_injective encode hi
  simp only [Fintype.card_fun, ZMod.card, Fintype.card_coe] at hk'
  exact (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp hk'

end VT.Cyclic
#print axioms VT.Cyclic.pred_bound

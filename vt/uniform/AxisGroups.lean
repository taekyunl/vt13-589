import AxisBase
import AxisHit

namespace VT.Axis
open Del Finset
def cliqueOK : List ℕ → Bool
  | [] => true
  | x::l => l.all (collision x) && cliqueOK l

def groupsOK (G : Groups) : ℕ → Bool
  | 0 => true
  | k+1 => groupsOK G k && cliqueOK (G k).1

theorem holds {x z : Word} (hx : x.length = 13) (hz : z.length = 13)
    (l : List ℕ) (c : cliqueOK l = true) (a : bits x ∈ l) (b : bits z ∈ l) :
    x = z ∨ ∃ y, y ∈ ball x ∧ y ∈ ball z := by
  induction l with
  | nil => simp at a
  | cons i l ih =>
    rw [cliqueOK,Bool.and_eq_true,List.all_eq_true] at c
    rcases List.mem_cons.mp a with ha|ha <;> rcases List.mem_cons.mp b with hb|hb
    · exact Or.inl (Residual.label_unique (hx.trans hz.symm) (ha.trans hb.symm))
    · subst i
      exact Or.inr (collides hx hz (c.1 _ hb))
    · subst i
      obtain ⟨y,h,h'⟩ := collides hz hx (c.1 _ ha)
      exact Or.inr ⟨y,h',h⟩
    · exact ih c.2 ha hb

theorem single {C : Finset Word} (L : C ⊆ words Bool 13) (H : Correct C)
    (g : List ℕ × ℕ) (good : cliqueOK g.1 = true) :
    ∑ x ∈ C, groupCharge x g ≤ g.2 := by
  unfold groupCharge
  rw [← sum_filter,sum_const,smul_eq_mul]
  apply le_trans (Nat.mul_le_mul_right g.2 (show (C.filter fun x => bits x ∈ g.1).card ≤ 1 from ?_))
  · exact (one_mul _).le
  apply card_le_one.mpr
  intro x hx z hz
  obtain ⟨hx,ha⟩ := mem_filter.mp hx
  obtain ⟨hz,hb⟩ := mem_filter.mp hz
  rcases holds (mem_words.mp (L hx)) (mem_words.mp (L hz)) _ good ha hb with e|⟨y,hy,hy'⟩
  · exact e
  · exact H _ hx _ hz y hy hy'

theorem groups {G : Groups} {g : ℕ} (gg : groupsOK G g = true) : Good G g := by
  intro C L H v
  apply le_trans (sum_le_sum (fun x _ => read_le G x 64 g (v x)))
  rw [sum_comm]
  induction g with
  | zero => simp [groupCap]
  | succ k ih =>
    rw [sum_range_succ,groupCap]
    rw [groupsOK,Bool.and_eq_true] at gg
    exact Nat.add_le_add (ih gg.1) (single L H _ gg.2)
end VT.Axis
#print axioms VT.Axis.groups

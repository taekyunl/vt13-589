import UniformTransform
import UniformGrid
import UniformCover
import VTBoxExch
noncomputable section
namespace VT.Uniform
open Finset VT.Gap VT.Box
variable {w k N : ℕ} [NeZero w] {ζ : ℂ}

def depth (ζ : ℂ) (a : Modes w N) := cost (active ζ a.val) 1

theorem depth_pos (hw : 1 < w) (ho : Odd w) (hζ : IsPrimitiveRoot ζ w)
    (a : Modes w N) : 0 < depth ζ a := by
  obtain ⟨p,hp,hd⟩ := Nat.exists_prime_and_dvd (ne_of_gt hw)
  obtain ⟨S,_,hs,he⟩ := cost_witness (active_full ho hζ a.property.2) 1
  obtain ⟨t,ht,_⟩ := (covers_one _).mp hs p (Nat.mem_primeFactors.mpr ⟨hp,hd,NeZero.ne _⟩)
  rw [depth, ← he]
  exact card_pos.mpr (show S.Nonempty from ⟨t,ht⟩)

theorem vanish_of_depth (ho : Odd w) (hζ : IsPrimitiveRoot ζ w)
    (a : Modes w N) (h : 2 ≤ depth ζ a) :
    ∑ j : Fin w, (a.val j : ℂ) * ζ ^ j.val = 0 := by
  by_contra hh
  have hx : (1 : Fin w) ∈ active ζ a.val := by
    refine mem_filter.mpr ⟨mem_univ _,?_⟩
    rw [Fin.val_one',nu_congr hζ.pow_eq_one _ (Nat.mod_modEq 1 w)]
    simpa [nu] using hh
  exact (not_le_of_gt h) (cost_active (active_full ho hζ a.property.2) hx)

omit [NeZero w] in
theorem hist_sum (u : Word w k) : ∑ i, hist u i = k := by
  rw [← Finsupp.degree_eq_sum,hist,map_sum]
  simp

omit [NeZero w] in
theorem hist_bound {a b : ExpVec w} {u v : Word w k} (he : a + hist u = b + hist v) :
    (∑ i, (a i - b i)) ≤ k ∧ (univ.filter fun i => a i ≠ b i).card ≤ 2*k := by
  have h (i : Fin w) := DFunLike.congr_fun he i
  simp only [Finsupp.add_apply] at h
  constructor
  · rw [← hist_sum v]
    exact sum_le_sum (by intro i _; specialize h i; omega)
  · rw [← Nat.cast_id (univ.filter _).card, ← sum_boole,
        show 2*k = ∑ i, (hist u i + hist v i) by rw [sum_add_distrib,hist_sum,hist_sum,two_mul]]
    refine sum_le_sum fun i _ => ?_
    specialize h i
    split <;> omega

theorem only_one (a b : Modes w N) (u v : Word w 1)
    (he : a.val + hist u = b.val + hist v) : a = b := by
  have h (c : ExpVec w) (j : Fin w) :
      idx (c + Finsupp.single j 1 : ExpVec w) = idx c + j.val := by
    simp only [idx,Finsupp.add_apply,add_mul,sum_add_distrib]
    congr 1
    rw [sum_eq_single j]
    · simp
    · intro i _ hi
      simp [Ne.symm hi]
    · simp
  have he' : a.val + Finsupp.single (u 0) 1 = b.val + Finsupp.single (v 0) 1 := by
    simpa [hist,Fin.sum_univ_one] using he
  have hs := congrArg (fun f => idx (k := w) (f : ExpVec w)) he'
  change idx (a.val + Finsupp.single (u 0) 1 : ExpVec w) = idx (b.val + Finsupp.single (v 0) 1 : ExpVec w) at hs
  rw [h,h] at hs
  have eq : u 0 = v 0 := by
    have hmod : (u 0).val ≡ (v 0).val [MOD w] :=
      Nat.ModEq.add_left_cancel' (idx a.val)
        (by rw [hs]; exact (b.property.2.trans a.property.2.symm).add_right _)
    exact Fin.ext ((Nat.mod_eq_of_lt (u 0).isLt).symm.trans
      (Eq.trans hmod (Nat.mod_eq_of_lt (v 0).isLt)))
  rw [eq] at he'
  exact Subtype.ext (add_right_cancel he')

theorem off_entry (ho : Odd w) (hζ : IsPrimitiveRoot ζ w)
    (a b : Modes w N) (hne : a ≠ b) (hk : 1 ≤ k)
    (ha : k ≤ depth ζ a) (hb : k ≤ depth ζ b) (u v : Word w k) :
    entry a.val b.val u v = 0 := by
  by_contra hh
  have he := entry_balanced _ _ _ _ hh
  have hab : (a.val : Fin w → ℕ) ≠ (b.val : Fin w → ℕ) := fun h =>
    hne (Subtype.ext <| Finsupp.ext <| congrFun h)
  obtain ⟨h₁,h₂⟩ := hist_bound he
  by_cases h3 : 3 ≤ k
  · have aux (c : Modes w N) (hc : k ≤ depth ζ c) (t : Fin w) (ht : nu ζ c.val t.val ≠ 0) :
        k-1 ≤ (w.primeFactors.filter (fun p => p ∣ t.val)).card :=
      (Nat.sub_le_sub_right hc 1).trans (scarcity_one (active_full ho hζ c.property.2) t
        (mem_filter.mpr ⟨mem_univ _,ht⟩))
    exact (not_le_of_gt (grid_separation hζ ho hab h3 (aux a ha) (aux b hb))) h₂
  by_cases h1 : k = 1
  · subst k
    exact hne (only_one a b u v he)
  apply hab
  refine exchange_counts_of_vanishing ho hζ
    (vanish_of_depth ho hζ a (by omega)) (vanish_of_depth ho hζ b (by omega))
    ?_ (a.property.2.trans b.property.2.symm) (h₁.trans (by omega))
  rw [← Finsupp.degree_eq_sum, ← Finsupp.degree_eq_sum, a.property.1,b.property.1]

theorem family_off (ho : Odd w) (hζ : IsPrimitiveRoot ζ w)
    (a b : Modes w N) (hne : a ≠ b) (hk : k+1 ≤ min (depth ζ a) (depth ζ b))
    (x : Word w k) : yEntries hζ N (family x) a b = 0 := by
  rw [family_entry]
  simp only [off_entry ho hζ b a (Ne.symm hne) (Nat.succ_pos k) (le_min_iff.mp hk).2
    (le_min_iff.mp hk).1, mul_zero, sum_const_zero]

end VT.Uniform
#print axioms VT.Uniform.family_off


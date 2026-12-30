import VTGapDefs
import VTCount

/-!
# Cyclically listed subsets and their gap vectors

Positive spacings of total m give an injective listing of positions on
the m-cycle. Each spacing is the shortest positive distance to an occupied
position, so any two such listings of a fixed set differ by a rotation.
-/

noncomputable section
namespace VT.Uniform
open Finset VT.Gap VT.Comp VT.Grade
open scoped Fin.CommRing

variable {m w : ℕ} [NeZero m] [NeZero w]
  {B C : Finset (Fin m)} {f h : Fin w → Fin m} {g r : Fin w → ℕ}

/-- A cyclic listing of B whose gaps are given by g. -/
structure Layout (B : Finset (Fin m)) (f : Fin w → Fin m) (g : Fin w → ℕ) : Prop where
  image : univ.image f = B
  length : total g + w = m
  step : ∀ i, f (i + 1) = f i + ((g i + 1 : ℕ) : Fin m)

/-- Build a cyclic listing by starting at the smallest element of the subset. -/
theorem layout_exists (hB : B.card = w) :
    ∃ (f : Fin w → Fin m) (g : Fin w → ℕ), Layout B f g := by
  let f := sortedTupleC w B
  have hmono : StrictMono f := by
    unfold f sortedTupleC
    rw [dif_pos hB]
    exact fun _ _ hij => (B.orderIsoOfFin hB).strictMono hij
  let z (i : Fin w) := if i = -1 then m else 0
  let g (i : Fin w) := (f (i+1)).val + z i - ((f i).val + 1)
  have hlt (i : Fin w) : (f i).val < (f (i+1)).val + z i := by
    unfold z
    by_cases hi : i = -1
    · rw [if_pos hi]
      have := (f i).isLt
      omega
    · rw [if_neg hi, add_zero]
      apply hmono
      rw [Fin.lt_def, Fin.val_add, Fin.val_one', Nat.add_mod_mod]
      have h : i.val + 1 < w := by
        by_contra he
        have hv : i.val + 1 = w := by omega
        apply hi
        apply eq_neg_iff_add_eq_zero.mpr
        apply Fin.ext
        rw [Fin.val_add, Fin.val_one', Nat.add_mod_mod, hv, Nat.mod_self, Fin.val_zero]
      rw [Nat.mod_eq_of_lt h]
      omega
  have hsp (i : Fin w) : (f i).val + (g i + 1) = (f (i+1)).val + z i := by
    have := hlt i
    unfold g
    omega
  refine ⟨f, g, sorted_image hB, ?_, ?_⟩
  · have hs := sum_congr (s₁ := univ) rfl (fun i _ => hsp i)
    have hf : ∑ i, (f (i + 1)).val = ∑ i, (f i).val :=
      Equiv.sum_comp (Equiv.addRight (1 : Fin w)) (fun i => (f i).val)
    have hz : ∑ i, z i = m := by simp [z]
    rw [sum_add_distrib, sum_add_distrib, sum_add_distrib, hf, hz, sum_const,
      card_univ, Fintype.card_fin, smul_eq_mul, mul_one] at hs
    exact Nat.add_left_cancel hs
  · intro i
    have he := congrArg (fun t : ℕ => (t : Fin m)) (hsp i)
    have hz : (z i : Fin m) = 0 := by simp [z]
    simp only [Nat.cast_add, Fin.cast_val_eq_self, hz, add_zero] at he
    simpa only [Nat.cast_add] using he.symm

namespace Layout

/-- Length traversed after t successive steps from index i. -/
private def arc (g : Fin w → ℕ) (i : Fin w) (t : ℕ) : ℕ :=
  ∑ n ∈ range t, (g (i + (n : Fin w)) + 1)

private lemma arc_mono (g : Fin w → ℕ) (i : Fin w) : StrictMono (arc g i) := by
  apply strictMono_nat_of_lt_succ
  intro n
  unfold arc
  rw [sum_range_succ]
  omega

private lemma arc_length (L : Layout B f g) (i : Fin w) : arc g i w = m := by
  rw [arc, ← Fin.sum_univ_eq_sum_range]
  simp only [Fin.cast_val_eq_self]
  rw [sum_add_distrib, sum_const, card_univ, Fintype.card_fin, smul_eq_mul, mul_one]
  rw [show ∑ j, g (i+j) = ∑ j, g j from Equiv.sum_comp (Equiv.addLeft i) g]
  exact L.length

private lemma arc_step (L : Layout B f g) (i : Fin w) (t : ℕ) :
    f (i + (t : Fin w)) = f i + (arc g i t : Fin m) := by
  induction t with
  | zero => simp [arc]
  | succ t ih =>
    rw [Nat.cast_succ, ← add_assoc, L.step, ih, add_assoc]
    unfold arc
    rw [sum_range_succ]
    simp only [Nat.cast_add]

private lemma arc_pos (L : Layout B f g) (i j : Fin w) :
    f j = f i + (arc g i (j-i).val : Fin m) := by
  simpa only [Fin.cast_val_eq_self, add_sub_cancel] using L.arc_step i (j-i).val

private lemma arc_lt (L : Layout B f g) (i j : Fin w) : arc g i (j-i).val < m := by
  rw [← L.arc_length i]
  exact arc_mono g i (j-i).isLt

/-- A cyclic listing never visits an element twice. -/
theorem inj (L : Layout B f g) : Function.Injective f := by
  intro i j he
  have he' : (arc g i (j-i).val : Fin m) = 0 := by
    apply add_left_cancel (a := f i)
    rw [← L.arc_pos, add_zero, he]
  have he'' := congrArg Fin.val he'
  rw [Fin.val_natCast, Nat.mod_eq_of_lt (L.arc_lt i j), Fin.val_zero] at he''
  have hf : (j-i).val = 0 := (arc_mono g i).injective (he''.trans (by simp [arc]))
  exact (sub_eq_zero.mp (Fin.ext hf : j-i = 0)).symm

theorem card (L : Layout B f g) : B.card = w := L.image ▸ image_card L.inj

theorem mem (L : Layout B f g) (i : Fin w) : f i ∈ B := L.image ▸ mem_image_of_mem _ (mem_univ _)

/-- Starting at an occupied site, the next gap gives the shortest positive
distance to any occupied site, even for a singleton. -/
theorem shortest (L : Layout B f g) (i : Fin w) {t : ℕ} (ht : 0 < t)
    (hm : f i + (t : Fin m) ∈ B) : g i + 1 ≤ t := by
  rw [← L.image] at hm
  obtain ⟨j, _, hj⟩ := mem_image.mp hm
  have h1 : arc g i 1 = g i + 1 := by simp [arc]
  have hle : g i + 1 ≤ m := by
    rw [← h1, ← L.arc_length i]
    exact (arc_mono g i).monotone (Nat.pos_of_neZero w)
  by_contra h
  have he : (arc g i (j-i).val : Fin m) = (t : Fin m) := by
    apply add_left_cancel (a := f i)
    rw [← L.arc_pos, hj]
  have hv := congrArg Fin.val he
  rw [Fin.val_natCast, Nat.mod_eq_of_lt (L.arc_lt i j), Fin.val_natCast,
      Nat.mod_eq_of_lt (by omega : t < m)] at hv
  have hpos : 1 ≤ (j-i).val := by
    by_contra h0
    rw [show (j-i).val = 0 by omega] at hv
    simp [arc] at hv
    omega
  exact h (h1.symm.le.trans (((arc_mono g i).monotone hpos).trans_eq hv))

theorem spacing_eq (L : Layout B f g) (M : Layout B h r) {i j : Fin w}
    (he : f i = h j) : g i = r j := by
  have hl := L.shortest i (Nat.succ_pos (r j)) (by rw [he, ← M.step]; exact M.mem _)
  have hr := M.shortest j (Nat.succ_pos (g i)) (by rw [← he, ← L.step]; exact L.mem _)
  omega

/-- A choice of starting position determines the entire cyclic listing. -/
theorem unique (L : Layout B f g) (M : Layout B h r) (he : f 0 = h 0) :
    f = h ∧ g = r := by
  have hh (t : ℕ) : f t = h t := by
    induction t with
    | zero => simpa using he
    | succ t ih => rw [Nat.cast_succ, L.step, M.step, L.spacing_eq M ih, ih]
  have ht (i : Fin w) : f i = h i := by simpa using hh i.val
  exact ⟨funext ht, funext fun i => L.spacing_eq M (ht i)⟩

theorem translate (L : Layout B f g) (d : Fin m) :
    Layout (tl B d) (fun i => f i + d) g := by
  refine ⟨?_, L.length, ?_⟩
  · rw [← L.image, tl_image]
  · intro i
    rw [L.step, add_right_comm]

/-- Read the same layout starting at a different index. -/
theorem rebase (L : Layout B f g) (j : Fin w) :
    Layout B (fun i => f (i+j)) (fun i => g (i+j)) := by
  refine ⟨?_, ?_, ?_⟩
  · ext p
    rw [← L.image, mem_image, mem_image]
    constructor
    · rintro ⟨i,_,rfl⟩
      exact ⟨i+j, mem_univ _, rfl⟩
    · rintro ⟨i,_,rfl⟩
      exact ⟨i-j, mem_univ _, by simp⟩
  · have hs : ∑ i, g (i+j) = total g := Equiv.sum_comp (Equiv.addRight j) g
    rw [total, hs]
    exact L.length
  · intro i
    rw [add_right_comm i, L.step]

/-- Equal gap vectors give translates, even with different base points. -/
theorem same_gaps (L : Layout B f g) (M : Layout C h g) (d : Fin m) (he : f 0 + d = h 0) :
    tl B d = C := by
  have ht (t : ℕ) : f t + d = h t := by
    induction t with
    | zero => simpa using he
    | succ t ih => rw [Nat.cast_succ, L.step, M.step, add_right_comm, ih]
  have hh : (fun i => f i + d) = h := by
    funext i
    simpa using ht i.val
  rw [← (L.translate d).image, hh, M.image]

omit [NeZero m] in
theorem rot_iter (g : Fin w → ℕ) (n : ℕ) : rot^[n] g = fun i => g (i + (n : Fin w)) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Function.iterate_succ_apply', ih]
    funext i
    simp only [rot, Nat.cast_succ, add_assoc, add_comm (1 : Fin w)]

omit [NeZero m] in
theorem same_iff : SameOrbit g r ↔ ∃ j : Fin w, (fun i => g (i + j)) = r := by
  constructor
  · rintro ⟨n, he⟩
    rw [rot_iter] at he
    exact ⟨_,he⟩
  · rintro ⟨j, he⟩
    exact ⟨j.val, by rwa [rot_iter, Fin.cast_val_eq_self]⟩

omit [NeZero m] in
theorem same_symm (he : SameOrbit g r) : SameOrbit r g := by
  obtain ⟨j,rfl⟩ := same_iff.mp he
  exact same_iff.mpr ⟨-j, by funext i; simp [add_assoc]⟩

omit [NeZero m] in
theorem same_trans {s : Fin w → ℕ} (he : SameOrbit g r) (he' : SameOrbit r s) :
    SameOrbit g s := by
  obtain ⟨i,rfl⟩ := he
  obtain ⟨j,rfl⟩ := he'
  exact ⟨j+i, by rw [Function.iterate_add_apply]⟩

omit [NeZero m] in
theorem aper_iff : Aper g ↔ ∀ j : Fin w, (fun i => g (i+j)) = g → j = 0 := by
  constructor
  · intro h j he
    have hd := h j.val (by rwa [rot_iter, Fin.cast_val_eq_self])
    simpa only [Fin.cast_val_eq_self] using (Fin.natCast_eq_zero.mpr hd : (j.val : Fin w) = 0)
  · intro h n he
    rw [rot_iter] at he
    exact Fin.natCast_eq_zero.mp (h _ he)

omit [NeZero m] in
theorem aper_of_same (he : SameOrbit g r) (hr : Aper r) : Aper g := by
  obtain ⟨j,rfl⟩ := same_iff.mp he
  apply aper_iff.mpr
  intro k hk
  apply aper_iff.mp hr
  funext i
  rw [add_right_comm]
  exact congrFun hk (i+j)

/-- Translation orbits and gap rotation orbits agree for two layouts. -/
theorem orbit_iff (L : Layout B f g) (M : Layout C h r) :
    SameOrbit g r ↔ ∃ d, tl B d = C := by
  constructor
  · intro he
    obtain ⟨j,rfl⟩ := same_iff.mp he
    refine ⟨h 0 - f (0+j), (L.rebase j).same_gaps M _ ?_⟩
    simp
  · rintro ⟨d,rfl⟩
    have hmem := M.mem 0
    rw [← (L.translate d).image] at hmem
    obtain ⟨j, _, hj⟩ := mem_image.mp hmem
    exact same_iff.mpr ⟨j, (((L.translate d).rebase j).unique M (by simpa using hj)).2⟩

/-- The stabilizer is trivial in one picture precisely when it is trivial
in the other. -/
theorem free_iff (L : Layout B f g) : Aper g ↔ ¬ Periodic B := by
  rw [aper_iff, periodic_iff]
  constructor
  · rintro h ⟨d,hd,he⟩
    have M := L.translate d
    rw [he] at M
    have hmem := M.mem 0
    rw [← L.image] at hmem
    obtain ⟨j,_,hj⟩ := mem_image.mp hmem
    have h0 := h j ((L.rebase j).unique M (by simpa using hj)).2
    rw [h0] at hj
    exact hd (add_left_cancel (by rw [add_zero]; exact hj.symm : f 0 + d = f 0 + 0))
  · intro hn j he
    have M := L.rebase j
    rw [he] at M
    have htl := L.same_gaps M (f j - f 0) (by simp)
    by_contra hj
    exact hn ⟨_, sub_ne_zero.mpr (L.inj.ne hj), htl⟩

/-- A unit step into a gap advances exactly one point. -/
theorem move (L : Layout B f g) (i : Fin w) (hi : 1 ≤ g i) :
    f i + 1 ∉ B ∧
    Layout (insert (f i + 1) (B.erase (f i)))
      (fun j => f j + (if j = i then 1 else 0)) (mv g i) := by
  have hs (j : Fin w) : mv g i j + (if j = i then 1 else 0) =
      g j + (if j = i-1 then 1 else 0) := by
    unfold mv
    by_cases h : j = i
    · subst j
      simp only [if_true]
      omega
    · simp [h]
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro hm
    have ha := L.shortest i (by decide : 0 < 1) (by simpa using hm)
    omega
  · ext x
    rw [mem_image, mem_insert, mem_erase, ← L.image, mem_image]
    constructor
    · rintro ⟨j, -, rfl⟩
      by_cases hj : j = i
      · exact Or.inl (by simp [hj])
      · simp only [if_neg hj, add_zero]
        exact Or.inr ⟨L.inj.ne hj, j, mem_univ _, rfl⟩
    · rintro (rfl | ⟨hne,j,_,rfl⟩)
      · exact ⟨i,mem_univ _,by simp⟩
      · exact ⟨j,mem_univ _,by simp [show j ≠ i from fun h => hne (h ▸ rfl)]⟩
  · have he := sum_congr (s₁ := univ) rfl (fun j _ => hs j)
    rw [sum_add_distrib, sum_add_distrib] at he
    simp only [sum_ite_eq', mem_univ, if_true, add_left_inj] at he
    rw [total, he]
    exact L.length
  · intro j
    have he := congrArg (fun n : ℕ => (n : Fin m)) (hs j)
    simp only [Nat.cast_add, Nat.cast_ite, Nat.cast_one, Nat.cast_zero] at he
    rw [L.step, Nat.cast_add, Nat.cast_add, Nat.cast_one]
    simp only [eq_sub_iff_add_eq] at he
    linear_combination -he

end Layout
end VT.Uniform
#print axioms VT.Uniform.layout_exists
#print axioms VT.Uniform.Layout.move
#print axioms VT.Uniform.Layout.orbit_iff
#print axioms VT.Uniform.Layout.free_iff

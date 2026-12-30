import WideBands

/-! The part of an arbitrary two-checksum exchange that the explicit
matching always pays for. -/
namespace VT.Wide
open Del Finset
variable {C S : Finset Word} {n a b r d : ℕ}

theorem tails_have_bands (hgap : b+r ≡ a [MOD n+1])
    (hd : d ≤ r) (hr : d+r ≤ n+1) (hs : 2*d < n)
    (grade : ∀ x ∈ S, score x ≡ b [MOD n+1])
    (hw : ∀ x ∈ S, wt x < d ∨ n-wt x < d) : Bands n a S := by
  refine ⟨fun k => if k < d then r else n+1-r,
    fun k => decide (d ≤ k),?_,?_⟩
  · intro x hx
    by_cases h : wt x < d
    · simp only [if_pos h,decide_eq_false (not_le.mpr h),fits,hits,Bool.false_eq_true,
        ↓reduceIte]
      exact ⟨⟨by omega, by omega⟩,((grade x hx).add_right r).trans hgap⟩
    · have hl := (hw x hx).resolve_left h
      simp only [if_neg h,decide_eq_true (not_lt.mp h),fits,hits,↓reduceIte]
      refine ⟨⟨by omega,by omega⟩, (grade x hx).trans ?_⟩
      have h' := hgap.add_right (n+1-r)
      rw [Nat.add_assoc,Nat.add_sub_of_le (show r ≤ n+1 by omega)] at h'
      exact (show b ≡ b+(n+1) [MOD n+1] by simp [Nat.ModEq]).trans h'
  · intro x hx y hy he
    have h₁ := hw x hx
    have h₂ := hw y hy
    simp only [nextWt,decide_eq_true_eq] at he
    split_ifs at he <;> omega

theorem two_outer (hL : C ⊆ words Bool n) (hc : Correct C)
    (hgap : b+r ≡ a [MOD n+1]) (hd : d ≤ r) (hr : d+r ≤ n+1) (hs : 2*d < n)
    (grade : ∀ x ∈ C, score x ≡ a [MOD n+1] ∨ score x ≡ b [MOD n+1])
    (hw : ∀ x ∈ C, score x ≡ b [MOD n+1] → wt x < d ∨ n-wt x < d) :
    C.card ≤ (zero n).card := by
  have hb (x) (hx : x ∈ C \ bin n a) : score x ≡ b [MOD n+1] := by
    obtain ⟨h,h'⟩ := mem_sdiff.mp hx
    exact (grade x h).resolve_left (fun he => h' (mem_filter.mpr ⟨hL h,he⟩))
  exact band_bound hL hc (tails_have_bands hgap hd hr hs hb
    (fun x hx => hw x (mem_sdiff.mp hx).1 (hb x hx)))

/-- In a putative counterexample the excess is charged to the
still uncontrolled middle weights of the second syndrome. -/
theorem two_residual (hL : C ⊆ words Bool n) (hc : Correct C)
    (hgap : b+r ≡ a [MOD n+1]) (hd : d ≤ r) (hr : d+r ≤ n+1) (hs : 2*d < n)
    (grade : ∀ x ∈ C, score x ≡ a [MOD n+1] ∨ score x ≡ b [MOD n+1]) :
    C.card ≤ (zero n).card +
      (C.filter fun x => score x % (n+1) = b % (n+1) ∧ d ≤ wt x ∧ wt x + d ≤ n).card := by
  let E := C.filter fun x => score x % (n+1) = b % (n+1) ∧ d ≤ wt x ∧ wt x + d ≤ n
  have hE : E ⊆ C := filter_subset _ _
  have hsub : C \ E ⊆ C := sdiff_subset
  have h := two_outer (hsub.trans hL)
    (fun x hx y hy => hc x (hsub hx) y (hsub hy)) hgap hd hr hs
    (fun x hx => grade x (hsub hx)) (by
      intro x hx he
      have hw := wt_le x
      have hl := mem_words.mp (hL (hsub hx))
      by_contra! h
      exact (mem_sdiff.mp hx).2 (mem_filter.mpr ⟨hsub hx,he,h.1,by omega⟩))
  have e := card_sdiff_add_card_eq_card hE
  change C.card ≤ _ + E.card
  omega

end VT.Wide
#print axioms VT.Wide.two_outer
#print axioms VT.Wide.two_residual

import UniformLayout

/-!
# Lifting the gap permutation to a move on all free sets

Choose one move on each representative and translate it throughout its
orbit. Equality of two outputs identifies the target gap orbits. The
box-cover injection identifies the source gap orbits, so their chosen
representatives coincide. Triviality of each target stabilizer then
identifies the translation amounts.
-/

noncomputable section
namespace VT.Uniform
open Finset VT.Gap VT.Comp

variable {m w : ℕ} [NeZero m] {B C : Finset (Fin m)}

private theorem lift_tl_free (d : Fin m) (h : ¬ Periodic B) : ¬ Periodic (tl B d) := by
  rw [periodic_iff] at *
  rintro ⟨t, ht, he⟩
  refine h ⟨t,ht,?_⟩
  have := congrArg (fun T => tl T (-d)) he
  simpa only [tl_tl, add_comm d t, add_neg_cancel, add_neg_cancel_right, tl_zero] using this

private theorem lift_tl_cancel (h : ¬ Periodic B) {d e : Fin m}
    (he : tl B d = tl B e) : d = e := by
  by_contra hn
  apply h
  rw [periodic_iff]
  exact ⟨d-e, sub_ne_zero.mpr hn, by rw [sub_eq_add_neg, ← tl_tl, he, tl_tl,
    add_neg_cancel, tl_zero]⟩

private theorem lift_tl_move (d : Fin m)
    (h : ∃ i ∈ B, i+1 ∉ B ∧ C = insert (i+1) (B.erase i)) :
    ∃ j ∈ tl B d, j+1 ∉ tl B d ∧ tl C d = insert (j+1) ((tl B d).erase j) := by
  obtain ⟨i,hi,hn,rfl⟩ := h
  refine ⟨i+d, mem_tl.mpr (by simpa using hi), ?_, ?_⟩
  · rw [mem_tl, add_right_comm, add_sub_cancel_right]
    exact hn
  · ext j
    simp only [mem_tl, mem_insert, mem_erase, Ne, sub_eq_iff_eq_add, add_right_comm i d]

private theorem lift_rep (B : Finset (Fin m)) :
    ∃ R : Finset (Fin m), ∃ d, IsRep R ∧ B = tl R d := by
  obtain ⟨R,hR,d,hd⟩ := orbit_rep (K := B) rfl
  exact ⟨R,d,(mem_reps.mp hR).2,hd⟩

section

variable [NeZero w] (σ : (Fin w → ℕ) → Fin w → ℕ)

/-- The gap orbit of C is the σ-image of a gap orbit of B. -/
private def LiftLink (B C : Finset (Fin m)) : Prop :=
  ∃ (f h : Fin w → Fin m) (g r : Fin w → ℕ),
    Layout B f g ∧ Layout C h r ∧ SameOrbit r (σ g)

private theorem lift_choose (B : Finset (Fin m))
    (hσ : ∀ g, total g = m-w → Aper g →
        total (σ g) = m-w ∧ Aper (σ g) ∧ ∃ i, 1 ≤ g i ∧ SameOrbit (mv g i) (σ g)) :
    ∃ C : Finset (Fin m), B.card = w → ¬ Periodic B →
      C.card = w ∧ ¬ Periodic C ∧
      (∃ i ∈ B, i+1 ∉ B ∧ C = insert (i+1) (B.erase i)) ∧ LiftLink σ B C := by
  by_cases hB : B.card = w ∧ ¬ Periodic B
  · obtain ⟨f,g,L⟩ := layout_exists hB.1
    have hg : total g = m-w := by have := L.length; omega
    obtain ⟨_,hap,i,hi,hm⟩ := hσ g hg (L.free_iff.mpr hB.2)
    obtain ⟨hn,M⟩ := L.move i hi
    exact ⟨_, fun _ _ => ⟨M.card,M.free_iff.mp (Layout.aper_of_same hm hap),
      ⟨f i,L.mem i,hn,rfl⟩,_,_,_,_,L,M,hm⟩⟩
  · exact ⟨B, fun hc hp => (hB ⟨hc,hp⟩).elim⟩

private theorem lift_reps_inj
    (hσ : ∀ g g', total g = m-w → total g' = m-w → Aper g → Aper g' →
        SameOrbit (σ g) (σ g') → SameOrbit g g')
    {B' C' : Finset (Fin m)}
    (hB : IsRep B) (hB' : IsRep B') (hp : ¬ Periodic B) (hp' : ¬ Periodic B')
    (hC : LiftLink σ B C) (hC' : LiftLink σ B' C')
    {d e : Fin m} (he : tl C d = tl C' e) : B = B' := by
  obtain ⟨f,h,g,r,L,M,hs⟩ := hC
  obtain ⟨f',h',g',r',L',M',hs'⟩ := hC'
  have he' : SameOrbit r r' := (M.orbit_iff M').mpr
    ⟨d-e, by rw [sub_eq_add_neg, ← tl_tl, he, tl_tl, add_neg_cancel, tl_zero]⟩
  have hg : total g = m-w := by have := L.length; omega
  have hg' : total g' = m-w := by have := L'.length; omega
  have hgg := hσ g g' hg hg' (L.free_iff.mpr hp) (L'.free_iff.mpr hp')
    (Layout.same_trans (Layout.same_symm hs) (Layout.same_trans he' hs'))
  obtain ⟨t,ht⟩ := (L.orbit_iff L').mp hgg
  exact rep_unique hB hB' ht

end

/-- A gap cover lifts to an injection of the free subsets, using one legal
cyclic forward move per subset. The larger modulus m need not be coprime
to w. -/
theorem free_lift (_hw : 0 < w) (_hl : w < m) (hb : BoxStmt w (m-w)) :
    ∃ τ : Finset (Fin m) → Finset (Fin m),
      (∀ B, B.card = w → ¬ Periodic B →
        (τ B).card = w ∧ ¬ Periodic (τ B) ∧
          ∃ i ∈ B, i+1 ∉ B ∧ τ B = insert (i+1) (B.erase i)) ∧
      ∀ B C, B.card = w → C.card = w → ¬ Periodic B → ¬ Periodic C →
        τ B = τ C → B = C := by
  haveI : NeZero w := NeZero.of_pos _hw
  obtain ⟨_,σ,hσ,_,hinj⟩ := hb
  choose ψ hψ using fun B : Finset (Fin m) => lift_choose σ B hσ
  choose R δ hR using fun B : Finset (Fin m) => lift_rep B
  have hf (B : Finset (Fin m)) (hB : B.card = w) (hp : ¬ Periodic B) :
      (R B).card = w ∧ ¬ Periodic (R B) := by
    have h := (hR B).2
    rw [h,card_tl] at hB
    refine ⟨hB, ?_⟩
    rw [h] at hp
    have he := lift_tl_free (-δ B) hp
    rw [tl_tl, add_neg_cancel, tl_zero] at he
    exact he
  refine ⟨fun B => tl (ψ (R B)) (δ B), ?_, ?_⟩
  · intro B hB hp
    obtain ⟨hc,hfree⟩ := hf B hB hp
    obtain ⟨ht,hp',hm,_⟩ := hψ (R B) hc hfree
    refine ⟨(card_tl _ _).trans ht, lift_tl_free _ hp', ?_⟩
    have := lift_tl_move (δ B) hm
    rw [← (hR B).2] at this
    exact this
  · intro B C hB hC hp hq he
    obtain ⟨hc,hu⟩ := hf B hB hp
    obtain ⟨hd,hv⟩ := hf C hC hq
    obtain ⟨_,hp',_,hl⟩ := hψ (R B) hc hu
    obtain ⟨_,_,_,hl'⟩ := hψ (R C) hd hv
    have hr := lift_reps_inj σ hinj (hR B).1 (hR C).1 hu hv hl hl' he
    dsimp only at he
    rw [← hr] at he
    have ht := lift_tl_cancel hp' he
    exact (hR B).2.trans ((by rw [hr,ht] : tl (R B) (δ B) = tl (R C) (δ C)).trans
      (hR C).2.symm)

end VT.Uniform

#print axioms VT.Uniform.free_lift

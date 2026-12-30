import RecordArchive

namespace VT.Record13
open Del Finset

def flip (x : Word) : Word := x.map Bool.not
@[simp] theorem twice (x : Word) : flip (flip x) = x := by
  simp [flip,List.map_map,Function.comp_def]

theorem flip_ball {x y : Word} (h : y ∈ ball x) : flip y ∈ ball (flip x) := by
  obtain ⟨u,v,b,rfl,rfl⟩ := mem_ball.mp h
  exact mem_ball.mpr ⟨flip u,flip v,!b,by simp [flip],by simp [flip]⟩

def face (h : Bool) (C : Finset Word) := if h then C.image flip else C

theorem transport {C : Finset Word} (L : C ⊆ words Bool 13) (H : Correct C) (h : Bool) :
    face h C ⊆ words Bool 13 ∧ Correct (face h C) ∧ (face h C).card = C.card := by
  cases h
  · exact ⟨L,H,rfl⟩
  change C.image flip ⊆ words Bool 13 ∧ Correct (C.image flip) ∧ (C.image flip).card = C.card
  have inj : Function.Injective flip := fun _ _ e => by simpa using congrArg flip e
  refine ⟨?_,?_,card_image_of_injective _ inj⟩
  · intro z hz
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hz
    simpa [flip] using mem_words.mp (L hx)
  · intro x hx z hz y hy hy'
    obtain ⟨a,ha,rfl⟩ := mem_image.mp hx
    obtain ⟨b,hb,rfl⟩ := mem_image.mp hz
    exact congrArg flip (H a ha b hb (flip y) (by simpa using flip_ball hy)
      (by simpa using flip_ball hy'))

theorem terminal {C W : Finset Word} (L : C ⊆ words Bool 13) (H : Correct C)
    (h : Bool) (s : W ⊆ C) (hit : covers archive (face h W)) :
    C.card ≤ 586 := by
  obtain ⟨l,c,e⟩ := transport L H h
  have u : face h W ⊆ face h C := by
    cases h
    · exact s
    · exact image_mono flip s
  have v := recorded _ l c (monotone u hit)
  rwa [e] at v

/-- The missing global step is left as a hypothesis, never accepted as a theorem. -/
theorem bound_if_exhaustive
    (exhaustive : ∀ C ⊆ words Bool 13, Correct C → 589 ≤ C.card →
      ∃ Z ⊆ words Bool 13, Correct Z ∧ 589 ≤ Z.card ∧
        ∃ h W, W ⊆ Z ∧ covers archive (face h W))
    {C : Finset Word} (L : C ⊆ words Bool 13) (H : Correct C) : C.card ≤ 588 := by
  by_contra! g
  obtain ⟨Z,l,c,big,h,W,s,p⟩ := exhaustive C L H g
  have a := terminal l c h s p
  omega

#print axioms terminal
#print axioms bound_if_exhaustive
end VT.Record13

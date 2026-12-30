import RigidSlack

/-! Three independent replacements in the length-thirteen zero class. -/
namespace VT.Residual
open Del Finset

set_option maxHeartbeats 10000000
set_option maxRecDepth 12000

def word13 (z : ℕ) : Word := (List.range 13).map (Nat.testBit z)

def extras : Finset Word := {word13 1023,word13 8184,word13 8191}

def owner (x : Word) : Word :=
  if bits x = 1023 then word13 1535 else
  if bits x = 8184 then word13 8180 else word13 8127

def replace (S : Finset Word) := (zero 13 \ S.image owner) ∪ S

theorem label_unique {x y : Word} (hl : x.length=y.length) (hb : bits x = bits y) : x=y := by
  induction x generalizing y with
  | nil => symm; exact List.length_eq_zero_iff.mp hl.symm
  | cons a x ih =>
    cases y with
    | nil => simp at hl
    | cons b y =>
      simp only [List.length_cons,Nat.succ.injEq] at hl
      cases a <;> cases b <;> simp [bits] at hb ⊢ <;> try omega
      all_goals exact ih hl (by omega)

theorem extras_info :
    extras.card = 3 ∧
    (∀ x ∈ extras, x.length=13 ∧ score x % 14 ≠ 0 ∧
      (owner x).length=13 ∧ score (owner x) % 14 = 0 ∧ 4 < wt (owner x) ∧
      (∃ y ∈ ball x, y ∈ ball (owner x)) ∧ (∀ y ∈ ball x, y ∈ ball (owner x))) ∧
    (∀ x ∈ extras, ∀ y ∈ extras, owner x = owner y → x=y) := by
  decide +kernel

theorem extra_label {x : Word} (hx : x.length=13)
    (h : bits x=1023 ∨ bits x=8184 ∨ bits x=8191) : x ∈ extras := by
  rcases h with h|h|h
  · rw [label_unique (x:=x) (y:=word13 1023) (by rw [hx];decide) (by rw [h];decide)]
    decide
  · rw [label_unique (x:=x) (y:=word13 8184) (by rw [hx];decide) (by rw [h];decide)]
    decide
  · rw [label_unique (x:=x) (y:=word13 8191) (by rw [hx];decide) (by rw [h];decide)]
    decide

theorem extra_out {x : Word} (hx : x ∈ extras) : x ∉ zero 13 :=
  fun h => (extras_info.2.1 x hx).2.1 (mem_zero.mp h).2

theorem owner_zero {x : Word} (hx : x ∈ extras) : owner x ∈ zero 13 :=
  mem_zero.mpr ⟨(extras_info.2.1 x hx).2.2.1,(extras_info.2.1 x hx).2.2.2.1⟩

theorem owner_image {S : Finset Word} (hs : S ⊆ extras) : S.image owner ⊆ zero 13 := by
  intro x hx
  obtain ⟨y,hy,rfl⟩ := mem_image.mp hx
  exact owner_zero (hs hy)

theorem replace_size {S : Finset Word} (hs : S ⊆ extras) :
    (replace S).card = (zero 13).card := by
  have hd : Disjoint (zero 13 \ S.image owner) S :=
    disjoint_left.mpr fun x hx hx' => extra_out (hs hx') (mem_sdiff.mp hx).1
  have hi : Set.InjOn owner S := fun x hx y hy => extras_info.2.2 _ (hs hx) _ (hs hy)
  unfold replace
  rw [card_union_of_disjoint hd,← card_image_of_injOn hi,card_sdiff_add_card_eq_card (owner_image hs)]

theorem recover {S : Finset Word} (hs : S ⊆ extras) : replace S \ zero 13 = S := by
  ext x
  constructor
  · intro h
    obtain ⟨hu,hz⟩ := mem_sdiff.mp h
    exact (mem_union.mp hu).resolve_left (fun hx => hz (mem_sdiff.mp hx).1)
  · intro h
    exact mem_sdiff.mpr ⟨mem_union_right _ h,extra_out (hs h)⟩

theorem replace_correct {S : Finset Word} (hs : S ⊆ extras) : Correct (replace S) := by
  have hball (x : Word) (hx : x ∈ S) (y : Word) (hy : y ∈ ball x) : y ∈ ball (owner x) :=
    (extras_info.2.1 x (hs hx)).2.2.2.2.2.2 y hy
  have hcross (x : Word) (hx : x ∈ S) (z : Word) (hz : z ∈ zero 13 \ S.image owner)
      (y : Word) (hy : y ∈ ball x) (hz' : y ∈ ball z) : False := by
    have he := zero_correct 13 _ (owner_zero (hs hx)) _ (mem_sdiff.mp hz).1 y (hball x hx y hy) hz'
    exact (mem_sdiff.mp hz).2 (he ▸ mem_image_of_mem owner hx)
  intro x hx z hz y hy hz'
  rcases mem_union.mp hx with a|a <;> rcases mem_union.mp hz with b|b
  · exact zero_correct 13 _ (mem_sdiff.mp a).1 _ (mem_sdiff.mp b).1 y hy hz'
  · exact (hcross z b x a y hz' hy).elim
  · exact (hcross x a z b y hy hz').elim
  · exact extras_info.2.2 _ (hs a) _ (hs b) (zero_correct 13 _ (owner_zero (hs a))
      _ (owner_zero (hs b)) y (hball x a y hy) (hball z b y hz'))

#print axioms extras_info
#print axioms replace_correct
#print axioms replace_size
end VT.Residual

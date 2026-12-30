import UniformReal
noncomputable section
namespace VT.Uniform
open Finset VT.Box
variable {w : ℕ} [NeZero w] {A : Finset (Fin w)}

def Covers (S : Finset (Fin w)) (x : Fin w) :=
  ∀ p ∈ w.primeFactors, ¬ p ∣ x.val → ∃ t ∈ S, ¬ p ∣ t.val

def Full (A : Finset (Fin w)) := ∀ p ∈ w.primeFactors, ∃ t ∈ A, ¬ p ∣ t.val

theorem covers_one (S : Finset (Fin w)) : Covers S 1 ↔ Full S := by
  constructor
  · intro h p hp
    obtain ⟨h₁,h₂,_⟩ := Nat.mem_primeFactors.mp hp
    exact h p hp (by rw [Fin.val_one']; exact fun hh => h₁.not_dvd_one (((Nat.mod_modEq 1 w).dvd_iff h₂).mp hh))
  · exact fun h p hp _ => h p hp

omit [NeZero w] in
theorem sum_dvd {p : ℕ} {x y : Fin w} (hp : p ∣ w) (hx : p ∣ x.val) (hy : p ∣ y.val) :
    p ∣ (x+y).val := by
  rw [Fin.val_add]
  exact ((Nat.mod_modEq _ w).dvd_iff hp).mpr (dvd_add hx hy)

theorem covers_union {S T : Finset (Fin w)} {x y : Fin w} (hs : Covers S x)
    (ht : Covers T y) : Covers (S ∪ T) (x+y) := by
  intro p hp h
  by_cases hx : p ∣ x.val
  · obtain ⟨b,hb,hb'⟩ := ht p hp (fun hh => h (sum_dvd (Nat.mem_primeFactors.mp hp).2.1 hx hh))
    exact ⟨b, mem_union_right _ hb, hb'⟩
  · obtain ⟨b,hb,hb'⟩ := hs p hp hx
    exact ⟨b, mem_union_left _ hb, hb'⟩

theorem covers_neg {S : Finset (Fin w)} {x : Fin w} (hs : Covers S x) : Covers S (-x) := by
  intro p hp h
  apply hs p hp
  intro ht
  apply h
  rw [Fin.val_neg]
  split
  · exact dvd_zero _
  · exact Nat.dvd_sub (Nat.mem_primeFactors.mp hp).2.1 ht

omit [NeZero w] in
theorem best_cover (H : Full A) (x : Fin w) : ∃ S : Finset (Fin w), S ⊆ A ∧ Covers S x ∧
    ∀ T : Finset (Fin w), T ⊆ A → Covers T x → S.card ≤ T.card := by
  classical
  let B := A.powerset.filter (fun S => Covers S x)
  have ha : A ∈ B := mem_filter.mpr ⟨mem_powerset.mpr (by rfl), fun p hp _ => H p hp⟩
  obtain ⟨S,hs,h⟩ := exists_min_image B Finset.card ⟨A,ha⟩
  obtain ⟨hu,hv⟩ := mem_filter.mp hs
  exact ⟨S,mem_powerset.mp hu,hv,fun T ht hc => h T (mem_filter.mpr ⟨mem_powerset.mpr ht,hc⟩)⟩

def cost (A : Finset (Fin w)) (x : Fin w) : ℕ := by
  classical
  exact if H : Full A then (best_cover H x).choose.card else 0

theorem cost_witness (H : Full A) (x : Fin w) :
    ∃ S : Finset (Fin w), S ⊆ A ∧ Covers S x ∧ S.card = cost A x := by
  rw [cost, dif_pos H]
  have h := (best_cover H x).choose_spec
  exact ⟨_,h.1,h.2.1,rfl⟩

theorem cost_le (H : Full A) {S : Finset (Fin w)} {x : Fin w} (h : S ⊆ A) (hc : Covers S x) :
    cost A x ≤ S.card := by
  rw [cost, dif_pos H]
  exact (best_cover H x).choose_spec.2.2 S h hc

theorem cost_add (H : Full A) (x y : Fin w) : cost A (x+y) ≤ cost A x + cost A y := by
  obtain ⟨S,hS,hs,he⟩ := cost_witness H x
  obtain ⟨T,hT,ht,he'⟩ := cost_witness H y
  rw [← he, ← he']
  exact (cost_le H (union_subset hS hT) (covers_union hs ht)).trans (card_union_le S T)

theorem cost_neg (H : Full A) (x : Fin w) : cost A (-x) = cost A x := by
  have hh (t : Fin w) : cost A (-t) ≤ cost A t := by
    obtain ⟨S,hS,hs,he⟩ := cost_witness H t
    exact (cost_le H hS (covers_neg hs)).trans_eq he
  exact le_antisymm (hh _) (by simpa using hh (-x))

theorem cost_zero (H : Full A) : cost A 0 = 0 := by
  simpa using cost_le H (empty_subset A) (x := 0) (by simp [Covers])

theorem cost_active (H : Full A) {x : Fin w} (hx : x ∈ A) : cost A x ≤ 1 := by
  simpa using cost_le H (singleton_subset_iff.mpr hx) (x := x)
    (fun _ _ ht => ⟨_,mem_singleton_self x,ht⟩)

theorem scarcity (H : Full A) {S : Finset (Fin w)} (hS : S ⊆ A) :
    cost A 1 ≤ S.card + (w.primeFactors.filter fun p => ∀ t ∈ S, p ∣ t.val).card := by
  classical
  let T := w.primeFactors.filter fun p => ∀ t ∈ S, p ∣ t.val
  have hex : ∀ p : ℕ, ∃ t : Fin w, p ∈ T → t ∈ A ∧ ¬ p ∣ t.val := by
    intro p
    by_cases hp : p ∈ T
    · obtain ⟨t,ht,hu⟩ := H p (mem_filter.mp hp).1
      exact ⟨t,fun _ => ⟨ht,hu⟩⟩
    · exact ⟨0,fun h => absurd h hp⟩
  choose f hf using hex
  have hu : T.image f ⊆ A := by
    intro t ht
    obtain ⟨p,hp,rfl⟩ := mem_image.mp ht
    exact (hf p hp).1
  have hc : Full (S ∪ T.image f) := by
    intro p hp
    by_cases h : ∀ t ∈ S, p ∣ t.val
    · have ht : p ∈ T := mem_filter.mpr ⟨hp,h⟩
      exact ⟨_, mem_union_right S (mem_image_of_mem f ht), (hf p ht).2⟩
    · push Not at h
      obtain ⟨t,ht,hv⟩ := h
      exact ⟨_,mem_union_left _ ht,hv⟩
  exact (cost_le H (union_subset hS hu) ((covers_one _).mpr hc)).trans
    ((card_union_le _ _).trans (Nat.add_le_add_left card_image_le _))

theorem scarcity_one (H : Full A) (x : Fin w) (hx : x ∈ A) :
    cost A 1 - 1 ≤ (w.primeFactors.filter fun p => p ∣ x.val).card := by
  have h := scarcity H (singleton_subset_iff.mpr hx)
  simp only [card_singleton, mem_singleton, forall_eq] at h
  omega

theorem scarcity_two (H : Full A) (x : Fin w) (hx : x ∈ A) (y : Fin w) (hy : y ∈ A) :
    cost A 1 - 2 ≤ (w.primeFactors.filter fun p => p ∣ x.val ∧ p ∣ y.val).card := by
  have h := scarcity H (insert_subset hx (singleton_subset_iff.mpr hy))
  have h' : (insert x {y} : Finset (Fin w)).card ≤ 2 := (card_insert_le _ _).trans (by simp)
  simp only [forall_mem_insert, mem_singleton, forall_eq] at h
  omega

def active (ζ : ℂ) (a : Fin w → ℕ) := univ.filter fun t : Fin w => nu ζ a t.val ≠ 0

theorem active_full {ζ : ℂ} {a : Fin w → ℕ} (ho : Odd w) (hζ : IsPrimitiveRoot ζ w)
    (hidx : VT.Gap.idx a ≡ 1 [MOD w]) : Full (active ζ a) := by
  intro p hp
  obtain ⟨t,h,ht⟩ := active_cover ho hζ hidx p hp
  exact ⟨t,mem_filter.mpr ⟨mem_univ _,h⟩,ht⟩

theorem active_path {ζ : ℂ} {a : Fin w → ℕ} (ho : Odd w) (hζ : IsPrimitiveRoot ζ w)
    (H : Full (active ζ a)) {k : ℕ} (hk : cost (active ζ a) 1 = k) :
    ∃ b : Fin k → Fin w, (∀ i, b i ∈ active ζ a) ∧ ∑ i, b i = 1 := by
  obtain ⟨S,hS,hc,he⟩ := cost_witness H 1
  obtain ⟨b,hb,hs⟩ := realize_active (a := a) ho hζ S
    (fun t ht => (mem_filter.mp (hS ht)).2) ((covers_one _).mp hc)
  let e := (Fintype.equivFinOfCardEq (show Fintype.card S = k by simp [he,hk])).symm
  refine ⟨fun i => b (e i),fun i => mem_filter.mpr ⟨mem_univ _,hb _ (e i).property⟩,?_⟩
  rw [Equiv.sum_comp e (fun t : S => b t.val), univ_eq_attach, sum_attach, hs]

end VT.Uniform
#print axioms VT.Uniform.active_path
#print axioms VT.Uniform.scarcity_two

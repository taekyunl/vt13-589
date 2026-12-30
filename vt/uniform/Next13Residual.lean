import Next13Base

/-! A fixed partial selection and its forbidden outputs reduce the rest
of the code to a smaller weighted packing problem. -/
namespace VT.Residual
open Del Finset

def fail (blocked price : Word → ℕ) (a : ℕ) (x : Word) :=
  if 0 < pay blocked x ∨ a ≤ pay price x then 0 else 1

theorem packing {n : ℕ} {C : Finset Word}
    (L : C ⊆ words Bool (n+1)) (H : Correct C) (blocked price : Word → ℕ)
    (a k t : ℕ)
    (h : cube (n+1) (fail blocked price a) = 0)
    (hb : cube n price < (t+1)*a)
    (hn : (C.filter fun x => 0 < pay blocked x).card ≤ k) :
    C.card ≤ k+t := by
  let R := C.filter fun x => ¬ 0 < pay blocked x
  have hu : R.card + (C.filter fun x => 0 < pay blocked x).card = C.card := by
    rw [add_comm]
    exact card_filter_add_card_filter_not _
  rw [cube_eq] at h hb
  have hz (x : Word) (hx : x ∈ R) : a ≤ pay price x := by
    obtain ⟨hc,he⟩ := mem_filter.mp hx
    have hv := (single_le_sum (f := fail blocked price a) (fun _ _ => Nat.zero_le _) (L hc)).trans h.le
    simp [fail,he] at hv
    exact hv
  have hl : R ⊆ C := filter_subset _ _
  have hh : Correct R := fun x hx y hy => H x (hl hx) y (hl hy)
  have hsum := sum_le_sum hz
  rw [sum_const,smul_eq_mul] at hsum
  simp_rw [pay_eq] at hsum
  have hm := partition_outputs (hl.trans L) hh price
  have ht : R.card * a < (t+1) * a := by omega
  have := Nat.lt_of_mul_lt_mul_right ht
  omega

theorem core_hits {C S : Finset Word} (H : Correct C) (hs : S ⊆ C)
    (blocked : Word → ℕ) (h : ∀ y, 0 < blocked y → y ∈ S.biUnion ball ∨
      ∀ x ∈ C, y ∉ ball x) :
    (C.filter fun x => 0 < pay blocked x).card ≤ S.card := by
  apply card_le_card
  intro x hx
  obtain ⟨hx,hp⟩ := mem_filter.mp hx
  rw [pay_eq] at hp
  obtain ⟨y,hy,hb⟩ := (sum_pos_iff_of_nonneg (fun _ _ => Nat.zero_le _)).mp hp
  obtain ⟨z,hz,hz'⟩ := mem_biUnion.mp ((h y hb).resolve_right (fun hb' => hb' x hx hy))
  rw [H x hx z (hs hz) y hy hz']
  exact hz

end VT.Residual
#print axioms VT.Residual.packing
#print axioms VT.Residual.core_hits


namespace VT.Residual
open Del Finset
def core (n : ℕ) (g : Word → Bool) := (words Bool (n+1)).filter fun x => g x

theorem fixed {n : ℕ} {C : Finset Word}
    (L : C ⊆ words Bool (n+1)) (H : Correct C) (blocked price : Word → ℕ)
    (a k t : ℕ) (g : Word → Bool) (hs : core n g ⊆ C)
    (hh : cube (n+1) (fun x => if g x then pay blocked x else 0) = cube n blocked)
    (hk : cube (n+1) (fun x => if g x then 1 else 0) = k)
    (h : cube (n+1) (fail blocked price a) = 0)
    (hb : cube n price < (t+1)*a) : C.card ≤ k+t := by
  apply packing L H blocked price a k t h hb
  rw [cube_eq,← sum_filter, sum_const, smul_eq_mul,mul_one] at hk
  rw [← hk]
  apply card_le_card
  rw [cube_eq,← sum_filter,cube_eq] at hh
  change ∑ x ∈ core n g, pay blocked x = _ at hh
  have he := partition_outputs L H blocked
  simp_rw [← pay_eq] at he
  have hh' := sum_sdiff hs (f:=fun x => pay blocked x)
  intro x hx
  obtain ⟨hc,hp⟩ := mem_filter.mp hx
  by_contra hnot
  have hsum := single_le_sum (f:=fun x => pay blocked x) (fun _ _ => Nat.zero_le _)
    (mem_sdiff.mpr ⟨hc,show x ∉ core n g from hnot⟩)
  omega
end VT.Residual
#print axioms VT.Residual.fixed


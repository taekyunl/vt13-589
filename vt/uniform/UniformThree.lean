import UniformReal

/-!
At order three there are three possible error directions.  A mixed
difference separates the cyclic main term from their sum.  Only reductions
modulo primes (not prime powers) are needed to choose the shifts.
-/

noncomputable section
namespace VT.Uniform
open Finset VT.Box
open scoped Fin.CommRing

variable {w : ℕ} [NeZero w]

private def redP {p : ℕ} (hp : p ∈ w.primeFactors) : Fin w →+ ZMod p :=
  AddMonoidHom.mk' (fun t : Fin w => (t.val : ZMod p)) (by
    intro x y
    change ((x+y).val : ZMod p) = (x.val : ZMod p) + y.val
    rw [Fin.val_add, ← Nat.cast_add]
    exact (ZMod.natCast_eq_natCast_iff _ _ _).mpr
      (Nat.ModEq.of_dvd (Nat.mem_primeFactors.mp hp).2.1 (Nat.mod_modEq _ _)))

private lemma redP_one {p : ℕ} (hp : p ∈ w.primeFactors) :
    redP hp 1 = 1 := by
  change ((1 : Fin w).val : ZMod p) = 1
  rw [← Nat.cast_one (R := Fin w), Fin.val_natCast]
  have h := (ZMod.natCast_eq_natCast_iff _ _ _).mpr
    (Nat.ModEq.of_dvd (Nat.mem_primeFactors.mp hp).2.1 (Nat.mod_modEq 1 w))
  exact h.trans (Nat.cast_one (R := ZMod p))

private lemma redP_zero_iff {p : ℕ} (hp : p ∈ w.primeFactors) (x : Fin w) :
    redP hp x = 0 ↔ p ∣ x.val :=
  ZMod.natCast_eq_zero_iff _ _

private lemma redP_one_iff {p : ℕ} (hp : p ∈ w.primeFactors) (x : Fin w) :
    redP hp x = 1 ↔ x.val ≡ 1 [MOD p] := by
  change (x.val : ZMod p) = 1 ↔ _
  simpa only [Nat.cast_one] using ZMod.natCast_eq_natCast_iff x.val 1 p

omit [NeZero w] in
private lemma redP_two_ne {p : ℕ} (hp : p ∈ w.primeFactors) (ho : Odd w) :
    (1 : ZMod p) + 1 ≠ 0 := by
  rw [one_add_one_eq_two]
  intro he
  have hd : p ∣ 2 := (ZMod.natCast_eq_zero_iff 2 p).mp (by simpa using he)
  have h := (Nat.prime_dvd_prime_iff_eq (Nat.prime_of_mem_primeFactors hp) Nat.prime_two).mp hd
  exact ho.not_two_dvd_nat (h ▸ (Nat.mem_primeFactors.mp hp).2.1)

/-- A shift supported on exactly the primes dividing both inputs. -/
private lemma shift_pair (y z : Fin w) :
    ∃ A : Fin w, ∀ p, ∀ hp : p ∈ w.primeFactors,
      redP hp A = if redP hp y = 0 ∧ redP hp z = 0 then 1 else 0 := by
  let f := fun p => if p ∣ y.val ∧ p ∣ z.val then 1 else 0
  have hne : ∀ p ∈ w.primeFactors, p ≠ 0 :=
    fun _ hp => (Nat.prime_of_mem_primeFactors hp).ne_zero
  have hpair : (w.primeFactors : Set ℕ).Pairwise (Function.onFun Nat.Coprime id) :=
    fun _ hp _ hq h => (Nat.coprime_primes (Nat.prime_of_mem_primeFactors hp)
      (Nat.prime_of_mem_primeFactors hq)).mpr h
  obtain ⟨A, hA⟩ := Nat.chineseRemainderOfFinset f id w.primeFactors hne hpair
  refine ⟨(A : Fin w), ?_⟩
  intro p hp
  simp only [redP_zero_iff]
  change (((A : Fin w).val : ℕ) : ZMod p) = _
  rw [Fin.val_natCast]
  have h : A % w ≡ f p [MOD p] :=
    (Nat.ModEq.of_dvd (Nat.mem_primeFactors.mp hp).2.1 (Nat.mod_modEq A w)).trans (hA p hp)
  rw [(ZMod.natCast_eq_natCast_iff _ _ _).mpr h]
  simp [f, Nat.cast_ite]

private def sw {R : Type*} [Zero R] (e : Bool) (a : R) : R := if e then a else 0

private lemma local_corner {R : Type*} [CommRing R] [Nontrivial R] [DecidableEq R]
    (h2 : (1 : R) + 1 ≠ 0)
    {x y z A B : R} (hs : x + y + z = 1) (hsep : x = 1 → z ≠ 1)
    (ha : A = if y = 0 ∧ z = 0 then 1 else 0)
    (hb : B = if x = 0 ∧ y = 0 then 1 else 0)
    (i j k : Bool) :
    let X := x + sw i A + sw k A
    let Y := y - sw i A - sw j B
    let Z := z + sw j B - sw k A
    (X = 1 → Z ≠ 1) ∧
    ((i = true ∨ k = true) → Y = 0 → Z ≠ 0) ∧
    (i = false → k = false → j = true → X = 0 → Y ≠ 0) := by
  by_cases h : y = 0 ∧ z = 0
  · obtain ⟨rfl, rfl⟩ := h
    simp at hs
    subst x
    subst A B
    have hn : -(1 : R) ≠ 1 := by
      intro he
      exact h2 (by simpa [he] using (neg_add_cancel (1 : R)))
    cases i <;> cases j <;> cases k <;> simp [sw, hn]
  · by_cases h' : x = 0 ∧ y = 0
    · obtain ⟨rfl, rfl⟩ := h'
      simp at hs
      subst z
      subst A B
      cases i <;> cases j <;> cases k <;> simp [sw, h2]
    · rw [if_neg h] at ha
      rw [if_neg h'] at hb
      subst A B
      have hu : y = 0 → z ≠ 0 := fun hy hz => h ⟨hy, hz⟩
      have hv : x = 0 → y ≠ 0 := fun hx hy => h' ⟨hx, hy⟩
      simp only [sw, ite_self, add_zero, sub_zero]
      exact ⟨hsep, fun _ => hu, fun _ _ _ => hv⟩

private lemma redP_sw {p : ℕ} (hp : p ∈ w.primeFactors) (x : Fin w) (e : Bool) :
    redP hp (sw e x) = sw e (redP hp x) := by
  cases e <;> simp [sw]

/-- At the seven noninitial corners, two of the three forward increments
cannot share any prime. At every corner the same is true of the outer two
increments in the reverse order. -/
private lemma sparse_corners (ho : Odd w)
    (ν : Fin w → ℂ)
    (hpair : ∀ x y : Fin w, ν x ≠ 0 → ν y ≠ 0 →
      ∃ p ∈ w.primeFactors, p ∣ x.val ∧ p ∣ y.val)
    (x y z : Fin w) (hs : x + y + z = 1)
    (hsep : ∀ p ∈ w.primeFactors, x.val ≡ 1 [MOD p] → ¬ z.val ≡ 1 [MOD p]) :
    ∃ A B : Fin w, ∀ i j k : Bool,
      let X := x + sw i A + sw k A
      let Z := z + sw j B - sw k A
      ν X * ν (1-X-Z) * ν Z + ν (1-X) * ν (X+Z-1) * ν (1-Z) =
        if i = false ∧ j = false ∧ k = false then ν x * ν y * ν z else 0 := by
  obtain ⟨A, hA⟩ := shift_pair y z
  obtain ⟨B, hB⟩ := shift_pair x y
  refine ⟨A, B, ?_⟩
  intro i j k
  let X := x + sw i A + sw k A
  let Y := y - sw i A - sw j B
  let Z := z + sw j B - sw k A
  have he : 1 - X - Z = Y := by
    unfold X Y Z
    rw [← hs]
    abel
  have hlocal (p) (hp : p ∈ w.primeFactors) :
      (redP hp X = 1 → redP hp Z ≠ 1) ∧
      ((i = true ∨ k = true) → redP hp Y = 0 → redP hp Z ≠ 0) ∧
      (i = false → k = false → j = true → redP hp X = 0 → redP hp Y ≠ 0) := by
    haveI : Fact p.Prime := ⟨Nat.prime_of_mem_primeFactors hp⟩
    have h1 := congrArg (redP hp) hs
    simp only [map_add, redP_one] at h1
    have h2 : redP hp x = 1 → redP hp z ≠ 1 := by
      simp only [Ne, redP_one_iff]
      exact hsep p hp
    simp only [X, Y, Z, map_add, map_sub, redP_sw]
    exact local_corner (redP_two_ne hp ho) h1 h2 (hA p hp) (hB p hp) i j k
  have hr : ν (1-X) * ν (X+Z-1) * ν (1-Z) = 0 := by
    by_contra h
    have hd := (mul_ne_zero_iff.mp h)
    obtain ⟨p, hp, hx, hz⟩ := hpair _ _ (mul_ne_zero_iff.mp hd.1).1 hd.2
    have hx' := (redP_zero_iff hp _).mpr hx
    have hz' := (redP_zero_iff hp _).mpr hz
    simp only [map_sub, redP_one, sub_eq_zero] at hx' hz'
    exact (hlocal p hp).1 hx'.symm hz'.symm
  change ν X * ν (1-X-Z) * ν Z + ν (1-X) * ν (X+Z-1) * ν (1-Z) = _
  rw [hr, add_zero, he]
  split
  · rename_i h
    obtain ⟨rfl, rfl, rfl⟩ := h
    simp [X, Y, Z, sw]
  · rename_i h
    by_contra hne
    obtain ⟨hxy, hz⟩ := mul_ne_zero_iff.mp hne
    obtain ⟨hx, hy⟩ := mul_ne_zero_iff.mp hxy
    by_cases hit : i = true ∨ k = true
    · obtain ⟨p, hp, hy', hz'⟩ := hpair Y Z hy hz
      exact (hlocal p hp).2.1 hit ((redP_zero_iff hp _).mpr hy') ((redP_zero_iff hp _).mpr hz')
    · obtain ⟨p, hp, hx', hy'⟩ := hpair X Y hx hy
      have hi : i = false := Bool.eq_false_iff.mpr (fun h => hit (Or.inl h))
      have hk : k = false := Bool.eq_false_iff.mpr (fun h => hit (Or.inr h))
      have hj : j = true := Bool.eq_true_of_not_eq_false (fun h' => h ⟨hi, h', hk⟩)
      exact (hlocal p hp).2.2 hi hk hj ((redP_zero_iff hp _).mpr hx') ((redP_zero_iff hp _).mpr hy')

/-- The mixed difference annihilates a sum of three functions constant
along the three directions. -/
private lemma mixed_difference (f g h : Fin w → ℂ) (x z A B : Fin w) (v : ℂ)
    (he : ∀ i j k : Bool,
      let X := x + sw i A + sw k A
      let Z := z + sw j B - sw k A
      f X + g Z + h (X+Z) = if i = false ∧ j = false ∧ k = false then v else 0) :
    v = 0 := by
  have h000 := he false false false
  have h001 := he false false true
  have h010 := he false true false
  have h011 := he false true true
  have h100 := he true false false
  have h101 := he true false true
  have h110 := he true true false
  have h111 := he true true true
  have hshift (u t : Fin w) : u + A + (t - A) = u + t := by abel
  simp [sw, hshift] at h000 h001 h010 h011 h100 h101 h110 h111
  linear_combination -h000 + h001 + h010 - h011 + h100 - h101 - h110 + h111

/-- Order-three noncancellation at an arbitrary odd modulus. If a three-element
active cover exists but every active pair misses a prime, the two cubic cycles
cannot be written as a sum of functions of x, z and x+z. -/
theorem three_separation {ζ : ℂ} {a : Fin w → ℕ} (ho : Odd w) (hζ : IsPrimitiveRoot ζ w)
    (S : Finset (Fin w)) (hS : S.card = 3) (ha : ∀ t ∈ S, nu ζ a t.val ≠ 0)
    (hc : ∀ p ∈ w.primeFactors, ∃ t ∈ S, ¬ p ∣ t.val)
    (hpair : ∀ x y : Fin w, nu ζ a x.val ≠ 0 → nu ζ a y.val ≠ 0 →
      ∃ p ∈ w.primeFactors, p ∣ x.val ∧ p ∣ y.val) :
    let ν := fun x : Fin w => nu ζ a x.val
    ∀ f g h : Fin w → ℂ, ∃ x z : Fin w,
      ν x * ν (1-x-z) * ν z + ν (1-x) * ν (x+z-1) * ν (1-z) ≠ f x + g z + h (x+z) := by
  intro ν f g h
  obtain ⟨i, j, k, hij, hik, hjk, rfl⟩ := card_eq_three.mp hS
  obtain ⟨b, hb, hs, hsep⟩ := realize_active_pair ho hζ _ ha hc i k
  have hs' : b i + b j + b k = 1 := by simpa [hij, hik, hjk, add_assoc] using hs
  obtain ⟨A, B, hmix⟩ := sparse_corners ho ν hpair (b i) (b j) (b k) hs'
    (hsep (by simp) hik)
  by_contra he
  push Not at he
  have hn : ν (b i) * ν (b j) * ν (b k) ≠ 0 :=
    mul_ne_zero (mul_ne_zero (hb i (by simp)) (hb j (by simp))) (hb k (by simp))
  apply hn
  apply mixed_difference f g h (b i) (b k) A B
  intro i' j' k'
  dsimp only
  rw [← he]
  exact hmix _ _ _

end VT.Uniform

#print axioms VT.Uniform.three_separation

import UniformThree
import UniformPath
import UniformSparse
import UniformDensity

/-!
# Separation of the cyclic main term in all degrees

The active cover gives a nonzero term in the shortest-path contribution.
The line-invariant errors cannot cancel it. Use a constant test at order
two, a mixed difference at order three, and commuting averages at higher
orders. There are no error directions at order one.
-/

noncomputable section
namespace VT.Uniform
open Finset VT.Box

variable {w d : ℕ} [NeZero w] {ζ : ℂ} {a : Fin w → ℕ}

private lemma path_three (ν : Fin w → ℂ) (x : Fin 2 → Fin w) (σ : Equiv.Perm (Fin 2)) :
    prodPath ν σ x = ν (x (σ 0)) * ν (x (σ 1) - x (σ 0)) * ν (1 - x (σ 1)) := by
  unfold prodPath
  rw [Fin.prod_univ_three]
  have h0 : inc σ x 0 = x (σ 0) := by
    change x (σ 0) - 0 = _
    exact sub_zero _
  have h1 : inc σ x 1 = x (σ 1) - x (σ 0) := by rfl
  have h2 : inc σ x 2 = 1 - x (σ 1) := by rfl
  rw [h0,h1,h2]

private lemma main_three (ν : Fin w → ℂ) (x z : Fin w) :
    mainTerm ν ![x,1-z] =
      ν x * ν (1-x-z) * ν z + ν (1-x) * ν (x+z-1) * ν (1-z) := by
  have hu : (univ : Finset (Equiv.Perm (Fin 2))) = {1, Equiv.swap (0 : Fin 2) 1} := by decide
  have hn : (1 : Equiv.Perm (Fin 2)) ∉ ({Equiv.swap (0 : Fin 2) 1} : Finset (Equiv.Perm (Fin 2))) := by decide
  rw [mainTerm, hu, sum_insert hn, sum_singleton, path_three, path_three]
  simp only [Equiv.Perm.one_apply, Equiv.swap_apply_left, Equiv.swap_apply_right,
    Matrix.cons_val_zero, Matrix.cons_val_one]
  rw [show 1 - z - x = 1 - x - z by abel, show 1 - (1-z) = z by abel,
    show x - (1-z) = x+z-1 by abel]
  ring

private lemma errors_three (E : Finset (Fin 2) → (Fin 2 → Fin w) → ℂ)
    (he : ∀ i ∈ univ.erase (∅ : Finset (Fin 2)), ∀ x u, E i (linePoint i x u) = E i x)
    (x z : Fin w) :
    (∑ i ∈ univ.erase (∅ : Finset (Fin 2)), E i) ![x,1-z] =
      E {1} ![x,0] + E {0} ![0,1-z] + E {0,1} ![x+z,1] := by
  have hu : univ.erase (∅ : Finset (Fin 2)) = {{0},{1},{0,1}} := by decide
  have hn0 : ({0} : Finset (Fin 2)) ∉ ({ {1}, {0,1} } : Finset (Finset (Fin 2))) := by decide
  have hn1 : ({1} : Finset (Fin 2)) ∉ ({ {0,1} } : Finset (Finset (Fin 2))) := by decide
  have h0 := he {0} (by decide) ![0,1-z] x
  have h1 := he {1} (by decide) ![x,0] (1-z)
  have h2 := he {0,1} (by decide) ![x+z,1] (-z)
  rw [show linePoint {0} ![0,1-z] x = ![x,1-z] from by
    funext j; fin_cases j <;> simp [linePoint]] at h0
  rw [show linePoint {1} ![x,0] (1-z) = ![x,1-z] from by
    funext j; fin_cases j <;> simp [linePoint]] at h1
  rw [show linePoint {0,1} ![x+z,1] (-z) = ![x,1-z] from by
    funext j; fin_cases j <;> simp [linePoint, sub_eq_add_neg]] at h2
  rw [hu, sum_insert hn0, sum_insert hn1, sum_singleton]
  simp only [Pi.add_apply, h0, h1, h2]
  ring

private lemma sep_three (ho : Odd w) (hζ : IsPrimitiveRoot ζ w)
    (H : Full (active ζ a)) (hk : cost (active ζ a) 1 = 3)
    (E : Finset (Fin 2) → (Fin 2 → Fin w) → ℂ)
    (he : ∀ i ∈ univ.erase (∅ : Finset (Fin 2)), ∀ x u, E i (linePoint i x u) = E i x) :
    mainTerm (d := 2) (fun t => nu ζ a t.val) ≠ ∑ i ∈ univ.erase (∅ : Finset (Fin 2)), E i := by
  have hp : ∀ x y : Fin w, nu ζ a x.val ≠ 0 → nu ζ a y.val ≠ 0 →
      ∃ p ∈ w.primeFactors, p ∣ x.val ∧ p ∣ y.val := by
    intro x y hx hy
    have hu := scarcity_two H x (mem_filter.mpr ⟨mem_univ _, hx⟩)
      y (mem_filter.mpr ⟨mem_univ _, hy⟩)
    rw [hk] at hu
    obtain ⟨p,hp⟩ := card_pos.mp hu
    exact ⟨p, mem_filter.mp hp⟩
  obtain ⟨S, hS, hc, hs⟩ := cost_witness H 1
  have h' := three_separation (a := a) ho hζ S (hs.trans hk)
    (fun t ht => (mem_filter.mp (hS ht)).2) ((covers_one _).mp hc) hp
  obtain ⟨x,z,hxz⟩ := h' (fun x => E {1} ![x,0]) (fun z => E {0} ![0,1-z])
    (fun u => E {0,1} ![u,1])
  intro h
  exact hxz (((main_three _ x z).symm.trans (congrFun h _)).trans (errors_three E he x z))

private lemma sep_two (H : Full (active ζ a)) (hk : cost (active ζ a) 1 = 2)
    (hn : ∃ x : Fin 1 → Fin w, mainTerm (fun t => nu ζ a t.val) x ≠ 0)
    (E : Finset (Fin 1) → (Fin 1 → Fin w) → ℂ)
    (he : ∀ i ∈ univ.erase (∅ : Finset (Fin 1)), ∀ x u, E i (linePoint i x u) = E i x) :
    mainTerm (d := 1) (fun t => nu ζ a t.val) ≠ ∑ i ∈ univ.erase (∅ : Finset (Fin 1)), E i := by
  have hvan : nu ζ a (1 : Fin w).val = 0 := by
    by_contra hv
    have h := cost_active H (x := 1) (mem_filter.mpr ⟨mem_univ _,hv⟩)
    omega
  have hz : mainTerm (w := w) (d := 1) (fun t => nu ζ a t.val) 0 = 0 := by
    unfold mainTerm
    apply sum_eq_zero
    intro σ _
    rw [prodPath, Fin.prod_univ_two]
    have hi : inc σ (0 : Fin 1 → Fin w) 1 = 1 := by
      change 1 - 0 = (1 : Fin w)
      exact sub_zero _
    rw [hi, hvan, mul_zero]
  have hu : univ.erase (∅ : Finset (Fin 1)) = {{0}} := by decide
  obtain ⟨x, hx⟩ := hn
  intro h
  have he' := he {0} (by decide) 0 (x 0)
  have heq : linePoint {0} 0 (x 0) = x := by
    funext i
    fin_cases i
    simp [linePoint]
  rw [heq] at he'
  rw [hu, sum_singleton] at h
  rw [h] at hz hx
  exact hx (he'.trans hz)

/-- The homomorphism whose lines translate exactly the selected coordinates. -/
def binaryDir (S : Finset (Fin d)) : Fin w →+ (Fin d → Fin w) where
  toFun h i := if i ∈ S then h else 0
  map_zero' := by ext1 i; simp
  map_add' x y := by
    ext1 i
    simp only [Pi.add_apply]
    split <;> simp

/-- Arbitrary-order separation. The critical value is the covering cost of 1.
No upper bound on the number of prime divisors of w occurs in the theorem. -/
theorem mainTerm_separation (ho : Odd w) (hζ : IsPrimitiveRoot ζ w)
    (H : Full (active ζ a)) (hk : cost (active ζ a) 1 = d+1)
    (E : Finset (Fin d) → (Fin d → Fin w) → ℂ)
    (he : ∀ i ∈ univ.erase (∅ : Finset (Fin d)), ∀ x u, E i (linePoint i x u) = E i x) :
    mainTerm (d := d) (fun t => nu ζ a t.val) ≠ ∑ i ∈ univ.erase (∅ : Finset (Fin d)), E i := by
  have hn := mainTerm_nonzero ho hζ H hk
  by_cases hd : 3 ≤ d
  · let s := univ.erase (∅ : Finset (Fin d))
    have hb : s.card * (2 * (active ζ a).card) < Fintype.card (Fin w) := by
      rw [show s.card = 2 ^ d - 1 from by
        unfold s
        rw [card_erase_of_mem (mem_univ _), card_univ, Fintype.card_finset,
          Fintype.card_fin], Fintype.card_fin]
      exact active_density ho (k := d+1) (by omega) (active ζ a)
        (fun x hx y hy => hk ▸ scarcity_two H x hx y hy)
    apply sparse_separation (s := s) (binaryDir (w := w)) _ hn _ hb _ E he
    intro i hi x
    exact binary_line_bound (k := d+1) (by omega) (by simp) (cost (active ζ a)) (active ζ a)
      i (nonempty_iff_ne_empty.mpr (mem_erase.mp hi).1) x _
      (fun _ hu => mainTerm_ranked H hk (mem_filter.mp hu).2)
  · have hlt : d < 3 := by omega
    interval_cases d
    · have hs : univ.erase (∅ : Finset (Fin 0)) = ∅ := by decide
      rw [hs, sum_empty]
      obtain ⟨x, hx⟩ := hn
      exact fun heq => hx (congrFun heq x)
    · exact sep_two H hk hn E he
    · exact sep_three ho hζ H hk E he

end VT.Uniform

#print axioms VT.Uniform.mainTerm_separation

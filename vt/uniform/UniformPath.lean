import UniformCover
import UniformLine

/-!
# Noncancellation and rank geometry of the principal cyclic coefficient

A nonzero path product gives a walk of length k by active increments from
0 to 1, where k is the covering cost of 1. Every segment therefore realizes
the distance between its endpoints. This determines the order uniquely and
shows that nonzero products cannot cancel when summing over permutations.
-/

noncomputable section
namespace VT.Uniform
open Finset VT.Box

variable {w d : ℕ} [NeZero w]

/-- Increments along 0, x (σ 0), ..., x (σ (d-1)), 1. -/
def inc (σ : Equiv.Perm (Fin d)) (x : Fin d → Fin w) (i : Fin (d+1)) : Fin w :=
  Fin.snoc (α := fun _ => Fin w) (x ∘ σ) 1 i -
    Fin.cons (α := fun _ => Fin w) 0 (x ∘ σ) i

/-- Product associated to one ordering of the internal points. -/
def prodPath (ν : Fin w → ℂ) (σ : Equiv.Perm (Fin d)) (x : Fin d → Fin w) : ℂ :=
  ∏ i, ν (inc σ x i)

/-- Sum over cyclic orderings with a fixed initial edge. -/
def mainTerm (ν : Fin w → ℂ) (x : Fin d → Fin w) : ℂ :=
  ∑ σ : Equiv.Perm (Fin d), prodPath ν σ x

private def node (σ : Equiv.Perm (Fin d)) (x : Fin d → Fin w) (q : ℕ) : Fin w :=
  if h : q < d+1 then Fin.cons (α := fun _ => Fin w) 0 (x ∘ σ) ⟨q,h⟩ else 1

private theorem node_zero (σ : Equiv.Perm (Fin d)) (x : Fin d → Fin w) :
    node σ x 0 = 0 := by
  rw [node, dif_pos (Nat.succ_pos d)]
  exact Fin.cons_zero (α := fun _ => Fin w) 0 (x ∘ σ)

private theorem node_internal (σ : Equiv.Perm (Fin d)) (x : Fin d → Fin w) (i : Fin d) :
    node σ x (i.val + 1) = x (σ i) := by
  rw [node, dif_pos (Nat.succ_lt_succ i.isLt)]
  exact Fin.cons_succ (α := fun _ => Fin w) 0 (x ∘ σ) i

private theorem node_last (σ : Equiv.Perm (Fin d)) (x : Fin d → Fin w) :
    node σ x (d+1) = 1 := by simp [node]

private theorem node_next (σ : Equiv.Perm (Fin d)) (x : Fin d → Fin w) (i : Fin (d+1)) :
    node σ x (i.val + 1) = Fin.snoc (α := fun _ => Fin w) (x ∘ σ) 1 i := by
  rcases Fin.eq_castSucc_or_eq_last i with ⟨j,rfl⟩ | rfl
  · rw [Fin.snoc_castSucc, Fin.val_castSucc, node_internal]
    rfl
  · rw [Fin.snoc_last, Fin.val_last, node_last]

private theorem inc_node (σ : Equiv.Perm (Fin d)) (x : Fin d → Fin w) (i : Fin (d+1)) :
    inc σ x i = node σ x (i.val + 1) - node σ x i.val := by
  rw [inc, node_next, node, dif_pos i.isLt]

variable {A : Finset (Fin w)} {P : ℕ → Fin w} {k : ℕ}

private theorem cost_walk_le (H : Full A)
    (ha : ∀ i : ℕ, i < k → P (i + 1) - P i ∈ A)
    {i j : ℕ} (hi : i ≤ j) (hj : j ≤ k) :
    cost A (P j - P i) ≤ j - i := by
  induction j, hi using Nat.le_induction with
  | base => rw [sub_self, cost_zero H, Nat.sub_self]
  | succ j hij ih =>
    have hb := cost_active H (ha j hj)
    have hc := cost_add H (P (j+1) - P j) (P j - P i)
    rw [sub_add_sub_cancel] at hc
    have hd := ih (Nat.le_of_succ_le hj)
    omega

private theorem cost_walk_sub (H : Full A) (hk : cost A 1 = k)
    (hp : P 0 = 0) (hq : P k = 1)
    (ha : ∀ i : ℕ, i < k → P (i + 1) - P i ∈ A)
    {i j : ℕ} (hi : i ≤ j) (hj : j ≤ k) :
    cost A (P j - P i) = j - i := by
  have h₁ := cost_walk_le H ha (Nat.zero_le i) (hi.trans hj)
  have h₂ := cost_walk_le H ha hi hj
  have h₃ := cost_walk_le H ha hj le_rfl
  have h₄ := cost_add H (P j - P i) (P i - P 0)
  have h₅ := cost_add H (P k - P j) (P j - P 0)
  rw [sub_add_sub_cancel] at h₄
  rw [sub_add_sub_cancel, hq, hp, sub_zero, hk] at h₅
  rw [hq] at h₃
  rw [hp] at h₄ h₁
  omega

private theorem cost_walk_dist (H : Full A) (hk : cost A 1 = k)
    (hp : P 0 = 0) (hq : P k = 1)
    (ha : ∀ i : ℕ, i < k → P (i + 1) - P i ∈ A)
    {i j : ℕ} (hi : i ≤ k) (hj : j ≤ k) :
    cost A (P i - P j) = Nat.dist i j := by
  rcases le_total j i with hl | hl
  · exact (cost_walk_sub H hk hp hq ha hl hi).trans (Nat.dist_eq_sub_of_le_right hl).symm
  · rw [← cost_neg H, neg_sub]
    exact (cost_walk_sub H hk hp hq ha hl hj).trans (Nat.dist_eq_sub_of_le hl).symm

variable {σ : Equiv.Perm (Fin d)} {x : Fin d → Fin w}

private theorem node_active (ha : ∀ i, inc σ x i ∈ A) :
    ∀ i : ℕ, i < d+1 → node σ x (i + 1) - node σ x i ∈ A := by
  intro i hi
  exact (inc_node σ x ⟨i, hi⟩) ▸ ha ⟨i,hi⟩

/-- Every internal point of an active path has rank determined by its position. -/
theorem rank_position (H : Full A) (hk : cost A 1 = d+1)
    (ha : ∀ i, inc σ x i ∈ A) (i : Fin d) :
    cost A (x (σ i)) = i.val + 1 := by
  have h := cost_walk_sub H hk (node_zero σ x) (node_last σ x) (node_active ha)
    (Nat.zero_le (i.val + 1)) (Nat.succ_le_succ i.isLt.le)
  rw [node_internal, node_zero, sub_zero, Nat.sub_zero] at h
  exact h

/-- The active path is unique. -/
theorem active_order_unique (H : Full A) (hk : cost A 1 = d+1)
    {τ : Equiv.Perm (Fin d)} (ha : ∀ i, inc σ x i ∈ A) (hb : ∀ i, inc τ x i ∈ A) :
    σ = τ := by
  apply Equiv.Perm.ext
  intro i
  obtain ⟨j, hj⟩ := τ.surjective (σ i)
  have h := rank_position H hk hb j
  rw [hj, rank_position H hk ha] at h
  have : i = j := Fin.ext (Nat.succ.inj h)
  exact (this ▸ hj.symm : σ i = τ i)

/-- An active ordering exhibits all the properties of a ranked configuration. -/
theorem ranked_of_active_order (H : Full A) (hk : cost A 1 = d+1)
    (ha : ∀ i, inc σ x i ∈ A) :
    Ranked (d+1) (cost A) A x := by
  have hr := rank_position H hk ha
  have hs := node_active ha
  constructor
  · intro i
    obtain ⟨j, rfl⟩ := σ.surjective i
    rw [hr]
    exact ⟨by omega, Nat.succ_lt_succ j.isLt⟩
  · intro i l he
    obtain ⟨u, rfl⟩ := σ.surjective i
    obtain ⟨v, rfl⟩ := σ.surjective l
    change cost A (x (σ u)) = cost A (x (σ v)) at he
    rw [hr, hr] at he
    exact congrArg σ (Fin.ext (Nat.succ.inj he))
  · intro i l
    obtain ⟨u, rfl⟩ := σ.surjective i
    obtain ⟨v, rfl⟩ := σ.surjective l
    rw [hr, hr, ← node_internal σ x u, ← node_internal σ x v]
    exact cost_walk_dist H hk (node_zero σ x) (node_last σ x) hs
      (Nat.succ_le_succ u.isLt.le) (Nat.succ_le_succ v.isLt.le)
  · intro i he
    obtain ⟨u, rfl⟩ := σ.surjective i
    rw [hr] at he
    have hu : u.val = 0 := by omega
    have hh := hs u.val (Nat.lt_succ_of_lt u.isLt)
    rw [node_internal, hu, node_zero, sub_zero] at hh
    exact hh
  · intro i l he
    obtain ⟨u, rfl⟩ := σ.surjective i
    obtain ⟨v, rfl⟩ := σ.surjective l
    rw [hr, hr] at he
    have hu : u.val = v.val + 1 := Nat.succ.inj he
    have hh := hs u.val (Nat.lt_succ_of_lt u.isLt)
    rw [node_internal, hu, node_internal] at hh
    exact hh

/-- Construct a tuple of internal vertices with prescribed increments. -/
theorem exists_inc (b : Fin (d+1) → Fin w) (hb : ∑ i, b i = 1) :
    ∃ x : Fin d → Fin w, ∀ i, inc 1 x i = b i := by
  let f : ℕ → Fin w := fun i => if h : i < d+1 then b ⟨i,h⟩ else 0
  let x : Fin d → Fin w := fun i => ∑ j ∈ range (i.val+1), f j
  have hb' (i : Fin (d+1)) : f i.val = b i := by simp only [f, dif_pos i.isLt]
  have hs : ∑ j ∈ range (d+1), f j = 1 := by
    rw [← Fin.sum_univ_eq_sum_range]
    simp_rw [hb']
    exact hb
  have he (i : Fin (d+1)) : node 1 x i.val = ∑ j ∈ range i.val, f j := by
    rcases Fin.eq_zero_or_eq_succ i with rfl | ⟨i,rfl⟩
    · simp [node_zero]
    · rw [Fin.val_succ, node_internal]
      rfl
  have he' (i : Fin (d+1)) : node 1 x (i.val + 1) = ∑ j ∈ range (i.val + 1), f j := by
    rcases Fin.eq_castSucc_or_eq_last i with ⟨j,rfl⟩ | rfl
    · exact he j.succ
    · rw [Fin.val_last, node_last, hs]
  refine ⟨x, fun i => ?_⟩
  rw [inc_node, he', he, sum_range_succ, add_sub_cancel_left, hb']

variable {ζ : ℂ} {a : Fin w → ℕ}

private theorem active_of_prod (h : prodPath (fun t => nu ζ a t.val) σ x ≠ 0) :
    ∀ i, inc σ x i ∈ active ζ a :=
  fun i => mem_filter.mpr ⟨mem_univ _, prod_ne_zero_iff.mp h i (mem_univ _)⟩

/-- Nonzero values of the principal cyclic coefficient occur only on
ranked configurations. -/
theorem mainTerm_ranked (H : Full (active ζ a)) (hk : cost (active ζ a) 1 = d+1)
    {x : Fin d → Fin w} (hx : mainTerm (fun t => nu ζ a t.val) x ≠ 0) :
    Ranked (d+1) (cost (active ζ a)) (active ζ a) x := by
  obtain ⟨σ, _, hσ⟩ := exists_ne_zero_of_sum_ne_zero hx
  exact ranked_of_active_order H hk (active_of_prod hσ)

/-- At minimum cover size at least one path product is nonzero, and the
uniqueness of the active ordering precludes cancellation. -/
theorem mainTerm_nonzero (ho : Odd w) (hζ : IsPrimitiveRoot ζ w)
    (H : Full (active ζ a)) (hk : cost (active ζ a) 1 = d+1) :
    ∃ x : Fin d → Fin w, mainTerm (fun t => nu ζ a t.val) x ≠ 0 := by
  obtain ⟨b, hb, hs⟩ := active_path ho hζ H hk
  obtain ⟨x, hx⟩ := exists_inc b hs
  have ha (i) : inc 1 x i ∈ active ζ a := (hx i).symm ▸ hb i
  refine ⟨x, ?_⟩
  rw [mainTerm, sum_eq_single_of_mem 1 (mem_univ _)]
  · exact prod_ne_zero_iff.mpr fun i _ => (mem_filter.mp (ha i)).2
  · intro τ _ hτ
    by_contra hn
    exact hτ (active_order_unique H hk (active_of_prod hn) ha)

end VT.Uniform

#print axioms VT.Uniform.active_order_unique
#print axioms VT.Uniform.mainTerm_ranked
#print axioms VT.Uniform.mainTerm_nonzero

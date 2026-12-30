import VTGapDefs

/-!
# Intersections of binary lines with the ranked paths

On a line moving a nonempty set S of vertices by a common increment, every
stationary vertex retains its rank. The moving ranks occupy the complementary
positions. Any two moving vertices keep their distance. In particular two
vertices realizing the minimum and maximum moving rank at one point of the
line still realize the two extremes at every ranked point of the line.

The vertex with the least moving rank follows either 0 or a stationary
vertex. Its incoming increment lies in the prescribed active set A. For each
of the two possible vertices this gives an injection into A.
-/

noncomputable section
namespace VT.Uniform
open Finset

variable {w k : ℕ} [NeZero w] {I : Type*}

/-- The rank and active-increment properties of the internal vertices of
a shortest path from 0 to 1 with k edges. -/
structure Ranked (k : ℕ) (D : Fin w → ℕ) (A : Finset (Fin w)) (y : I → Fin w) : Prop where
  bounds : ∀ i, 1 ≤ D (y i) ∧ D (y i) < k
  inj : Function.Injective (fun i => D (y i))
  dist : ∀ i l, D (y i - y l) = Nat.dist (D (y i)) (D (y l))
  first : ∀ i, D (y i) = 1 → y i ∈ A
  step : ∀ i l, D (y i) = D (y l) + 1 → y i - y l ∈ A

variable [Fintype I]

omit [NeZero w] in
theorem Ranked.exists_rank {D : Fin w → ℕ} {A : Finset (Fin w)} {y : I → Fin w}
    (hy : Ranked k D A y) (hI : Fintype.card I = k - 1) {r : ℕ} (hr : 1 ≤ r ∧ r < k) :
    ∃ i, D (y i) = r := by
  have he : univ.image (fun i => D (y i)) = Ico 1 k := by
    apply eq_of_subset_of_card_le
    · intro t ht
      obtain ⟨i, _, rfl⟩ := mem_image.mp ht
      exact mem_Ico.mpr (hy.bounds i)
    · rw [Nat.card_Ico, card_image_of_injective _ hy.inj, card_univ, hI]
  have hm : r ∈ univ.image (fun i => D (y i)) := he.symm ▸ mem_Ico.mpr hr
  obtain ⟨i, _, hi⟩ := mem_image.mp hm
  exact ⟨i, hi⟩

variable [DecidableEq I]

/-- Point of the binary-direction line with base x and moving set S. -/
def linePoint (S : Finset I) (x : I → Fin w) (h : Fin w) (i : I) : Fin w :=
  x i + (if i ∈ S then h else 0)

private theorem moving_rank {S : Finset I} {x : I → Fin w} {D : Fin w → ℕ}
    {A : Finset (Fin w)} {h₀ h : Fin w}
    (hI : Fintype.card I = k - 1)
    (hy₀ : Ranked k D A (linePoint S x h₀))
    (hy : Ranked k D A (linePoint S x h))
    {i : I} (hi : i ∈ S) :
    ∃ l ∈ S, D (linePoint S x h₀ l) = D (linePoint S x h i) := by
  obtain ⟨l, hl⟩ := hy₀.exists_rank hI (hy.bounds i)
  refine ⟨l, ?_, hl⟩
  by_contra hl'
  have hli : l = i := hy.inj (by simpa only [linePoint, if_neg hl'] using hl)
  exact hl' (hli.symm ▸ hi)

omit [Fintype I] [DecidableEq I] [NeZero w] in
private theorem extreme_rank {a b u v : ℕ} (ha : u ≤ a ∧ a ≤ v) (hb : u ≤ b ∧ b ≤ v)
    (hd : Nat.dist a b = Nat.dist u v) : a = u ∨ b = u := by
  unfold Nat.dist at hd
  omega

private theorem first_moving {S : Finset I} {x : I → Fin w} {D : Fin w → ℕ}
    {A : Finset (Fin w)} {h₀ h : Fin w} {u v : I}
    (hI : Fintype.card I = k - 1)
    (hy₀ : Ranked k D A (linePoint S x h₀))
    (hy : Ranked k D A (linePoint S x h))
    (hu : u ∈ S) (hv : v ∈ S)
    (hmin : ∀ l ∈ S, D (linePoint S x h₀ u) ≤ D (linePoint S x h₀ l))
    (hmax : ∀ l ∈ S, D (linePoint S x h₀ l) ≤ D (linePoint S x h₀ v)) :
    D (linePoint S x h u) = D (linePoint S x h₀ u) ∨
    D (linePoint S x h v) = D (linePoint S x h₀ u) := by
  have hb (i : I) (hi : i ∈ S) :
      D (linePoint S x h₀ u) ≤ D (linePoint S x h i) ∧
      D (linePoint S x h i) ≤ D (linePoint S x h₀ v) := by
    obtain ⟨l, hl, he⟩ := moving_rank hI hy₀ hy hi
    rw [← he]
    exact ⟨hmin l hl, hmax l hl⟩
  apply extreme_rank (hb u hu) (hb v hv)
  rw [← hy.dist u v, ← hy₀.dist u v]
  simp only [linePoint, if_pos hu, if_pos hv, add_sub_add_right_eq_sub]

private theorem moving_predecessor {S : Finset I} {x : I → Fin w} {D : Fin w → ℕ}
    {A : Finset (Fin w)} {h₀ : Fin w} {u : I}
    (hI : Fintype.card I = k - 1)
    (hy₀ : Ranked k D A (linePoint S x h₀))
    (hmin : ∀ l ∈ S, D (linePoint S x h₀ u) ≤ D (linePoint S x h₀ l)) :
    ∃ c : Fin w, ∀ h : Fin w, Ranked k D A (linePoint S x h) →
      ∀ i ∈ S, D (linePoint S x h i) = D (linePoint S x h₀ u) → x i + h - c ∈ A := by
  obtain ⟨hpos, hlt⟩ := hy₀.bounds u
  by_cases hr : D (linePoint S x h₀ u) = 1
  · refine ⟨0, ?_⟩
    intro h hy i hi he
    simpa only [sub_zero, linePoint, if_pos hi] using hy.first i (he.trans hr)
  obtain ⟨l, hl⟩ := hy₀.exists_rank hI (r := D (linePoint S x h₀ u) - 1)
      (by constructor <;> omega)
  have hn : l ∉ S := by
    intro hl'
    have := hmin l hl'
    omega
  refine ⟨x l, ?_⟩
  intro h hy i hi he
  have hs : linePoint S x h l = linePoint S x h₀ l := by simp [linePoint, hn]
  have he' : D (linePoint S x h i) = D (linePoint S x h l) + 1 := by
    rw [hs, hl]
    omega
  simpa only [linePoint, if_pos hi, if_neg hn, add_zero] using hy.step i l he'

omit [Fintype I] [DecidableEq I] in
private theorem incoming_count (A good : Finset (Fin w)) (z c : Fin w) :
    (good.filter (fun h => z + h - c ∈ A)).card ≤ A.card := by
  apply card_le_card_of_injOn (fun h => z + h - c)
  · exact fun _ hh => (mem_filter.mp hh).2
  · intro a _ b _ he
    exact add_left_cancel (sub_left_inj.mp he)

/-- Every line in a nonzero binary direction meets a set of ranked paths
in at most twice as many points as there are active increments. -/
theorem binary_line_bound (_hk : 2 ≤ k) (hI : Fintype.card I = k - 1)
    (D : Fin w → ℕ) (A : Finset (Fin w)) (S : Finset I) (hn : S.Nonempty)
    (x : I → Fin w) (good : Finset (Fin w))
    (hg : ∀ h ∈ good, Ranked k D A (linePoint S x h)) :
    good.card ≤ 2 * A.card := by
  rcases good.eq_empty_or_nonempty with he | ⟨h₀, hh₀⟩
  · simp [he]
  have hy₀ := hg h₀ hh₀
  obtain ⟨u, hu, hmin⟩ := S.exists_min_image (fun l => D (linePoint S x h₀ l)) hn
  obtain ⟨v, hv, hmax⟩ := S.exists_max_image (fun l => D (linePoint S x h₀ l)) hn
  obtain ⟨c, hc⟩ := moving_predecessor hI hy₀ hmin
  let T := fun i => good.filter (fun h => x i + h - c ∈ A)
  have hcover : good ⊆ T u ∪ T v := by
    intro h hh
    have hy := hg h hh
    rcases first_moving hI hy₀ hy hu hv hmin hmax with e | e
    · exact mem_union_left _ (mem_filter.mpr ⟨hh, hc h hy u hu e⟩)
    · exact mem_union_right _ (mem_filter.mpr ⟨hh, hc h hy v hv e⟩)
  calc
    good.card ≤ (T u ∪ T v).card := card_le_card hcover
    _ ≤ (T u).card + (T v).card := card_union_le _ _
    _ ≤ A.card + A.card := Nat.add_le_add (incoming_count A good (x u) c)
      (incoming_count A good (x v) c)
    _ = 2 * A.card := (two_mul _).symm

end VT.Uniform

#print axioms VT.Uniform.binary_line_bound

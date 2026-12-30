import Fixed54

/-! Only inputs through weight 4 (from the chosen end) have to be enumerated.
Any additive lower price for the next layer, including the integer equal-share
price used by the verifier, is a valid certificate. -/
namespace VT.Finish589
open Del Finset Normal13 Tiles Span Rounded
set_option maxHeartbeats 4000000
set_option maxRecDepth 8192

def shallow (h : Bool) (x : Word) := if h then 9 ≤ wt x else wt x ≤ 4
instance (h : Bool) (x : Word) : Decidable (shallow h x) := by unfold shallow; infer_instance
def front (C : Finset Word) (h : Bool) := C.filter (shallow h)
def rest (W : Finset Word) (h : Bool) := holes W h \ inside W h

theorem shallow_of {h : Bool} {x y : Word} (a : y ∈ ball x) (b : innerRow h y) :
    shallow h x := by
  have t := Rise.wt_ball a
  cases h <;> simp [innerRow,shallow] at * <;> omega

theorem front_inside (E : Finset Word) (h : Bool) :
    inside (front E h) h = inside E h := by
  ext y
  by_cases hy : innerRow h y
  · have eq : y ∈ (front E h).biUnion ball ↔ y ∈ E.biUnion ball := by
      simp only [mem_biUnion,front,mem_filter]
      exact ⟨fun ⟨x,hx,t⟩ => ⟨x,hx.1,t⟩,fun ⟨x,hx,t⟩ => ⟨x,⟨hx,shallow_of t hy⟩,t⟩⟩
    simp only [inside,mem_filter,missing,mem_sdiff,eq]
  simp [inside,hy]

theorem subrows (E : Finset Word) (h : Bool) : inside E h ⊆ holes E h := by
  intro y hy
  obtain ⟨m,i⟩ := mem_filter.mp hy
  apply mem_filter.mpr
  refine ⟨m,?_⟩
  cases h <;> simp [innerRow,edgeRow] at i ⊢ <;> omega

def cost0 (W : Finset Word) (h : Bool) :=
  (∑ x ∈ W, Low.fee x) + (∑ y ∈ inside W h, SpanLow.price y) +
  ∑ i ∈ indices 982 (if h then Low.right else Low.left),
    (Low.rows i).factor * part W (inside W h) (Low.rows i)

def rowCost (p : Word → ℕ) (y x : Word) := if y ∈ ball x then p y else 0
structure Price (W : Finset Word) (h : Bool) (p : Word → ℕ) : Prop where
  unused : ∀ y ∈ rest W h, p y ≤ SpanLow.price y
  input : ∀ x ∈ words Bool 13, endInput h x → ¬ shallow h x →
    Disjoint (ball x) (W.biUnion ball) →
    (∑ y ∈ rest W h, rowCost p y x) ≤ Low.fee x

theorem charge {E : Finset Word} {h : Bool} (t : Ticket E h) (p : Word → ℕ)
    (v : Price (front E h) h p) :
    (∑ y ∈ rest (front E h) h, p y) ≤
    (∑ y ∈ holes E h \ inside E h, SpanLow.price y) + ∑ x ∈ E \ front E h, Low.fee x := by
  let W := front E h
  let R := rest W h
  let X := E \ W
  let Y := holes E h \ inside E h
  have hW : W ⊆ E := filter_subset _ _
  have line : ∀ y ∈ R, p y ≤ (if y ∈ Y then SpanLow.price y else 0) +
      ∑ x ∈ X, rowCost p y x := by
    intro y hy
    obtain ⟨hr,notin⟩ := mem_sdiff.mp hy
    obtain ⟨m,u⟩ := mem_filter.mp hr
    obtain ⟨l,f⟩ := mem_sdiff.mp m
    by_cases z : y ∈ E.biUnion ball
    · obtain ⟨x,hx,k⟩ := mem_biUnion.mp z
      have hx' : x ∈ X := mem_sdiff.mpr ⟨hx,fun b => f (mem_biUnion.mpr ⟨x,b,k⟩)⟩
      have a := single_le_sum (s:=X) (f:=rowCost p y) (fun _ _ => Nat.zero_le _) hx'
      simp [rowCost,k] at a
      exact a.trans (Nat.le_add_left _ _)
    · have out : y ∈ Y := mem_sdiff.mpr ⟨mem_filter.mpr ⟨mem_sdiff.mpr ⟨l,z⟩,u⟩,
        fun k => notin (by rw [front_inside]; exact k)⟩
      rw [if_pos out]
      exact (v.unused y hy).trans (Nat.le_add_right _ _)
  have coin : (∑ y ∈ R, if y ∈ Y then SpanLow.price y else 0) ≤ ∑ y ∈ Y, SpanLow.price y := by
    rw [← sum_filter]
    exact sum_le_sum_of_subset fun _ h => (mem_filter.mp h).2
  have col : ∀ x ∈ X, (∑ y ∈ R, rowCost p y x) ≤ Low.fee x := by
    intro x hx
    obtain ⟨i,o⟩ := mem_sdiff.mp hx
    refine v.input x (t.length i) (t.region x i) (fun g => o (mem_filter.mpr ⟨i,g⟩)) ?_
    apply disjoint_left.mpr
    intro y yx yw
    obtain ⟨z,hz,k⟩ := mem_biUnion.mp yw
    exact o ((t.good x i z (hW hz) y yx k).symm ▸ hz)
  have a := sum_le_sum line
  rw [sum_add_distrib,sum_comm (s:=R) (t:=X)] at a
  exact a.trans (Nat.add_le_add coin (sum_le_sum col))

theorem next_layer {E : Finset Word} {h : Bool} (t : Ticket E h) (p : Word → ℕ)
    (v : Price (front E h) h p) :
    cost0 (front E h) h + (∑ y ∈ rest (front E h) h, p y) ≤ 144462660 := by
  apply le_trans _ t.budget
  have sub : front E h ⊆ E := filter_subset _ _
  have inc := subrows E h
  let I := indices 982 (if h then Low.right else Low.left)
  have e : (∑ i ∈ I, (Low.rows i).factor * part (front E h) (inside E h) (Low.rows i)) ≤
      ∑ i ∈ I, (Low.rows i).factor * part E (holes E h) (Low.rows i) := by
    refine sum_le_sum fun i _ => Nat.mul_le_mul_left _ (Nat.div_le_div_right (Nat.add_le_add ?_ ?_))
    · exact sum_le_sum_of_subset inc
    · exact sum_le_sum_of_subset sub
  have f := sum_sdiff sub (f:=Low.fee)
  have b := sum_sdiff inc (f:=SpanLow.price)
  have c := charge t p v
  unfold cost0 partialCost
  simp only [front_inside,Low.d,Nat.sub_zero]
  unfold I at e
  omega

structure Prefix (W : Finset Word) (h : Bool) : Prop where
  length : W ⊆ words Bool 13
  good : Correct W
  region : ∀ x ∈ W, shallow h x
  normalized : ∀ x ∈ W, wt x ≠ 1 ∧ wt x ≠ 12 ∧ bits x ∉ forbidden
  boundary : ∀ y : Word, y.length = 12 → bits y ∈ protectedLabels → innerRow h y → Seen W y
  exchange : RestrictedNet W h
  /-- Stronger root tests can use exact compatibility in the next layer.
  This condition is retained even when the additive price alone is weak. -/
  extendible : ∃ X ⊆ words Bool 13, (∀ x ∈ X, endInput h x ∧ ¬ shallow h x) ∧
    Correct (W ∪ X) ∧ partialCost (W ∪ X) h ≤ 144462660
  budget : ∀ p : Word → ℕ, Price W h p → cost0 W h + (∑ y ∈ rest W h, p y) ≤ 144462660

theorem project {E : Finset Word} {h : Bool} (t : Ticket E h) : Prefix (front E h) h := by
  have sub : front E h ⊆ E := filter_subset _ _
  have extn : ∃ X ⊆ words Bool 13, (∀ x ∈ X, endInput h x ∧ ¬ shallow h x) ∧
      Correct (front E h ∪ X) ∧ partialCost (front E h ∪ X) h ≤ 144462660 := by
    refine ⟨E \ front E h,sdiff_subset.trans t.length,?_,?_⟩
    · intro x hx
      obtain ⟨i,o⟩ := mem_sdiff.mp hx
      exact ⟨t.region x i,fun a => o (mem_filter.mpr ⟨i,a⟩)⟩
    · rw [union_sdiff_of_subset sub]
      exact ⟨t.good,t.budget⟩
  refine ⟨sub.trans t.length,fun x hx y hy => t.good x (sub hx) y (sub hy),
    fun _ hx => (mem_filter.mp hx).2,fun x hx => t.normalized x (sub hx),?_,?_,extn,next_layer t⟩
  · intro y l a hy
    have e : edgeRow h y := by cases h <;> simp [innerRow,edgeRow] at hy ⊢ <;> omega
    obtain ⟨x,hx,w⟩ := t.boundary y l a e
    exact ⟨x,mem_filter.mpr ⟨hx,shallow_of w hy⟩,w⟩
  intro U ul ends cor dis safe gain
  have away : Disjoint U E := by
    apply disjoint_left.mpr
    intro x hx hc
    have w := ends x hx
    have e : shallow h x := by cases h <;> simp [shallow] at * <;> omega
    exact disjoint_left.mp dis hx (mem_filter.mpr ⟨hc,e⟩)
  have eq : blockers (front E h) U = blockers E U := by
    ext x
    rw [mem_blockers,mem_blockers]
    constructor
    · exact fun ⟨hx,t⟩ => ⟨sub hx,t⟩
    rintro ⟨hx,z,hz,y,yz,yx⟩
    have w := ends z hz
    have f := Rise.wt_ball yz
    have v := Rise.wt_ball yx
    have e : shallow h x := by cases h <;> simp [shallow] at w ⊢ <;> omega
    exact ⟨mem_filter.mpr ⟨hx,e⟩,z,hz,y,yz,yx⟩
  rw [eq] at safe gain ⊢
  exact t.exchange U ul ends cor away safe gain

/-- One external finite classification, independent of the number of unused rows. -/
theorem bound_of_prefix
    (search : ∀ (h : Bool) (W : Finset Word), Prefix W h → Fixed54.common h ⊆ W)
    {C : Finset Word} (L : C ⊆ words Bool 13) (H : Correct C) : C.card ≤ 588 :=
  Fixed54.reduced (fun h _ t => (search h _ (project t)).trans (filter_subset _ _)) L H

#print axioms charge
#print axioms next_layer
#print axioms project
#print axioms bound_of_prefix
end VT.Finish589

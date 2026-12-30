import RampNet
import SpanAttach
import RigidBudget

/-! Reduction to one end for length 13. This module does not import search
logs as axioms. Local emptiness and the small-hole bound remain explicit. -/
namespace VT.Finish589
open Del Finset Normal13 Tiles Span Rounded
set_option maxHeartbeats 4000000
set_option maxRecDepth 8192

def endInput (h : Bool) (x : Word) := if h then 8 ≤ wt x else wt x ≤ 5
def edgeRow (h : Bool) (y : Word) := if h then 8 ≤ wt y else wt y ≤ 4
def innerRow (h : Bool) (y : Word) := if h then 9 ≤ wt y else wt y ≤ 3
instance (h : Bool) (x : Word) : Decidable (endInput h x) := by unfold endInput; infer_instance
instance (h : Bool) (x : Word) : Decidable (edgeRow h x) := by unfold edgeRow; infer_instance
instance (h : Bool) (x : Word) : Decidable (innerRow h x) := by unfold innerRow; infer_instance

def side (C : Finset Word) (h : Bool) := C.filter (endInput h)
def holes (C : Finset Word) (h : Bool) := (missing 12 C).filter (edgeRow h)
def inside (C : Finset Word) (h : Bool) := (missing 12 C).filter (innerRow h)

theorem kept {h : Bool} {x y : Word} (a : y ∈ ball x) (b : edgeRow h y) :
    endInput h x := by
  have t := Rise.wt_ball a
  cases h <;> simp [edgeRow,endInput] at * <;> omega

theorem side_seen {C : Finset Word} {h : Bool} {y : Word} (hy : edgeRow h y) :
    y ∈ (side C h).biUnion ball ↔ y ∈ C.biUnion ball := by
  simp only [mem_biUnion,side,mem_filter]
  exact ⟨fun ⟨x,hx,t⟩ => ⟨x,hx.1,t⟩,fun ⟨x,hx,t⟩ => ⟨x,⟨hx,kept t hy⟩,t⟩⟩

theorem keep_rows (C : Finset Word) (h : Bool) :
    holes (side C h) h = holes C h ∧ inside (side C h) h = inside C h := by
  constructor
  · ext y
    by_cases hy : edgeRow h y
    · simp only [holes,mem_filter,missing,mem_sdiff,side_seen hy]
    simp [holes,hy]
  · ext y
    by_cases hy : innerRow h y
    · have e : edgeRow h y := by
        cases h <;> simp [innerRow,edgeRow] at hy ⊢ <;> omega
      simp only [inside,mem_filter,missing,mem_sdiff,side_seen e]
    simp [inside,hy]

def part (E U : Finset Word) (r : Row) :=
  ((∑ y ∈ U, r.f y) + ∑ x ∈ E, pay r.f x % r.divisor) / r.divisor

def partialCost (E : Finset Word) (h : Bool) :=
  (∑ x ∈ E, Low.fee x) + (∑ y ∈ holes E h, (SpanLow.price y - Low.d y)) +
  ∑ i ∈ indices 982 (if h then Low.right else Low.left),
    (Low.rows i).factor * part E (holes E h) (Low.rows i)

theorem cost_le (C : Finset Word) (h : Bool) :
    partialCost (side C h) h ≤ Low.cost C h := by
  unfold partialCost
  rw [(keep_rows C h).1]
  unfold Low.cost wing
  refine Nat.add_le_add le_rfl (sum_le_sum ?_)
  intro i _
  refine Nat.mul_le_mul_left _ (Nat.div_le_div_right (Nat.add_le_add ?_ ?_))
  · exact sum_le_sum_of_subset (filter_subset _ _)
  · exact sum_le_sum_of_subset (filter_subset _ _)

def RestrictedNet (E : Finset Word) (h : Bool) : Prop :=
  ∀ U ⊆ ends13, (∀ x ∈ U, if h then wt x = 11 else wt x = 2) →
    Correct U → Disjoint U E → Disjoint (blockers E U ∩ ends13) template →
    (blockers E U ∩ ends13).card < U.card →
    U.card - (blockers E U ∩ ends13).card < (blockers E U \ ends13).card

theorem keep_exchange {C : Finset Word} (ok : NetExpansion C) (h : Bool) :
    RestrictedNet (side C h) h := by
  intro U ul ends cor dis safe gain
  have away : Disjoint U C := by
    apply disjoint_left.mpr
    intro x hx hc
    have w := ends x hx
    have e : endInput h x := by cases h <;> simp [endInput] at * <;> omega
    exact disjoint_left.mp dis hx (mem_filter.mpr ⟨hc,e⟩)
  have eq : blockers (side C h) U = blockers C U := by
    ext x
    rw [mem_blockers,mem_blockers]
    constructor
    · exact fun ⟨hx,t⟩ => ⟨(mem_filter.mp hx).1,t⟩
    rintro ⟨hx,z,hz,y,yz,yx⟩
    have w := ends z hz
    have f := Rise.wt_ball yz
    have v := Rise.wt_ball yx
    have e : endInput h x := by
      cases h <;> simp [endInput] at w ⊢ <;> omega
    exact ⟨mem_filter.mpr ⟨hx,e⟩,z,hz,y,yz,yx⟩
  rw [eq] at safe gain ⊢
  exact (ok U ul cor away safe gain).2

structure Ticket (E : Finset Word) (h : Bool) : Prop where
  length : E ⊆ words Bool 13
  good : Correct E
  region : ∀ x ∈ E, endInput h x
  normalized : ∀ x ∈ E, wt x ≠ 1 ∧ wt x ≠ 12 ∧ bits x ∉ forbidden
  boundary : ∀ y : Word, y.length = 12 → bits y ∈ protectedLabels → edgeRow h y → Seen E y
  exchange : RestrictedNet E h
  budget : partialCost E h ≤ 144462660

theorem witness {C : Finset Word} (L : C ⊆ words Bool 13) (H : Correct C) (big : 589 ≤ C.card) :
    ∃ Z ⊆ words Bool 13, Correct Z ∧ Normal Z ∧ 589 ≤ Z.card ∧
      ∃ h, Ticket (side Z h) h ∧ endHoles Z ≤ (inside (side Z h) h).card := by
  obtain ⟨Z,l,c,n,g,p,e⟩ := net13 L H
  obtain ⟨h,aff⟩ := Low.affordable l c (big.trans g)
  refine ⟨Z,l,c,n,big.trans g,h,?_,?_⟩
  · have inc : side Z h ⊆ Z := filter_subset _ _
    refine ⟨inc.trans l,fun x hx z hz => c x (inc hx) z (inc hz),
      fun _ hx => (mem_filter.mp hx).2,fun x hx => n.2 x (inc hx),?_,
      keep_exchange e h,(cost_le Z h).trans aff⟩
    intro y len lab row
    obtain ⟨z,hz,yz⟩ := p y len lab
    exact ⟨z,mem_filter.mpr ⟨hz,kept yz row⟩,yz⟩
  · rw [(keep_rows Z h).2]
    cases h <;> simp [inside,innerRow,endHoles]

/-- The only two external obligations are stated as hypotheses. -/
theorem bound_of_search
    (few : ∀ Z ⊆ words Bool 13, Correct Z → Normal Z → endHoles Z ≤ 2 → Z.card ≤ 586)
    (checked : ∀ (h : Bool) (E : Finset Word), Ticket E h → (inside E h).card < 3)
    {C : Finset Word} (L : C ⊆ words Bool 13) (H : Correct C) : C.card ≤ 588 := by
  by_contra! big
  obtain ⟨Z,l,c,n,g,h,t,k⟩ := witness L H big
  have z := checked h _ t
  have hi := few Z l c n (by omega)
  omega
#print axioms cost_le
#print axioms keep_exchange
#print axioms witness
#print axioms bound_of_search
end VT.Finish589

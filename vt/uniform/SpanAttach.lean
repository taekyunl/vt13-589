import SpanLowBound
import SpanTailBound
import SpanHolesBound
import SpanSplit

namespace VT.Span
open Del Finset
set_option maxHeartbeats 100000000
set_option maxRecDepth 65536
set_option linter.style.longLine false

def tip (y : Word) := wt y ≤ 3 ∨ 9 ≤ wt y
instance (y : Word) : Decidable (tip y) := by unfold tip; infer_instance

def indices (k mask : ℕ) : Finset ℕ := (range k).filter fun i => mask.testBit i = true
theorem contained (k s t : ℕ) : indices k s ∪ indices k t ⊆ range k :=
  union_subset (filter_subset _ _) (filter_subset _ _)

theorem apart (k s t : ℕ) (ok : s &&& t = 0) : Disjoint (indices k s) (indices k t) := by
  intro u hu hv i hi
  have h : (s &&& t).testBit i = true := by
    rw [Nat.testBit_and,Bool.and_eq_true]
    exact ⟨(mem_filter.mp (hu hi)).2,(mem_filter.mp (hv hi)).2⟩
  simp [ok] at h

theorem backed (p d : Word → ℕ) (q : cube 12 (fun y => d y - p y) = 0) (C : Finset Word) :
    ∀ y ∈ missing 12 C, d y ≤ p y := by
  intro y hy
  rw [cube_eq] at q
  exact Nat.sub_eq_zero_iff_le.mp (Nat.eq_zero_of_le_zero ((single_le_sum
    (f := fun x => d x - p x) (fun _ _ => Nat.zero_le _) (mem_sdiff.mp hy).1).trans q.le))

namespace Low
open VT.SpanLow
def left := 0x3333c0c0033cc3000303333333333803000000c13cccc0000030003000030000000033030033333ccc0c0000cc00000000c0000000c0000c13330000000000033000033333300030300333333333c0000000030000303300033300000300303330333330000303303333333303333003033303333333333333333
def right := 0xcccc30300cc33c000c0cccccccccc400c0000302c333300000c000c0000c00000000cc0c00ccccc3330300003300000003000000030000302ccc00000000000cc0000cccccc000c0c00ccccccccc300000000c0000c0cc000ccc00000c00c0ccc0ccccc0000c0cc0cccccccc0cccc00c0ccc0cccccccccccccccc
def d (_y : Word) : ℕ := 0
def rows := Fan13.Support.getRow (Light.get qt)
def fee := extra price (Light.get qt) 982 coupon (Light.get ct) 200 tags 100000000
def cost (C : Finset Word) (h : Bool) :=
  wing C (fun y => price y - d y) fee rows (indices 982 (if h then right else left)) h

theorem enough : cube 12 (fun y => d y - price y) = 0 := by decide +kernel
theorem both {C : Finset Word} (L : C ⊆ words Bool 13) (H : Correct C) {u : ℕ}
    (h : ∀ hi, u < cost C hi) :
    C.card * 100000000 + (∑ y ∈ missing 12 C, d y) + 2 * (u + 1) ≤ 59188925320 :=
  joint price d fee 982 rows (apart _ left right (by decide +kernel)) (contained _ _ _)
    (backed price d enough C) (estimate L H) (h false) (h true)

theorem affordable {C : Finset Word} (L : C ⊆ words Bool 13) (H : Correct C)
    (big : 589 ≤ C.card) : ∃ hi, cost C hi ≤ 144462660 := by
  by_contra! bad
  have := both L H bad
  omega
end Low
#print axioms VT.Span.Low.affordable
namespace Tail
open VT.SpanTail
def left := 0xcc0ccf300ccf00000ccccccce00c3000033733303000f0000c00c00000000000cc0c00d333cccc00c0000cc0000000c00000000c0001333c0000000000030004c0ccccc000c0cc0c0ccccccf0000000c0000c0cc00ccc00000c00cc0ccc0ccc000c0cc0ccccc0cccccccc000cccc0cccd333333
def right := 0x3303330cc3330c0003333333310030c000cc8cccc0c030c0030030000000000033030032ccc3333003000033000000300000000300002ccc300000000000c000b033333000303303033333330c000003000030330033300000300330333033300030330333330333333330003333033332cccccc
def d (y : Word) : ℕ := if tip y then 12200000 else 0
def rows := Fan13.Support.getRow (Light.get qt)
def fee := extra price (Light.get qt) 926 coupon (Light.get ct) 224 tags 100000000
def cost (C : Finset Word) (h : Bool) :=
  wing C (fun y => price y - d y) fee rows (indices 926 (if h then right else left)) h

theorem enough : cube 12 (fun y => d y - price y) = 0 := by decide +kernel
theorem both {C : Finset Word} (L : C ⊆ words Bool 13) (H : Correct C) {u : ℕ}
    (h : ∀ hi, u < cost C hi) :
    C.card * 100000000 + (∑ y ∈ missing 12 C, d y) + 2 * (u + 1) ≤ 59233594852 :=
  joint price d fee 926 rows (apart _ left right (by decide +kernel)) (contained _ _ _)
    (backed price d enough C) (estimate L H) (h false) (h true)

theorem ceilings {C : Finset Word} (L : C ⊆ words Bool 13) (H : Correct C)
    (h : ∀ hi, 20397426 < cost C hi) :
    (587 ≤ C.card → ((missing 12 C).filter (fun y => tip y)).card ≤ 40) ∧
    (588 ≤ C.card → ((missing 12 C).filter (fun y => tip y)).card ≤ 32) ∧
    (589 ≤ C.card → ((missing 12 C).filter (fun y => tip y)).card ≤ 23) := by
  have e := both L H h
  unfold d at e
  rw [← sum_filter,sum_const,smul_eq_mul] at e
  change C.card * 100000000 + ((missing 12 C).filter (fun y => tip y)).card * 12200000 + 2 * (20397426 + 1) ≤ 59233594852 at e
  omega
end Tail
#print axioms VT.Span.Tail.ceilings
namespace Holes
open VT.SpanHoles
def left := 0x333000ccce7300cc000c000cccccccce0030000033cc003300000300303333333ccc0c000000000000cc00000c000013333000000033330000033033334f300000000c0000c0c000ccc00000c00c0ccccc0000cc0ccc0cccccd3333300003333333333333333333333
def right := 0xccc0333318cc3300030003333333331000c0000cc3300cc00000c00c0ccccccc333030000000000033000003000002cccc0000000cccc00000cc0ccccb0cc00000030000303000333000003003033333000033033303333332ccccc0000cccccccccccccccccccccc
def d (_y : Word) : ℕ := 7200000
def rows := Fan13.Support.getRow (Light.get qt)
def fee := extra price (Light.get qt) 838 coupon (Light.get ct) 194 tags 100000000
def cost (C : Finset Word) (h : Bool) :=
  wing C (fun y => price y - d y) fee rows (indices 838 (if h then right else left)) h

theorem enough : cube 12 (fun y => d y - price y) = 0 := by decide +kernel
theorem both {C : Finset Word} (L : C ⊆ words Bool 13) (H : Correct C) {u : ℕ}
    (h : ∀ hi, u < cost C hi) :
    C.card * 100000000 + (∑ y ∈ missing 12 C, d y) + 2 * (u + 1) ≤ 59263771460 :=
  joint price d fee 838 rows (apart _ left right (by decide +kernel)) (contained _ _ _)
    (backed price d enough C) (estimate L H) (h false) (h true)

theorem ceilings {C : Finset Word} (L : C ⊆ words Bool 13) (H : Correct C)
    (h : ∀ hi, 52285730 < cost C hi) :
    (587 ≤ C.card → (missing 12 C).card ≤ 63) ∧
    (588 ≤ C.card → (missing 12 C).card ≤ 49) ∧
    (589 ≤ C.card → (missing 12 C).card ≤ 35) := by
  have e := both L H h
  unfold d at e
  rw [sum_const,smul_eq_mul] at e
  change C.card * 100000000 + (missing 12 C).card * 7200000 + 2 * (52285730 + 1) ≤ 59263771460 at e
  omega
end Holes
#print axioms VT.Span.Holes.ceilings
end VT.Span

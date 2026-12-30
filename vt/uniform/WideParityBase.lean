import VTBase
import WideParityAlg

/-! Binary deletion on functions on all words, with values in the two-element field. -/
namespace VT.WideParity
open Del Finset
abbrev K := ZMod 2
abbrev V := Word → K
abbrev E := Module.End K V

def U : E where
  toFun f x := ∑ y ∈ ball x, f y
  map_add' f g := by ext x; simp [sum_add_distrib]
  map_smul' a f := by ext x; simp [mul_sum]

def pref (b : Bool) (f : V) : V
  | [] => 0
  | c::x => if c = b then f x else 0

def L (b : Bool) : E where
  toFun := pref b
  map_add' f g := by
    ext x
    cases x with
    | nil => simp [pref]
    | cons c v => by_cases h : c = b <;> simp [h,pref]
  map_smul' a f := by
    ext x
    cases x with
    | nil => simp [pref]
    | cons c v => by_cases h : c = b <;> simp [h,pref]

def A := L false
def B := L true
def P := A + B
def T := U + B

theorem twoK (a : K) : a + a = 0 := by
  have h : (2 : K) = 0 := by decide
  rw [← two_mul,h,zero_mul]

theorem twoE (a : E) : a + a = 0 := by
  ext f x
  exact twoK _

@[simp] lemma U_apply (f : V) (x : Word) : U f x = ∑ y ∈ ball x, f y := rfl
@[simp] lemma L_nil (b : Bool) (f : V) : L b f [] = 0 := rfl
@[simp] lemma L_cons (b c : Bool) (f : V) (x : Word) :
    L b f (c::x) = if c = b then f x else 0 := rfl

lemma U_cons (f : V) (c : Bool) (x : Word) :
    U f (c::x) = (if x.head? = some c then 0 else f x) +
      ∑ y ∈ ball x, f (c::y) := by
  rw [U_apply,ball]
  have hinj : Function.Injective (List.cons c) := fun _ _ h => (List.cons.inj h).2
  split
  · rw [zero_add, sum_image hinj.injOn]
  · rename_i h
    have hn : x ∉ (ball x).image (List.cons c) := by
      intro he
      obtain ⟨y,_,hxy⟩ := mem_image.mp he
      apply h
      rw [← hxy]
      rfl
    rw [sum_insert hn, sum_image hinj.injOn]

lemma U_L (b : Bool) : U * L b = L b * U + L (!b) * L b := by
  ext f x
  cases x with
  | nil => simp
  | cons c x =>
    simp only [Module.End.mul_apply, LinearMap.add_apply, Pi.add_apply, U_cons, L_cons]
    cases b <;> cases c <;> cases x with
    | nil => simp
    | cons d x => cases d <;> simp

lemma T_A : T * A = A * T + A * B := by
  unfold T A B
  rw [add_mul, U_L, mul_add]
  simp only [Bool.not_false]
  rw [add_assoc, twoE, add_zero, add_assoc, twoE, add_zero]

lemma T_B : T * B = B * T + A * B := by
  unfold T A B
  rw [add_mul,U_L,mul_add]
  simp only [Bool.not_true]
  abel

lemma T_P : T * P = P * T := by
  unfold P
  rw [mul_add,T_A,T_B,add_mul]
  calc
    _ = A*T+B*T+(A*B+A*B) := by abel
    _ = _ := by rw [twoE,add_zero]

lemma power_rules (j : ℕ) :
    let r := 2^j
    let W := P^(r-1)
    (T^r * A = A * T^r + A * W * B) ∧
    (T^r * B = B * T^r + A * W * B) ∧
    (U^r = T^r + W * B) := by
  have h := dyadic_op A B T twoE T_P T_A T_B j
  have ht : T + B = U := by unfold T; rw [add_assoc,twoE,add_zero]
  rw [ht] at h
  exact h

def emptyWord : V := fun x => if x = [] then 1 else 0

lemma T_empty : T emptyWord = A emptyWord := by
  ext x
  cases x with
  | nil => simp [T,A,B]
  | cons c x =>
    simp only [T,A,B,LinearMap.add_apply, Pi.add_apply, U_cons,L_cons]
    have hh : ∑ y ∈ ball x, emptyWord (c::y) = 0 := by simp [emptyWord]
    rw [hh]
    cases c <;> cases x <;> simp [emptyWord]
    exact twoK _

end VT.WideParity

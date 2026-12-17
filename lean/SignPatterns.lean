import Std

/-!
The discrete counting step of Theorem 1, section 10.

Let R consist of the visible edges with nonzero inner product. On each such
edge, vertex signs change the sign of the entry by their product. In Boolean
notation, false represents +1, true represents -1, and product is XOR.

We assume path connectivity of R. The argument from local maximality to
connectivity is analytic and appears in the paper. For n = m + 1 vertices
we give an enumeration indexed by Fin (2^m), prove it has no repetitions,
and show that every sign choice appears. No Mathlib dependency.
-/

namespace SignPatterns

variable {V : Type}

/-- A finite walk along nonzero edges, starting at a fixed vertex. -/
inductive Walk (R : V → V → Prop) (root : V) : V → Prop where
  | here : Walk R root root
  | step {u v : V} : Walk R root u → R u v → Walk R root v

def pattern (R : V → V → Prop) (s : V → Bool) :
    (u v : V) → R u v → Bool :=
  fun u v _ => s u ^^ s v

private theorem propagate (a b c d : Bool)
    (h : (a ^^ b) = (c ^^ d)) : (a ^^ c) = (b ^^ d) := by
  revert h
  cases a <;> cases b <;> cases c <;> cases d <;> decide

private theorem flip (a b c : Bool) : ((a ^^ c) ^^ (b ^^ c)) = (a ^^ b) := by
  cases a <;> cases b <;> cases c <;> decide

/-- Equal edge products force the same relative sign at every vertex. -/
theorem same_iff_global_flip (R : V → V → Prop) (root : V)
    (connected : ∀ v, Walk R root v) (s t : V → Bool) :
    pattern R s = pattern R t ↔ ∃ b : Bool, ∀ v, s v = (t v ^^ b) := by
  constructor
  · intro h
    refine ⟨s root ^^ t root, ?_⟩
    intro v
    have key : (s root ^^ t root) = (s v ^^ t v) := by
      induction connected v with
      | here => rfl
      | @step u v _ huv ih =>
        exact ih.trans (propagate _ _ _ _ (congrFun (congrFun (congrFun h u) v) huv))
    rw [key]
    cases s v <;> cases t v <;> decide
  · rintro ⟨b, hb⟩
    funext u v _
    unfold pattern
    rw [hb u, hb v, flip]

/-- Enumerate m-bit strings by reading a natural number from the low bit. -/
def bits : (m : Nat) → Fin (2^m) → Fin m → Bool
  | 0, _ => Fin.elim0
  | m+1, a =>
    have ha : a.val < 2^m * 2 := by rw [← Nat.pow_succ]; exact a.isLt
    let q : Fin (2^m) := ⟨a.val / 2, by omega⟩
    Fin.cases (motive := fun _ => Bool) (decide (a.val % 2 = 1)) (bits m q)

/-- Pack the low bit of a sign vector and the code of its tail. -/
def pack : (m : Nat) → (Fin m → Bool) → Fin (2^m)
  | 0, _ => ⟨0, by decide⟩
  | m+1, f =>
    let q := pack m (fun i => f i.succ)
    ⟨2 * q.val + (f 0).toNat, by
      rw [Nat.pow_succ]
      have := (f 0).toNat_lt
      omega⟩

private theorem lowBit (n : Nat) (b : Bool) : decide ((2*n + b.toNat) % 2 = 1) = b := by
  cases b <;> simp <;> omega

theorem bits_pack (m : Nat) (f : Fin m → Bool) : bits m (pack m f) = f := by
  induction m with
  | zero => funext i; exact Fin.elim0 i
  | succ m ih =>
    funext i
    cases i using Fin.cases with
    | zero =>
      simp only [bits, pack, Fin.cases_zero]
      exact lowBit (pack m (fun j => f j.succ)).val (f 0)
    | succ i =>
      simp only [bits, pack, Fin.cases_succ]
      have h : (⟨(2 * (pack m (fun j => f j.succ)).val + (f 0).toNat) / 2,
        by have := (f 0).toNat_lt; omega⟩ : Fin (2^m)) =
        pack m (fun j => f j.succ) := by
        apply Fin.ext
        simp only
        have := (f 0).toNat_lt
        omega
      rw [h, ih]

theorem pack_bits (m : Nat) (a : Fin (2^m)) : pack m (bits m a) = a := by
  induction m with
  | zero => apply Fin.ext; simp [pack]
  | succ m ih =>
    apply Fin.ext
    simp only [bits, pack, Fin.cases_zero, Fin.cases_succ, ih]
    by_cases h : a.val % 2 = 1 <;> simp [h] <;> omega

/-- Fix the root sign to +1 to remove the global twofold ambiguity. -/
def label {m : Nat} (a : Fin (2^m)) : Fin (m+1) → Bool :=
  Fin.cases (motive := fun _ => Bool) false (bits m a)

/-- There are exactly 2^m realizable sign patterns on m+1 vertices.
The first conjunct is injectivity and the second is exhaustion. -/
theorem count_sign_patterns {m : Nat} (R : Fin (m+1) → Fin (m+1) → Prop)
    (connected : ∀ v, Walk R 0 v) :
    (∀ a b : Fin (2^m), pattern R (label a) = pattern R (label b) → a = b) ∧
    (∀ t : Fin (m+1) → Bool, ∃ a : Fin (2^m), pattern R (label a) = pattern R t) := by
  constructor
  · intro a b h
    obtain ⟨c, hc⟩ := (same_iff_global_flip R 0 connected _ _).mp h
    have hz := hc 0
    simp [label] at hz
    subst c
    have eq : bits m a = bits m b := by
      funext i
      simpa [label] using hc i.succ
    exact (pack_bits m a).symm.trans ((congrArg (pack m) eq).trans (pack_bits m b))
  · intro t
    refine ⟨pack m (fun i => t i.succ ^^ t 0), ?_⟩
    apply (same_iff_global_flip R 0 connected _ _).mpr
    refine ⟨t 0, ?_⟩
    intro v
    cases v using Fin.cases <;> simp [label, bits_pack]

#print axioms count_sign_patterns
end SignPatterns

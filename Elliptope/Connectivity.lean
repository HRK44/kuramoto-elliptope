import Elliptope.Angles
import Elliptope.Unique
import Elliptope.Variation
import SignPatterns

/-!
# Connectivity of the nonzero correlations

At a planar local maximum, give every vertex its own angular speed. If those
speeds agree on every nonzero visible inner product, the second variation is
the sum of squared speed differences over the graph. This forces all speeds
to agree and, in particular, rules out a second connected component (§10).
-/

namespace Elliptope
noncomputable section

variable {I : Type} [Fintype I] {A : I → I → ℝ} {X : I → Fin 2 → ℝ}

private def angularVelocity (a : ℝ) (x : Fin 2 → ℝ) : Fin 2 → ℝ :=
  ![-a * x 1, a * x 0]

private theorem angular_tangent (a : ℝ) (x : Fin 2 → ℝ) : angularVelocity a x ⬝ᵥ x = 0 := by
  simp [angularVelocity, dotProduct, Fin.sum_univ_two]
  ring

private theorem angular_pair (a b : ℝ) (x y : Fin 2 → ℝ)
    (hx : x ⬝ᵥ x = 1) (hy : y ⬝ᵥ y = 1) :
    (angularVelocity a x ⬝ᵥ y + x ⬝ᵥ angularVelocity b y) ^ 2 +
      2 * (x ⬝ᵥ y) * (angularVelocity a x ⬝ᵥ angularVelocity b y) -
      (x ⬝ᵥ y) ^ 2 * (angularVelocity a x ⬝ᵥ angularVelocity a x +
        angularVelocity b y ⬝ᵥ angularVelocity b y) =
      (a - b) ^ 2 * (1 - 2 * (x ⬝ᵥ y) ^ 2) := by
  have hs (r : ℝ) (u : Fin 2 → ℝ) : angularVelocity r u ⬝ᵥ angularVelocity r u =
      r ^ 2 * (u ⬝ᵥ u) := by
    simp [angularVelocity, dotProduct, Fin.sum_univ_two]
    ring
  rw [hs, hs, hx, hy, mul_one, mul_one]
  calc
    _ = (a - b) ^ 2 * ((x ⬝ᵥ x) * (y ⬝ᵥ y) - 2 * (x ⬝ᵥ y) ^ 2) := by
      simp [angularVelocity, dotProduct, Fin.sum_univ_two]
      ring
    _ = _ := by rw [hx, hy, one_mul]

variable (hA : DenseGraph A) (hX : X ∈ Frames I (Fin 2))
  (h : IsLocalMaxOn (fun Y => value A (gramOf Y)) (Frames I (Fin 2)) X)
include hA hX h

/-- Real labels that agree at the ends of nonzero visible correlations are constant. -/
theorem nonzero_propagation (c : I → ℝ)
    (hc : ∀ i j, A i j ≠ 0 → X i ⬝ᵥ X j ≠ 0 → c i = c j) : ∀ i j, c i = c j := by
  have hs : (∑ i, ∑ j, A i j * (c i - c j) ^ 2) ≤ 0 := by
    let v := fun i => angularVelocity (c i) (X i)
    refine le_trans (le_of_eq ?_) (secondVariation (A := A) h hX v fun i => angular_tangent _ _)
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    unfold v
    rw [angular_pair _ _ _ _ (hX i) (hX j)]
    by_cases ha : A i j = 0
    · simp [ha]
    by_cases ht : X i ⬝ᵥ X j = 0
    · simp [ht]
    simp [hc i j ha ht]
  have hn (i j : I) : 0 ≤ A i j * (c i - c j) ^ 2 := mul_nonneg (hA.nn i j) (sq_nonneg _)
  have edge (i j : I) (he : A i j = 1) : c i = c j := by
    have hle := (Finset.single_le_sum (f := fun l => A i l * (c i - c l) ^ 2)
      (fun l _ => hn i l) (Finset.mem_univ j)).trans
      ((Finset.single_le_sum (f := fun k => ∑ l, A k l * (c k - c l) ^ 2)
        (fun k _ => Finset.sum_nonneg fun l _ => hn k l) (Finset.mem_univ i)).trans hs)
    rw [he, one_mul] at hle
    exact sub_eq_zero.mp (sq_eq_zero_iff.mp (le_antisymm hle (sq_nonneg _)))
  intro i j
  obtain ⟨k, hik, hjk⟩ := hA.common_neighbor i j
  exact (edge i k hik).trans (edge j k hjk).symm

/-- The nonzero-edge graph has a walk from any chosen root to every vertex. -/
theorem nonzero_walk (root v : I) :
    SignPatterns.Walk (fun i j => A i j ≠ 0 ∧ X i ⬝ᵥ X j ≠ 0) root v := by
  classical
  let R := fun i j => A i j ≠ 0 ∧ X i ⬝ᵥ X j ≠ 0
  let c := fun i => if SignPatterns.Walk R root i then (1 : ℝ) else 0
  have hc (i j : I) (ha : A i j ≠ 0) (ht : X i ⬝ᵥ X j ≠ 0) : c i = c j := by
    have he : SignPatterns.Walk R root i ↔ SignPatterns.Walk R root j := by
      constructor
      · exact fun hi => hi.step ⟨ha, ht⟩
      · exact fun hj => hj.step ⟨by rwa [hA.symm j i], by rwa [dotProduct_comm]⟩
    simp only [c, he]
  have he := nonzero_propagation hA hX h c hc root v
  have hr : SignPatterns.Walk R root root := .here
  by_contra hv
  change ¬ SignPatterns.Walk R root v at hv
  simp [c, hr, hv] at he

omit hA hX h

/-! ## Counting the visible sign switches -/

open SignPatterns

private def signOfBit (b : Bool) : ℝ := if b then -1 else 1

private theorem signOfBit_sq (b : Bool) : signOfBit b ^ 2 = 1 := by
  cases b <;> norm_num [signOfBit]

private theorem signOfBit_surj {x : ℝ} (hx : x ^ 2 = 1) : ∃ b, signOfBit b = x := by
  rcases sq_eq_one_iff.mp hx with rfl | rfl
  · exact ⟨false, rfl⟩
  · exact ⟨true, rfl⟩

private theorem signOfBit_eq (a b c d : Bool) :
    signOfBit a * signOfBit b = signOfBit c * signOfBit d ↔ (a ^^ b) = (c ^^ d) := by
  cases a <;> cases b <;> cases c <;> cases d <;> norm_num [signOfBit]

variable {m : ℕ} {C : I → I → ℝ}

private def visible (A C : I → I → ℝ) (e : I ≃ Fin (m + 1)) (i j : Fin (m + 1)) : Prop :=
  A (e.symm i) (e.symm j) ≠ 0 ∧ C (e.symm i) (e.symm j) ≠ 0

private def signs (e : I ≃ Fin (m + 1)) (t : Fin (m + 1) → Bool) (i : I) : ℝ :=
  signOfBit (t (e i))

omit [Fintype I] in
private theorem visible_walk (e : I ≃ Fin (m + 1))
    (hw : ∀ root v, Walk (fun i j => A i j ≠ 0 ∧ C i j ≠ 0) root v) (v : Fin (m + 1)) :
    Walk (visible A C e) 0 v := by
  have hw' (i : I) : Walk (visible A C e) 0 (e i) := by
    induction hw (e.symm 0) i with
    | here => rw [e.apply_symm_apply]; exact .here
    | step _ hu ih => exact ih.step (by simpa [visible] using hu)
  simpa using hw' (e.symm v)

omit [Fintype I] in
/-- Reading Boolean edge patterns and then applying the corresponding real
signs retains exactly the visible information, including edges at zero. -/
private theorem mask_eq_iff_pattern (e : I ≃ Fin (m + 1)) (s t : Fin (m + 1) → Bool) :
    mask A (switchGram (signs e s) C) = mask A (switchGram (signs e t) C) ↔
      pattern (visible A C e) s = pattern (visible A C e) t := by
  constructor
  · intro he
    funext i j hij
    have h := congrFun (congrFun he (e.symm i)) (e.symm j)
    have h' := mul_right_cancel₀ hij.2 (mul_left_cancel₀ hij.1 h)
    simpa only [signs, Equiv.apply_symm_apply, pattern] using (signOfBit_eq _ _ _ _).mp h'
  · intro he
    funext i j
    by_cases ha : A i j = 0
    · simp [mask, ha]
    by_cases hc : C i j = 0
    · simp [mask, switchGram, hc]
    have hv : visible A C e (e i) (e j) := by simp [visible, ha, hc]
    have hp := congrFun (congrFun (congrFun he (e i)) (e j)) hv
    have hs := (signOfBit_eq (s (e i)) (s (e j)) (t (e i)) (t (e j))).mpr hp
    simp only [mask, switchGram, signs, hs]

/-- A planar local maximum gives exactly `2^(n-1)` different visible sign
switches. This works for any nonempty finite vertex type. -/
theorem signed_count [Nonempty I] (hA : DenseGraph A) (hC : C ∈ Planar I)
    (h : IsLocalMaxOn (value A) (Planar I) C) :
    Nonempty (Fin (2 ^ (Fintype.card I - 1)) ≃
      {x // ∃ s : I → ℝ, (∀ i, s i ^ 2 = 1) ∧ x = mask A (switchGram s C)}) := by
  have hw (root v : I) : Walk (fun i j => A i j ≠ 0 ∧ C i j ≠ 0) root v := by
    obtain ⟨Y, hY, rfl⟩ := hC
    have hm := h.comp_continuousOn (fun Z hZ => ⟨Z, hZ, rfl⟩) gram_cont.continuousOn hY
    exact nonzero_walk hA hY hm root v
  let n := Fintype.card I - 1
  let e : I ≃ Fin (n + 1) := Fintype.equivFinOfCardEq (Nat.sub_add_cancel Fintype.card_pos).symm
  obtain ⟨hinj, hsur⟩ := count_sign_patterns _ (visible_walk e hw)
  let f : Fin (2 ^ n) → {x // ∃ s : I → ℝ, (∀ i, s i ^ 2 = 1) ∧
      x = mask A (switchGram s C)} := fun a =>
    ⟨_, signs e (label a), fun i => signOfBit_sq _, rfl⟩
  refine ⟨Equiv.ofBijective f ⟨?_, ?_⟩⟩
  · intro a b hab
    exact hinj a b ((mask_eq_iff_pattern e _ _).mp (congrArg Subtype.val hab))
  · rintro ⟨_, s, hs, rfl⟩
    choose t ht using fun i => signOfBit_surj (hs (e.symm i))
    have hst : signs e t = s := by funext i; simp [signs, ht]
    obtain ⟨a, ha⟩ := hsur t
    refine ⟨a, Subtype.ext ?_⟩
    change mask A (switchGram (signs e (label a)) C) = mask A (switchGram s C)
    rw [← hst]
    exact (mask_eq_iff_pattern e _ _).mpr ha

end
end Elliptope

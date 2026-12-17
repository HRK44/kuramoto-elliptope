import Mathlib.Data.Matrix.Mul
import Mathlib.Data.Real.Basic
import Mathlib.Data.Finset.Max
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import RankCertificates

/-!
# Single-row tests and the rank bound

In coordinates diagonalizing the second moment, the eigenvalues are `e k` and
the row Rayleigh values are `μ i`. We derive (3) and (4) of the paper from two
quadratic form inequalities, then combine them with (6) using the exact scalar
certificates for ranks three and above.
-/

namespace Elliptope

variable {I J : Type*} [Fintype I] [Fintype J]

local notation "n" => (Fintype.card I : ℝ)
local notation "r" => (Fintype.card J : ℝ)

namespace Rayleigh

private theorem trace_rows (X : I → J → ℝ) (hunit : ∀ i, X i ⬝ᵥ X i = 1)
    (w : I → ℝ) :
    (∑ k, ∑ i, w i * X i k ^ 2) = ∑ i, w i := by
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp only [← Finset.mul_sum, sq]
  change w i * (X i ⬝ᵥ X i) = w i
  rw [hunit, mul_one]

variable [DecidableEq J]

omit [Fintype J] in
private theorem col_sq (X : I → J → ℝ) (e : J → ℝ)
    (hdiag : ∀ k l, (∑ i, X i k * X i l) = if k = l then n * e k else 0)
    (k : J) : (∑ i, X i k ^ 2) = n * e k := by
  simpa only [sq, if_true] using hdiag k k

/-- Evaluate the quadratic form of the full second moment. -/
private theorem covariance (X : I → J → ℝ) (e : J → ℝ)
    (hdiag : ∀ k l, (∑ i, X i k * X i l) = if k = l then n * e k else 0)
    (y : J → ℝ) :
    (∑ i, (X i ⬝ᵥ y) ^ 2) = n * ∑ k, e k * y k ^ 2 := by
  calc
    _ = ∑ i, ∑ k, ∑ l, X i k * X i l * (y k * y l) := by
      simp only [sq, dotProduct, Finset.sum_mul_sum]
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun k _ =>
        Finset.sum_congr rfl fun l _ => ?_
      ring
    _ = ∑ k, ∑ l, (∑ i, X i k * X i l) * (y k * y l) := by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [Finset.sum_comm]
      simp only [Finset.sum_mul]
    _ = _ := by
      simp only [hdiag, ite_mul, zero_mul, Fintype.sum_ite_eq, sq, mul_assoc, Finset.mul_sum]

/-- The average of the squared inner products is the trace of the squared moment. -/
private theorem second_moment [Nonempty I] (X : I → J → ℝ) (e : J → ℝ)
    (hdiag : ∀ k l, (∑ i, X i k * X i l) = if k = l then n * e k else 0) :
    (∑ i, ∑ j, (X i ⬝ᵥ X j) ^ 2) / n ^ 2 = ∑ k, e k ^ 2 := by
  have hn : 0 < n := Nat.cast_pos.mpr Fintype.card_pos
  apply (div_eq_iff (pow_pos hn 2).ne').mpr
  rw [Finset.sum_comm]
  simp only [covariance X e hdiag, ← Finset.mul_sum]
  rw [Finset.sum_comm]
  simp only [← Finset.mul_sum, col_sq X e hdiag]
  rw [Finset.mul_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun k _ => ?_
  ring

/-- Trace the single-vector upper inequality over all basis vectors, then use
the omitted trace on one and on two directions. -/
private theorem coordinate_bounds [Nonempty I] [Nonempty J]
    (X : I → J → ℝ) (e : J → ℝ) (w : I → ℝ) (u : ℝ) (ka kb : J)
    (hunit : ∀ i, X i ⬝ᵥ X i = 1)
    (hw : ∀ i, w i ≤ 1) (hdeg : 11 / 16 * n ≤ ∑ i, w i)
    (hdiag : ∀ k l, (∑ i, X i k * X i l) = if k = l then n * e k else 0)
    (hab : ka ≠ kb)
    (hhi : ∀ y : J → ℝ, (∑ j, w j * (X j ⬝ᵥ y) ^ 2) ≤ n * u * (y ⬝ᵥ y)) :
    11 / 16 / r ≤ u ∧ e ka - 5 / 16 ≤ u ∧ e ka + e kb - 5 / 16 ≤ 2 * u := by
  have hn : 0 < n := Nat.cast_pos.mpr Fintype.card_pos
  have hr : 0 < r := Nat.cast_pos.mpr Fintype.card_pos
  let W (k : J) := ∑ j, w j * X j k ^ 2
  have hW (k : J) : W k ≤ n * u := by
    simpa only [W, dotProduct_single_one, Pi.single_eq_same, mul_one] using
      hhi (Pi.single k 1)
  have ht : (∑ k, W k) = ∑ j, w j := trace_rows X hunit w
  let D (k : J) := n * e k - W k
  have hD (k : J) : 0 ≤ D k := by
    apply sub_nonneg.mpr
    rw [← col_sq X e hdiag]
    exact Finset.sum_le_sum fun j _ => mul_le_of_le_one_left (sq_nonneg _) (hw j)
  have htrace : (∑ k, D k) ≤ 5 / 16 * n := by
    have ht' := trace_rows X hunit (fun _ => 1)
    simp only [one_mul, col_sq X e hdiag, Finset.sum_const, Finset.card_univ,
      nsmul_eq_mul, mul_one] at ht'
    unfold D
    rw [Finset.sum_sub_distrib, ht, ht']
    linarith only [hdeg]
  have hd := Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ {ka, kb})
    (f := D) (fun k _ _ => hD k)
  rw [Finset.sum_pair hab] at hd
  refine ⟨?_, ?_, ?_⟩
  · have h := Finset.sum_le_sum (s := Finset.univ) (fun k _ => hW k)
    rw [ht, Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at h
    apply (div_le_iff₀ hr).mpr
    apply (mul_le_mul_iff_right₀ hn).mp
    linarith only [h, hdeg]
  · have h := (Finset.single_le_sum (fun k _ => hD k) (Finset.mem_univ ka)).trans htrace
    apply (mul_le_mul_iff_right₀ hn).mp
    unfold D at h
    linarith only [h, hW ka]
  · have h := hd.trans htrace
    apply (mul_le_mul_iff_right₀ hn).mp
    unfold D at h
    linarith only [h, hW ka, hW kb]

omit [DecidableEq J] in
/-- Test the lower quadratic bound on the vector with coordinates `x k / e k`. -/
private theorem inverse_test (x e : J → ℝ) (u : ℝ)
    (he : ∀ k, 0 < e k)
    (h : ∀ y : J → ℝ, u * (x ⬝ᵥ y) ^ 2 ≤ ∑ k, e k * y k ^ 2) :
    u * (∑ k, x k ^ 2 / e k) ≤ 1 := by
  let y (k : J) := x k / e k
  let t := ∑ k, x k ^ 2 / e k
  have ht : 0 ≤ t := Finset.sum_nonneg fun k _ => div_nonneg (sq_nonneg _) (he k).le
  have hy : x ⬝ᵥ y = t := by simp only [dotProduct, y, t, sq, mul_div_assoc]
  have hy' : (∑ k, e k * y k ^ 2) = t := by
    refine Finset.sum_congr rfl fun k _ => ?_
    unfold y
    have := he k
    field_simp
  have h' := h y
  rw [hy, hy', sq, ← mul_assoc] at h'
  change u * t ≤ 1
  rcases ht.eq_or_lt with hzero | hpos
  · rw [← hzero, mul_zero]
    exact zero_le_one
  · exact (mul_le_mul_iff_left₀ hpos).mp (by rwa [one_mul])

/-- The secant bound for the reciprocal on `[ℓ,a]`, using `t ≤ 1 / u`. -/
private theorem chord (u t a ℓ : ℝ) (hℓ : 0 < ℓ) (hlo : ℓ ≤ u) (hhi : u ≤ a)
    (hinv : u * t ≤ 1) : u ≤ a + ℓ - a * ℓ * t := by
  have hu := hℓ.trans_le hlo
  have ha := hu.trans_le hhi
  apply (mul_le_mul_iff_right₀ hu).mp
  linarith only [mul_nonneg (sub_nonneg.mpr hlo) (sub_nonneg.mpr hhi),
    mul_le_mul_of_nonneg_left hinv (mul_pos ha hℓ).le]

/-- Average the inverse-moment tests. The sum of `xᵢᵀ M⁻¹ xᵢ` is exactly `nr`. -/
private theorem average_bounds [Nonempty I] (X : I → J → ℝ) (μ : I → ℝ) (e : J → ℝ)
    (a ℓ : ℝ) (he : ∀ k, 0 < e k)
    (hdiag : ∀ k l, (∑ i, X i k * X i l) = if k = l then n * e k else 0)
    (hinv : ∀ i, μ i * (∑ k, X i k ^ 2 / e k) ≤ 1)
    (hℓ : 0 < ℓ) (hlo : ∀ i, ℓ ≤ μ i) (hhi : ∀ i, μ i ≤ a) :
    r * ℓ ≤ 1 ∧ (∑ i, μ i) / n ≤ a + ℓ - r * a * ℓ := by
  have hn : 0 < n := Nat.cast_pos.mpr Fintype.card_pos
  let t (i : I) := ∑ k, X i k ^ 2 / e k
  have ht : (∑ i, t i) = r * n := by
    unfold t
    rw [Finset.sum_comm]
    calc
      _ = ∑ _k : J, n := by
        refine Finset.sum_congr rfl fun k _ => ?_
        simp only [div_eq_mul_inv, ← Finset.sum_mul, col_sq X e hdiag]
        rw [mul_assoc, mul_inv_cancel₀ (he k).ne', mul_one]
      _ = _ := by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  constructor
  · have h (i : I) : ℓ * t i ≤ 1 :=
      (mul_le_mul_of_nonneg_right (hlo i) (show 0 ≤ t i from
        Finset.sum_nonneg fun k _ => div_nonneg (sq_nonneg _) (he k).le)).trans (hinv i)
    have bound := Finset.sum_le_sum (s := Finset.univ) (fun i _ => h i)
    rw [← Finset.mul_sum, ht, Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at bound
    apply (mul_le_mul_iff_right₀ hn).mp
    linarith only [bound]
  · have bound := Finset.sum_le_sum (s := Finset.univ) (fun i _ =>
      chord (μ i) (t i) a ℓ hℓ (hlo i) (hhi i) (hinv i))
    rw [Finset.sum_sub_distrib, ← Finset.mul_sum, ht, Finset.sum_const,
      Finset.card_univ, nsmul_eq_mul] at bound
    apply (div_le_iff₀ hn).mpr
    linarith only [bound]

end Rayleigh

open Rayleigh

variable [Nonempty I] [Nonempty J] [DecidableEq J]

/-- Equations (3) and (4) from the two single-row Rayleigh tests. The second
direction only has to be distinct from a maximizing direction. -/
theorem rayleigh_bounds (X : I → J → ℝ) (A : I → I → ℝ) (μ : I → ℝ) (e : J → ℝ)
    (ka kb : J) (hunit : ∀ i, X i ⬝ᵥ X i = 1)
    (hA : ∀ i j, A i j ≤ 1) (hdeg : ∀ i, 11 / 16 * n ≤ ∑ j, A i j)
    (he : ∀ k, 0 < e k)
    (hdiag : ∀ k l, (∑ i, X i k * X i l) = if k = l then n * e k else 0)
    (hmax : ∀ k, e k ≤ e ka) (hab : ka ≠ kb)
    (hlo : ∀ i (y : J → ℝ), n * μ i * (X i ⬝ᵥ y) ^ 2 ≤ ∑ j, A i j * (X j ⬝ᵥ y) ^ 2)
    (hhi : ∀ i (y : J → ℝ), (∑ j, A i j * (X j ⬝ᵥ y) ^ 2) ≤ n * μ i * (y ⬝ᵥ y)) :
    (∀ i, μ i ≤ e ka) ∧ (∀ i, 11 / 16 / r ≤ μ i) ∧ (∀ i, e ka - 5 / 16 ≤ μ i) ∧
    (∀ i, e ka + e kb - 5 / 16 ≤ 2 * μ i) ∧
    (∀ ℓ : ℝ, 0 < ℓ → (∀ i, ℓ ≤ μ i) →
      r * ℓ ≤ 1 ∧ (∑ i, μ i) / n ≤ e ka + ℓ - r * e ka * ℓ) := by
  have hn : 0 < n := Nat.cast_pos.mpr Fintype.card_pos
  have full (i : I) (y : J → ℝ) : μ i * (X i ⬝ᵥ y) ^ 2 ≤ ∑ k, e k * y k ^ 2 := by
    apply (mul_le_mul_iff_right₀ hn).mp
    rw [← covariance X e hdiag, ← mul_assoc]
    exact (hlo i y).trans (Finset.sum_le_sum fun j _ =>
      mul_le_of_le_one_left (sq_nonneg _) (hA i j))
  have htop (i : I) : μ i ≤ e ka := by
    have h := full i (X i)
    rw [hunit, one_pow, mul_one] at h
    apply h.trans
    calc
      _ ≤ ∑ k, e ka * X i k ^ 2 :=
        Finset.sum_le_sum fun k _ => mul_le_mul_of_nonneg_right (hmax k) (sq_nonneg _)
      _ = e ka := by
        rw [← Finset.mul_sum]
        simp only [sq]
        change e ka * (X i ⬝ᵥ X i) = e ka
        rw [hunit, mul_one]
  have hb (i : I) := coordinate_bounds X e (A i) (μ i) ka kb hunit (hA i) (hdeg i)
    hdiag hab (hhi i)
  refine ⟨htop, fun i => (hb i).1, fun i => (hb i).2.1, fun i => (hb i).2.2, ?_⟩
  intro ℓ hℓ hμ
  exact average_bounds X μ e (e ka) ℓ he hdiag
    (fun i => inverse_test (X i) e (μ i) he (full i)) hℓ hμ htop

namespace Rayleigh

/-- Clear the denominators in (6) to obtain the common input for the two
algebraic certificates. -/
private theorem clear_lower (d p m : ℝ) (hd : 0 < d)
    (h : 11 / 16 - 6 / ((d + 2) * (d + 4)) - 2 * (d - 2) / (d + 4) * p ≤ m) :
    11 * (d + 2) * (d + 4) ≤ 16 * (d + 2) * (d + 4) * m + 96 +
      32 * (d - 2) * (d + 2) * p := by
  field_simp at h
  linarith only [h]

section
omit [Fintype I] [Nonempty I]

/-- Any common lower bound is at most `1 / d`, even when it is nonpositive. -/
private theorem common_bound (μ : I → ℝ) (d a m ℓ : ℝ) (hd : 0 < d)
    (hmean : ∀ x : ℝ, 0 < x → (∀ i, x ≤ μ i) → d * x ≤ 1 ∧ m ≤ a + x - d * a * x)
    (hℓ : ∀ i, ℓ ≤ μ i) : d * ℓ ≤ 1 := by
  rcases le_or_gt ℓ 0 with h | h
  · exact (mul_nonpos_of_nonneg_of_nonpos hd.le h).trans zero_le_one
  · exact (hmean ℓ h hℓ).1

private theorem large_rank (μ : I → ℝ) (d a b p m : ℝ) (hd : 4 ≤ d)
    (htr : ∀ i, 11 / 16 / d ≤ μ i) (h1 : ∀ i, a - 5 / 16 ≤ μ i)
    (h2 : ∀ i, a + b - 5 / 16 ≤ 2 * μ i)
    (hmean : ∀ x : ℝ, 0 < x → (∀ i, x ≤ μ i) → d * x ≤ 1 ∧ m ≤ a + x - d * a * x)
    (hp : p ≤ a) (hp' : p ≤ a * a + b * (1 - a))
    (hlower : 11 * (d + 2) * (d + 4) ≤ 16 * (d + 2) * (d + 4) * m + 96 +
      32 * (d - 2) * (d + 2) * p) : False := by
  have hd' : 0 < d := by linarith only [hd]
  have ha := common_bound μ d a m (a - 5 / 16) hd' hmean h1
  have hab := common_bound μ d a m ((a + b - 5 / 16) / 2) hd' hmean
    (fun i => by linarith only [h2 i])
  have hupper := (hmean (11 / 16 / d) (by positivity) htr).2
  field_simp at hupper
  exact RankCertificates.excludeLargeRank d a b p m hd
    (by linarith only [ha]) (by linarith only [hab]) hp hp'
    (by linarith only [hupper]) hlower

private theorem rank_three (μ : I → ℝ) (a b c m : ℝ)
    (hc : 0 ≤ c) (hbc : c ≤ b) (hab : b ≤ a) (hsum : a + b + c = 1)
    (h1 : ∀ i, a - 5 / 16 ≤ μ i) (h2 : ∀ i, a + b - 5 / 16 ≤ 2 * μ i)
    (hmean : ∀ x : ℝ, 0 < x → (∀ i, x ≤ μ i) → 3 * x ≤ 1 ∧ m ≤ a + x - 3 * a * x)
    (hlower : 289 ≤ 560 * m + 160 * (a * a + b * b + c * c)) : False := by
  let u := max ((11 / 16 - c) / 2) (a - 5 / 16)
  have hu : 0 < u := lt_of_lt_of_le (by linarith only [hsum, hbc, hab]) (le_max_left _ _)
  have hμ (i : I) : u ≤ μ i :=
    max_le (by linarith only [h2 i, hsum]) (h1 i)
  have branch : 32 * u = if 32 * a ≤ 21 - 16 * c then 11 - 16 * c else 32 * a - 10 := by
    unfold u
    split
    · rw [max_eq_left (by linarith)]
      ring
    · rw [max_eq_right (by linarith)]
      ring
  exact RankCertificates.excludeRankThree a b c u m hc hbc hab hsum branch
    (hmean u hu hμ).2 hlower

end

end Rayleigh

/-- The collective lower bound (6), the single-row inequalities, and the
diagonalization on the span force that span to have dimension at most two. -/
theorem exclude_rank (X : I → J → ℝ) (A : I → I → ℝ) (μ : I → ℝ) (e : J → ℝ)
    (hunit : ∀ i, X i ⬝ᵥ X i = 1)
    (hA : ∀ i j, A i j ≤ 1) (hdeg : ∀ i, 11 / 16 * n ≤ ∑ j, A i j)
    (he : ∀ k, 0 < e k)
    (hdiag : ∀ k l, (∑ i, X i k * X i l) = if k = l then n * e k else 0)
    (hlo : ∀ i (y : J → ℝ), n * μ i * (X i ⬝ᵥ y) ^ 2 ≤ ∑ j, A i j * (X j ⬝ᵥ y) ^ 2)
    (hhi : ∀ i (y : J → ℝ), (∑ j, A i j * (X j ⬝ᵥ y) ^ 2) ≤ n * μ i * (y ⬝ᵥ y))
    (hcollect : 11 / 16 - 6 / ((r + 2) * (r + 4)) -
      2 * (r - 2) / (r + 4) * ((∑ i, ∑ j, (X i ⬝ᵥ X j) ^ 2) / n ^ 2) ≤ (∑ i, μ i) / n) :
    Fintype.card J ≤ 2 := by
  by_contra hcard
  have hn : 0 < n := Nat.cast_pos.mpr Fintype.card_pos
  have hr : 0 < r := Nat.cast_pos.mpr Fintype.card_pos
  have hsum : (∑ k, e k) = 1 := by
    have ht := trace_rows X hunit (fun _ => 1)
    simp only [one_mul, col_sq X e hdiag, ← Finset.mul_sum, Finset.sum_const,
      Finset.card_univ, nsmul_eq_mul, mul_one] at ht
    exact mul_left_cancel₀ hn.ne' (ht.trans (mul_one n).symm)
  -- Choose the two largest directions, allowing ties in the eigenvalues.
  obtain ⟨ka, hka, hmax⟩ := Finset.exists_max_image Finset.univ e Finset.univ_nonempty
  have hrest : (Finset.univ.erase ka).Nonempty := by
    rw [← Finset.card_pos, Finset.card_erase_of_mem hka, Finset.card_univ]
    omega
  obtain ⟨kb, hkb, hnext⟩ := Finset.exists_max_image _ e hrest
  have hmax' (k : J) := hmax k (Finset.mem_univ k)
  obtain ⟨_, htr, h1, h2, hmean⟩ := rayleigh_bounds X A μ e ka kb hunit hA hdeg he hdiag
    hmax' (Finset.ne_of_mem_erase hkb).symm hlo hhi
  rw [second_moment X e hdiag] at hcollect
  have hlower := clear_lower _ _ _ hr hcollect
  by_cases hthree : Fintype.card J = 3
  · -- The remaining coordinate contributes exactly the third eigenvalue.
    have hc : ((Finset.univ.erase ka).erase kb).card = 1 := by
      rw [Finset.card_erase_of_mem hkb, Finset.card_erase_of_mem hka, Finset.card_univ,
        hthree]
    obtain ⟨kc, hc⟩ := Finset.card_eq_one.mp hc
    have hkc : kc ∈ Finset.univ.erase ka := Finset.mem_of_mem_erase
      (a := kb) (by rw [hc]; exact Finset.mem_singleton_self kc)
    have split_sum (f : J → ℝ) : (∑ k, f k) = f ka + f kb + f kc := by
      rw [← Finset.add_sum_erase _ f hka, ← Finset.add_sum_erase _ f hkb, hc,
        Finset.sum_singleton, add_assoc]
    rw [split_sum e] at hsum
    rw [split_sum (fun k => e k ^ 2)] at hlower
    have hthree' : r = 3 := by exact_mod_cast hthree
    rw [hthree'] at hmean hlower
    exact rank_three μ (e ka) (e kb) (e kc) _ (he kc).le (hnext _ hkc) (hmax' _)
      hsum h1 h2 hmean (by linarith only [hlower])
  · -- Bound the squared trace moment using the first and second directions.
    have hfour : 4 ≤ r := by exact_mod_cast (show 4 ≤ Fintype.card J by omega)
    have hp : (∑ k, e k ^ 2) ≤ e ka := by
      calc
        _ ≤ ∑ k, e ka * e k := Finset.sum_le_sum fun k _ => by
          rw [sq]
          exact mul_le_mul_of_nonneg_right (hmax' k) (he k).le
        _ = e ka := by rw [← Finset.mul_sum, hsum, mul_one]
    have hp' : (∑ k, e k ^ 2) ≤ e ka * e ka + e kb * (1 - e ka) := by
      rw [← Finset.add_sum_erase _ (fun k => e k ^ 2) hka, sq]
      apply add_le_add_left
      calc
        _ ≤ ∑ k ∈ Finset.univ.erase ka, e kb * e k := Finset.sum_le_sum fun k hk => by
          rw [sq]
          exact mul_le_mul_of_nonneg_right (hnext k hk) (he k).le
        _ = _ := by rw [← Finset.mul_sum, Finset.sum_erase_eq_sub hka, hsum]
    exact large_rank μ _ _ _ _ _ hfour htr h1 h2 hmean hp hp' hlower

end Elliptope

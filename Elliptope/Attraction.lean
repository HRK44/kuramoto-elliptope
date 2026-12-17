import Elliptope.Basic
import Elliptope.Critical
import Elliptope.Iteration
import Elliptope.Support
import Mathlib.Analysis.Convex.Basic

/-!
# Attraction on the graph elliptope

For the squared norm the maximizing step gives strict ascent whenever it moves.
Convexity excludes ties at a strict maximum. The stationary values on products
of spheres give a finite set containing the value of every fixed point.

A strict local maximum among full correlation matrices also has a unique
completion from its visible entries. Compactness then passes strictness through
the edge projection.
-/

open Filter Topology

namespace Elliptope

variable {I : Type} [Fintype I] {A C D x y : I → I → ℝ}

/-- Convexity of full correlation matrices, including singular ones. -/
theorem convex_corr (I : Type) [Fintype I] : Convex ℝ (Corr I) := by
  intro C hC D hD a b ha hb hab
  refine ⟨(hC.1.smul ha).add (hD.1.smul hb), fun i => ?_⟩
  simp [hC.2 i, hD.2 i, hab]

omit [Fintype I] in
theorem mask_combo (A C D : I → I → ℝ) (a b : ℝ) :
    mask A (a • C + b • D) = a • mask A C + b • mask A D := by
  ext i j
  simp [mask]
  ring

/-- Convexity survives projection to the visible entries. -/
theorem convex_elliptope (A : I → I → ℝ) : Convex ℝ (elliptope A) := by
  rintro _ ⟨C, hC, rfl⟩ _ ⟨D, hD, rfl⟩ a b ha hb hab
  exact ⟨_, convex_corr I hC hD ha hb hab, mask_combo A C D a b⟩

/-- A strict local maximum cannot start a nontrivial segment on which
the objective stays at least as high as at the starting point. -/
theorem StrictMaxOn.eq_of_segment {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {K : Set E} {F : E → ℝ} {x y : E} (h : StrictMaxOn K F x)
    (hk : Convex ℝ K) (hy : y ∈ K)
    (hseg : ∀ a b : ℝ, 0 ≤ a → 0 ≤ b → a + b = 1 →
      a • x + b • y ≠ x → F x ≤ F (a • x + b • y)) : y = x := by
  obtain ⟨hx, r, hr, hmax⟩ := h
  let g := fun t : ℝ => (1 - t) • x + t • y
  have hg : Continuous g := by unfold g; fun_prop
  have hd : ∀ᶠ t in 𝓝 (0 : ℝ), dist (g t) x < r :=
    (hg.dist continuous_const).continuousAt.eventually_lt continuousAt_const (by
      simpa [g] using hr)
  have hp : ∀ᶠ t in 𝓝[>] (0 : ℝ), 0 < t := self_mem_nhdsWithin
  obtain ⟨t, ht, hlt, hd'⟩ :=
    (hp.and (((gt_mem_nhds zero_lt_one).and hd).filter_mono nhdsWithin_le_nhds)).exists
  have ha := sub_nonneg.mpr hlt.le
  have hab := sub_add_cancel (1 : ℝ) t
  have he : (1 - t) • x + t • y = x := by
    by_contra hne
    exact (not_lt_of_ge (hseg _ _ ha ht.le hab hne))
      (hmax _ (hk hx hy ha ht.le hab) hd' hne)
  rw [sub_smul, one_smul, sub_add_eq_add_sub, sub_eq_iff_eq_add] at he
  exact (smul_right_inj ht.ne').mp (add_left_cancel he)

/-- Expansion of the squared step gives strict increase for a distinct point
whose support score is at least the current squared norm. -/
theorem score_ascent (h : score x x ≤ score x y) (hne : y ≠ x) :
    score x x < score y y := by
  have heq : score y y - score x x =
      (∑ i, ∑ j, (y i j - x i j) ^ 2) + 2 * (score x y - score x x) := by
    simp only [score, ← Finset.sum_sub_distrib, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => ?_
    ring
  obtain ⟨i, j, hij⟩ : ∃ i j, y i j ≠ x i j := by
    by_contra! h'
    exact hne (funext fun i => funext (h' i))
  rw [← sub_pos, heq]
  apply add_pos_of_pos_of_nonneg _ (mul_nonneg zero_le_two (sub_nonneg.mpr h))
  refine Finset.sum_pos' (fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _)
    ⟨i, Finset.mem_univ _, ?_⟩
  exact Finset.sum_pos' (fun _ _ => sq_nonneg _)
    ⟨j, Finset.mem_univ _, sq_pos_of_ne_zero (sub_ne_zero.mpr hij)⟩

private theorem score_combo (x y : I → I → ℝ) (a b : ℝ) :
    score x (a • x + b • y) = a * score x x + b * score x y := by
  simp only [score, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.mul_sum,
    ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => ?_
  ring

/-- At a strict local maximum of the squared norm there is only one
maximizing response, by considering short segments toward a competitor. -/
theorem unique_step (h : StrictMaxOn (elliptope A) (fun z => score z z) x)
    (y : I → I → ℝ) (hy : IsStep (elliptope A) score x y) : y = x := by
  apply h.eq_of_segment (convex_elliptope A) hy.1
  intro a b _ hb hab hne
  apply (score_ascent _ hne).le
  rw [score_combo]
  calc
    score x x = a * score x x + b * score x x := by rw [← add_mul, hab, one_mul]
    _ ≤ a * score x x + b * score x y :=
      add_le_add_left (mul_le_mul_of_nonneg_left (hy.2 x h.1) hb) _

/-- Each fixed point lifts to a stationary frame, so its value belongs
to the finite set of stationary values in dimension `card I`. -/
theorem finite_fixed_values (hA : DenseGraph A) :
    ((fun z => score z z) '' {z | IsStep (elliptope A) score z z}).Finite := by
  refine (finite_stationary_values (J := I) A).subset ?_
  rintro _ ⟨x, hx, rfl⟩
  change IsStep (elliptope A) score x x at hx
  obtain ⟨C, hC, rfl⟩ := hx.1
  obtain ⟨X, hX, rfl⟩ := corr_orth hC
  exact ⟨X, hX.1, support_first hA hX.1 hx, (mask_score hA _).symm⟩

/-- Attraction for every resolution of ties is equivalent to strict local
maximality of the squared norm on the graph elliptope. -/
theorem attracts_iff (hA : DenseGraph A) :
    Attracts (elliptope A) score x ↔
      StrictMaxOn (elliptope A) (fun z => score z z) x :=
  attracts_iff_strictMaxOn (compact_K A) score_cont
    (fun a ha _ hb => score_ascent (hb.2 a ha)) unique_step (finite_fixed_values hA)

/-- Convexity of the fiber forces uniqueness of the completion of a strict
maximum in the full correlation set. -/
theorem unique_completion (hA : DenseGraph A) (h : StrictMaxOn (Corr I) (value A) C)
    (D : I → I → ℝ) (hD : D ∈ Corr I) (he : mask A D = mask A C) : D = C := by
  apply h.eq_of_segment (convex_corr I) hD
  intro a b _ _ hab _
  rw [← mask_score hA, ← mask_score hA, mask_combo, he, ← add_smul, hab, one_smul]

/-- Strictness passes from full correlations to visible entries. Compactness
keeps the projections of all completions far from `C` away from `mask A C`. -/
theorem lift_strict (hA : DenseGraph A) (h : StrictMaxOn (Corr I) (value A) C) :
    StrictMaxOn (elliptope A) (fun z => score z z) (mask A C) ∧
      ∀ D ∈ Corr I, mask A D = mask A C → D = C := by
  have hu := unique_completion hA h
  refine ⟨?_, hu⟩
  obtain ⟨hc, r, hr, hmax⟩ := h
  let far := Corr I ∩ {D | r ≤ dist D C}
  have hcorr : IsCompact (Corr I) := by
    rw [corr_image]
    exact (orth_compact I I).image gram_cont
  have hfar : IsCompact far :=
    hcorr.inter_right (isClosed_le continuous_const (continuous_id.dist continuous_const))
  have hsep : mask A C ∉ mask A '' far := by
    rintro ⟨D, ⟨hd, hdist⟩, he⟩
    change r ≤ dist D C at hdist
    rw [hu D hd he, dist_self] at hdist
    exact hr.not_ge hdist
  have hev : ∀ᶠ y in 𝓝 (mask A C), y ∉ mask A '' far :=
    (hfar.image (mask_cont A)).isClosed.isOpen_compl.mem_nhds hsep
  obtain ⟨δ, hδ, hclose⟩ := Metric.eventually_nhds_iff.mp hev
  refine ⟨⟨C, hc, rfl⟩, δ, hδ, ?_⟩
  rintro _ ⟨D, hd, rfl⟩ hdist hne
  have hnear : dist D C < r := lt_of_not_ge fun hge => hclose hdist ⟨D, ⟨hd, hge⟩, rfl⟩
  simp only [mask_score hA]
  exact hmax D hd hnear (fun e => hne (congrArg (mask A) e))

private theorem below_of_mask (hA : DenseGraph A) (hc : C ∈ Corr I)
    (h : StrictMaxOn (elliptope A) (fun z => score z z) (mask A C)) :
    C ∈ Corr I ∧ ∃ δ > (0 : ℝ), ∀ D ∈ Corr I, dist D C < δ →
      mask A D ≠ mask A C → value A D < value A C := by
  obtain ⟨_, r, hr, hmax⟩ := h
  obtain ⟨δ, hδ, hnear⟩ := Metric.continuousAt_iff.mp
    ((mask_cont A).continuousAt (x := C)) r hr
  refine ⟨hc, δ, hδ, fun D hd hdist hne => ?_⟩
  rw [← mask_score hA, ← mask_score hA]
  exact hmax _ ⟨D, hd, rfl⟩ (hnear hdist) hne

/-- Every completion of a strict edge maximum is a local maximum of the
full matrix objective. Equality can occur along its fiber. -/
theorem local_of_mask (hA : DenseGraph A) (hc : C ∈ Corr I)
    (h : StrictMaxOn (elliptope A) (fun z => score z z) (mask A C)) :
    IsLocalMaxOn (value A) (Corr I) C := by
  obtain ⟨_, δ, hδ, hmax⟩ := below_of_mask hA hc h
  change ∀ᶠ D in 𝓝[Corr I] C, value A D ≤ value A C
  refine eventually_nhdsWithin_iff.mpr (Metric.eventually_nhds_iff.mpr
    ⟨δ, hδ, fun D hdist hd => ?_⟩)
  by_cases he : mask A D = mask A C
  · rw [← mask_score hA, ← mask_score hA, he]
  exact (hmax D hd hdist he).le

/-- If the completion is unique, strictness also passes back to the full
correlation matrix. -/
theorem strict_of_mask (hA : DenseGraph A) (hc : C ∈ Corr I)
    (h : StrictMaxOn (elliptope A) (fun z => score z z) (mask A C))
    (hu : ∀ D ∈ Corr I, mask A D = mask A C → D = C) :
    StrictMaxOn (Corr I) (value A) C := by
  obtain ⟨hc', δ, hδ, hmax⟩ := below_of_mask hA hc h
  exact ⟨hc', δ, hδ, fun D hd hdist hne => hmax D hd hdist (fun e => hne (hu D hd e))⟩

end Elliptope

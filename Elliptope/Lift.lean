import Elliptope.Basic
import Elliptope.Columns
import Elliptope.Iteration
import Elliptope.Transverse
import Elliptope.Variation

/-!
# Strict planar maxima persist in every ambient dimension

Use an orthogonal-column Gram factor to compare every nearby frame with a
normalized projection to two coordinates. The finite estimate in
`Elliptope.Transverse` handles the nonzero heights. Compactness transfers the
local comparison at every factor to the space of full correlation matrices.
-/

open Filter Topology
noncomputable section

namespace Elliptope

/-- A strict local maximum on a compact image can be checked in neighborhoods
of all points of the fiber. The factors in the fiber need not be isolated. -/
theorem strictMaxOn_image {α β : Type*} [TopologicalSpace α] [MetricSpace β]
    {K : Set α} {f : α → β} {F : β → ℝ} {y : β}
    (hK : IsCompact K) (hf : Continuous f) (hy : y ∈ f '' K)
    (h : ∀ x ∈ K, f x = y → ∀ᶠ z in 𝓝 x, z ∈ K → f z ≠ y → F (f z) < F y) :
    StrictMaxOn (f '' K) F y := by
  let U := {z | z ∈ K → f z ≠ y → F (f z) < F y}
  have hn : y ∉ f '' (K \ interior U) := by
    rintro ⟨x, ⟨hx, hbad⟩, he⟩
    exact hbad (mem_interior_iff_mem_nhds.mpr (h x hx he))
  have hnb := (((hK.diff isOpen_interior).image hf).isClosed.isOpen_compl).mem_nhds hn
  obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.mp hnb
  refine ⟨hy, r, hr, ?_⟩
  rintro _ ⟨x, hx, rfl⟩ hd hne
  have hi : x ∈ interior U := by
    by_contra hout
    exact hball (Metric.mem_ball.mpr hd) ⟨x, ⟨hx, hout⟩, rfl⟩
  exact interior_subset hi hx hne

variable {I : Type} [Fintype I] {A C : I → I → ℝ}

namespace Lift

/-- The planar trace estimate has a margin of `n / 64` over the value
required by the finite perturbation lemma. -/
private theorem trace_bound (h : StrictMaxOn (Planar I) (value A) C) (hA : DenseGraph A)
    (i : I) : 21 / 64 * (Fintype.card I : ℝ) < ∑ j, A i j * (C i j) ^ 2 := by
  obtain ⟨⟨X, hX, rfl⟩, r, hr, hmax⟩ := h
  have hm : IsLocalMaxOn (fun Y => value A (gramOf Y)) (Frames I (Fin 2)) X := by
    apply eventually_nhdsWithin_iff.mpr
    filter_upwards [Metric.tendsto_nhds.mp (gram_cont.tendsto X) r hr] with Y hd hY
    by_cases he : gramOf Y = gramOf X
    · exact le_of_eq (congrArg (value A) he)
    · exact (hmax _ ⟨Y, hY, rfl⟩ hd he).le
  have ht := rowTraceBound (X := X) (A := A) hm hX hA.symm hA.nn i
  rw [Fintype.card_fin, Nat.cast_ofNat] at ht
  haveI : Nonempty I := ⟨i⟩
  have hn : 0 < (Fintype.card I : ℝ) := by positivity
  unfold gramOf
  linarith only [hA.degree i, ht, hn]

/-- Gram entries after projecting the rows and renormalizing them. -/
private def projected (k l : I) (X : I → I → ℝ) (i j : I) : ℝ :=
  planeGram X k l i j / (Real.sqrt (planeGram X k l i i) * Real.sqrt (planeGram X k l j j))

variable {X : I → I → ℝ} {k l : I}

omit [Fintype I] in
private lemma projected_eq (he : planeGram X k l = C) (hu : ∀ i, C i i = 1) :
    projected k l X = C := by
  funext i j
  simp [projected, he, hu]

omit [Fintype I] in
private lemma projected_cont (hu : ∀ i, planeGram X k l i i = 1) :
    ContinuousAt (projected k l) X := by
  have hc (i j : I) : ContinuousAt (fun Y => planeGram Y k l i j) X := by
    unfold planeGram
    fun_prop
  refine continuousAt_pi.mpr fun i => continuousAt_pi.mpr fun j => ?_
  exact (hc i j).div ((hc i i).sqrt.mul (hc j j).sqrt) (by simp [hu])

omit [Fintype I] in
private lemma projected_planar (hp : ∀ i, 0 < planeGram X k l i i) :
    projected k l X ∈ Planar I := by
  let Y : I → Fin 2 → ℝ := fun i =>
    (Real.sqrt (planeGram X k l i i))⁻¹ • ![X i k, X i l]
  have he : gramOf Y = projected k l X := by
    funext i j
    simp only [gramOf, Y, Pi.smul_apply, smul_eq_mul, projected,
      dotProduct, Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one,
      div_eq_mul_inv, mul_inv]
    unfold planeGram
    ring
  refine ⟨Y, ?_, he⟩
  intro i
  change gramOf Y i i = 1
  rw [he]
  unfold projected
  rw [Real.mul_self_sqrt (hp i).le, div_self (hp i).ne']

omit [Fintype I] in
private lemma projected_sq (hp : ∀ i, 0 < planeGram X k l i i) (i j : I) :
    (planeGram X k l i j) ^ 2 = (1 - offPlaneSq X k l i) * (1 - offPlaneSq X k l j) *
      (projected k l X i j) ^ 2 := by
  unfold projected offPlaneSq
  rw [sub_sub_cancel, sub_sub_cancel, div_pow, mul_pow, Real.sq_sqrt (hp i).le,
    Real.sq_sqrt (hp j).le, mul_div_cancel₀ _ (mul_pos (hp i) (hp j)).ne']

private lemma nearby (h : StrictMaxOn (Planar I) (value A) C) (hA : DenseGraph A)
    (he : planeGram X k l = C) :
    ∀ᶠ Y in 𝓝 X, (∀ i, offPlaneSq Y k l i ≤ 1 / 128) ∧
      (∀ i, 21 / 64 * (Fintype.card I : ℝ) ≤ ∑ j, A i j * (planeGram Y k l i j) ^ 2) := by
  have hd := (planar_corr h.1).2
  apply Eventually.and
  · refine eventually_all.mpr fun i => ?_
    have hc : ContinuousAt (fun Y => offPlaneSq Y k l i) X := by
      unfold offPlaneSq planeGram
      fun_prop
    have hs : offPlaneSq X k l i < 1 / 128 := by
      unfold offPlaneSq
      rw [he, hd]
      norm_num
    exact (hc.eventually_lt continuousAt_const hs).mono fun _ hy => hy.le
  · refine eventually_all.mpr fun i => ?_
    have hc : ContinuousAt (fun Y => ∑ j, A i j * (planeGram Y k l i j) ^ 2) X := by
      unfold planeGram
      fun_prop
    have hb : 21 / 64 * (Fintype.card I : ℝ) < ∑ j, A i j * (planeGram X k l i j) ^ 2 := by
      rw [he]
      exact trace_bound h hA i
    exact (continuousAt_const.eventually_lt hc hb).mono fun _ hy => hy.le

/-- In a neighborhood of any particular orthogonal-column factor, use the
same two coordinates for projecting each perturbation. -/
private lemma strict_near_factor (h : StrictMaxOn (Planar I) (value A) C) (hA : DenseGraph A)
    (hkl : k ≠ l) (he : planeGram X k l = C) :
    ∀ᶠ Y in 𝓝 X, Y ∈ OrthFrames I I → gramOf Y ≠ C → value A (gramOf Y) < value A C := by
  classical
  have hu := (planar_corr h.1).2
  have ht : Tendsto (projected k l) (𝓝 X) (𝓝 C) := by
    have hc := projected_cont (X := X) (k := k) (l := l) (by rw [he]; exact hu)
    simpa only [projected_eq he hu] using hc.tendsto
  obtain ⟨r, hr, hmax⟩ := h.2
  filter_upwards [nearby h hA he, Metric.tendsto_nhds.mp ht r hr] with Y hb hd hY hne
  have hp (i : I) : 0 < planeGram Y k l i i := by
    have hi := hb.1 i
    unfold offPlaneSq at hi
    linarith
  have hplan := projected_planar hp
  by_cases hpos : ∃ i, 0 < offPlaneSq Y k l i
  · have hlt : value A (gramOf Y) < value A (projected k l Y) :=
      transverse A Y k l (projected k l Y) hkl hY.1 hY.2 hA.symm hA.nn hA.le
        hA.degree hb.1 hb.2 (projected_sq hp) hpos
    refine hlt.trans_le ?_
    by_cases heq : projected k l Y = C
    · exact le_of_eq (congrArg (value A) heq)
    · exact (hmax _ hplan hd heq).le
  · have hsame : planeGram Y k l = gramOf Y :=
      planeGram_eq_of_no_height Y k l hkl hY.1 hpos
    have hg : projected k l Y = gramOf Y := projected_eq hsame hY.1
    rw [hg] at hplan hd
    exact hmax _ hplan hd hne

end Lift

/-- Strict local maximality of a planar correlation matrix persists in
the full correlation body for graphs satisfying the degree condition. -/
theorem StrictMaxOn.corr_of_planar [Nontrivial I]
    (h : StrictMaxOn (Planar I) (value A) C) (hA : DenseGraph A) :
    StrictMaxOn (Corr I) (value A) C := by
  rw [corr_image]
  refine strictMaxOn_image (orth_compact I I) gram_cont (corr_orth (planar_corr h.1)) ?_
  intro X hX he
  obtain ⟨k, l, hkl, hh⟩ := two_columns hX.2 (he.symm ▸ h.1)
  exact Lift.strict_near_factor h hA hkl (hh.trans he)

end Elliptope

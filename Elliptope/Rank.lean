import Elliptope.Columns
import Elliptope.Hessian
import Elliptope.Moment
import Elliptope.Rayleigh
import Elliptope.Variation

/-!
# Rank reduction for local maxima

The collective test must be run in the actual span. We first prove the
dimension bound for orthogonal columns of positive mass, then factor an
arbitrary correlation matrix and discard its zero columns.
-/

namespace Elliptope

variable {I J : Type} [Fintype I] [Fintype J] {A C : I → I → ℝ}

private lemma orth_low [Nonempty I] [Nonempty J] {X : I → J → ℝ}
    (hA : DenseGraph A) (hu : X ∈ Frames I J) (ho : Orth X)
    (hpos : ∀ k, (∑ i, X i k * X i k) ≠ 0)
    (h : IsLocalMaxOn (value A) (Corr I) (gramOf X)) : Fintype.card J ≤ 2 := by
  classical
  have hl : IsLocalMaxOn (fun Y : I → J → ℝ => ∑ i, ∑ j, A i j * (Y i ⬝ᵥ Y j)^2)
      {Y | ∀ i, Y i ⬝ᵥ Y i = 1} X :=
    h.comp_continuousOn (g := gramOf) (s := Frames I J) (fun _ hy => gram_corr hy)
      gram_cont.continuousOn hu
  have hc := collective_lower_bound A X hu hA.le hA.degree
    (collective_hessian A X hu (secondVariation hl hu))
  let n : ℝ := Fintype.card I
  have hn : 0 < n := Nat.cast_pos.mpr Fintype.card_pos
  let μ := fun i => (∑ j, A i j * (X i ⬝ᵥ X j)^2) / n
  let e := fun k => (∑ i, X i k * X i k) / n
  have hm (i : I) : (Fintype.card I : ℝ) * μ i = ∑ j, A i j * (X i ⬝ᵥ X j)^2 :=
    mul_div_cancel₀ _ hn.ne'
  apply exclude_rank X A μ e hu hA.le hA.degree
  · exact fun k => div_pos (lt_of_le_of_ne (Finset.sum_nonneg fun _ _ =>
      mul_self_nonneg _) (hpos k).symm) hn
  · intro k l
    split
    · subst l; exact (mul_div_cancel₀ _ hn.ne').symm
    · exact ho k l ‹k ≠ l›
  · intro i y
    rw [hm]
    simpa only [dotProduct_comm y] using (rowRayleighBounds hl hu hA.symm hA.nn i y).2
  · intro i y
    rw [hm]
    simpa only [dotProduct_comm y] using (rowRayleighBounds hl hu hA.symm hA.nn i y).1
  · simpa only [μ, ← Finset.sum_div, div_div, n, sq] using hc

/-- Every local maximum, strict or otherwise, has a planar Gram representation. -/
theorem planar_of_local [Nontrivial I] (hA : DenseGraph A) (hc : C ∈ Corr I)
    (h : IsLocalMaxOn (value A) (Corr I) C) : C ∈ Planar I := by
  classical
  obtain ⟨X, ⟨hu,ho⟩,rfl⟩ := corr_orth hc
  let J := {k // colMass X k ≠ 0}
  let Y : I → J → ℝ := fun i k => X i k.1
  have he : gramOf Y = gramOf X := by
    funext i j
    refine Fintype.sum_of_injective (Subtype.val : J → I) Subtype.val_injective
      (fun k => Y i k * Y j k) (fun k => X i k * X j k) ?_ (fun _ => rfl)
    intro k hn
    have hz : colMass X k = 0 := by
      by_contra hh
      exact hn ⟨⟨k,hh⟩,rfl⟩
    simp only [entry_of_mass_zero hz i,zero_mul]
  have hy : Y ∈ Frames I J := fun i => (congrFun (congrFun he i) i).trans (hu i)
  haveI : Nonempty J := by
    by_contra hh
    haveI : IsEmpty J := not_nonempty_iff.mp hh
    have hs := hy (Classical.arbitrary I)
    simp [dotProduct] at hs
  have hyorth : Orth Y := fun k l hkl => ho _ _ fun e => hkl (Subtype.ext e)
  rw [← he] at h
  have hcard := orth_low hA hy hyorth (fun k => k.property) h
  obtain ⟨k,l,_,hk⟩ := two_columns_of_card (X := X) hcard
  let Z : I → Fin 2 → ℝ := fun i => ![X i k, X i l]
  have hz : gramOf Z = gramOf X := by
    rw [← hk]
    funext i j
    simp [gramOf, dotProduct, Fin.sum_univ_two, Z, planeGram]
  exact ⟨Z, fun i => (congrFun (congrFun hz i) i).trans (hu i), hz⟩

end Elliptope

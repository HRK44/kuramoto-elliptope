import Elliptope.Energy

/-!
# Kuramoto–Elliptope Theorem (Theorem 1) in edge coordinates

Every variable in the rounding iteration has one real entry per undirected
edge. The objective is the ordinary dot product. Each undirected edge
contributes once to the circle energy.
-/

noncomputable section
namespace Elliptope

variable {I : Type} [LinearOrder I] {A : I → I → ℝ} {θ φ : I → ℝ}

def edgeFamily (A : I → I → ℝ) (θ : I → ℝ) : Set (Edge A → ℝ) :=
  {x | ∃ s : I → ℝ, (∀ i, s i ^ 2 = 1) ∧
    ∀ e, x e = s e.val.1 * s e.val.2 * Real.cos ((θ e.val.1 - θ e.val.2) / 2)}

def EdgeCut (A : I → I → ℝ) (x : Edge A → ℝ) : Prop :=
  ∃ s : I → ℝ, (∀ i, s i ^ 2 = 1) ∧ ∀ e, x e = s e.val.1 * s e.val.2

theorem edgeFamily_image : edgeFamily A θ = edgeVector A '' family A θ := by
  ext x
  constructor
  · rintro ⟨s,hs,he⟩
    refine ⟨_,⟨s,hs,rfl⟩,?_⟩
    rw [edgeVector_mask]
    funext e
    simp only [edgeVector, switchGram, phaseGram, he e, sub_div]
  · rintro ⟨_,⟨s,hs,rfl⟩,rfl⟩
    rw [edgeVector_mask]
    exact ⟨s,hs,fun e => by simp only [edgeVector, switchGram, phaseGram, sub_div]⟩

theorem synchronized_edges (x : Edge A → ℝ) : x ∈ edgeFamily A 0 ↔ EdgeCut A x := by
  simp [edgeFamily, EdgeCut]

variable [Fintype I] [Nontrivial I] {x : Edge A → ℝ}

omit [LinearOrder I] in
private lemma family_feasible : family A θ ⊆ elliptope A := by
  intro z hz
  obtain ⟨C,hc,he,_⟩ := mem_family.mp hz
  exact ⟨C,planar_corr hc,he⟩

theorem edge_completion (hA : DenseGraph A)
    (ha : Attracts (edgeElliptope A) dotProduct x) :
    ∃ C ∈ Corr I, edgeVector A C = x ∧ (Matrix.of C).rank ≤ 2 ∧
      ∀ D ∈ Corr I, edgeVector A D = x → D = C := by
  obtain ⟨y,hy,rfl⟩ := edgeVector_surj A ha.1.1
  obtain ⟨C,hc,he,hr,hu⟩ := attractor_completion hA ((attracts_iff_edges hA hy).mpr ha)
  refine ⟨C,hc,?_,hr,fun D hd hd' => hu D hd ?_⟩
  · rw [← he, edgeVector_mask]
  · exact (edgeVector_bijOn hA).injOn (show mask A D ∈ elliptope A from ⟨D,hd,rfl⟩)
      hy ((edgeVector_mask A D).trans hd')

theorem edge_classification (hA : DenseGraph A) :
    Attracts (edgeElliptope A) dotProduct x ↔
      ∃ θ, StrictMinimum A θ ∧ x ∈ edgeFamily A θ := by
  constructor
  · intro ha
    obtain ⟨y,hy,rfl⟩ := edgeVector_surj A ha.1.1
    obtain ⟨θ,ht,hf⟩ := (attracts_iff_phases hA).mp ((attracts_iff_edges hA hy).mpr ha)
    refine ⟨θ,(strictMinimum_iff hA.simpleOn).mpr ht,?_⟩
    rw [edgeFamily_image]
    exact ⟨y,hf,rfl⟩
  · rintro ⟨θ,ht,hf⟩
    rw [edgeFamily_image] at hf
    obtain ⟨y,hy,rfl⟩ := hf
    exact (attracts_iff_edges hA (family_feasible hy)).mp
      (attracts_of_family hA ((strictMinimum_iff hA.simpleOn).mp ht) hy)

theorem edge_count (hA : DenseGraph A) (ht : StrictMinimum A θ) :
    Nonempty (Fin (2 ^ (Fintype.card I - 1)) ≃ ↥(edgeFamily A θ)) := by
  rw [edgeFamily_image]
  obtain ⟨b⟩ := orbit_count hA ((strictMinimum_iff hA.simpleOn).mp ht)
  exact ⟨b.trans (Equiv.Set.imageOfInjOn _ _ ((edgeVector_bijOn hA).injOn.mono family_feasible))⟩

theorem edge_disjoint (hA : DenseGraph A) (ht : StrictMinimum A θ) (hn : ¬ SameOrbit θ φ) :
    Disjoint (edgeFamily A θ) (edgeFamily A φ) := by
  rw [edgeFamily_image,edgeFamily_image]
  apply Set.disjoint_left.mpr
  rintro _ ⟨y,hy,rfl⟩ ⟨z,hz,he⟩
  have e := (edgeVector_bijOn hA).injOn (family_feasible hz) (family_feasible hy) he
  exact hn (orbit_of_shared_point hA ((strictMinimum_iff hA.simpleOn).mp ht) hy (e ▸ hz))

/-- The Kuramoto–Elliptope Theorem (Theorem 1) with one coordinate per
undirected edge. The order on vertex labels selects one orientation of each
edge. The theorem is also available as `Elliptope.kuramoto_elliptope`. -/
theorem theorem1_edges (hA : DenseGraph A) :
    (∀ x, Attracts (edgeElliptope A) dotProduct x →
      ∃ C ∈ Corr I, edgeVector A C = x ∧ (Matrix.of C).rank ≤ 2 ∧
        ∀ D ∈ Corr I, edgeVector A D = x → D = C) ∧
    (∀ x, Attracts (edgeElliptope A) dotProduct x ↔
      ∃ θ, StrictMinimum A θ ∧ x ∈ edgeFamily A θ) ∧
    (∀ θ, StrictMinimum A θ → Nonempty (Fin (2 ^ (Fintype.card I - 1)) ≃ ↥(edgeFamily A θ))) ∧
    (∀ θ φ, SameOrbit θ φ → edgeFamily A θ = edgeFamily A φ) ∧
    (∀ θ φ, StrictMinimum A θ → StrictMinimum A φ → ¬ SameOrbit θ φ →
      Disjoint (edgeFamily A θ) (edgeFamily A φ)) ∧
    StrictMinimum A 0 ∧ (∀ x, x ∈ edgeFamily A 0 ↔ EdgeCut A x) := by
  refine ⟨fun _ => edge_completion hA, fun _ => edge_classification hA,
    fun _ => edge_count hA, ?_, fun _ _ ht _ => edge_disjoint hA ht,
    (strictMinimum_iff hA.simpleOn).mpr (strict_phase.mpr (sync_strict hA)), synchronized_edges⟩
  intro θ φ he
  rw [edgeFamily_image, edgeFamily_image, family_eq A he]

/-- The Kuramoto–Elliptope Theorem in the paper's original edge coordinates. -/
alias kuramoto_elliptope := theorem1_edges

end Elliptope

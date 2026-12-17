import Elliptope.Completion
import Elliptope.Connectivity
import Elliptope.Synchrony

/-!
# Kuramoto–Elliptope Theorem (Theorem 1) in masked matrix coordinates

A phase configuration represents an orbit under the orthogonal group of the
circle, with separate full turns allowed at each vertex. We use the actual
local strictness condition on angles. The proof passes through strictness
on planar Gram matrices and then on arbitrary correlation matrices.
-/

open Filter Topology

noncomputable section
namespace Elliptope

variable {I : Type} {A x : I → I → ℝ} {θ φ : I → ℝ}

/-- Same phase configuration up to rotation, reflection and whole turns. -/
def SameOrbit (θ φ : I → ℝ) : Prop :=
  ∃ t ε : ℝ, ε ^ 2 = 1 ∧ ∃ n : I → ℤ, ∀ i, θ i = t + ε * φ i + n i * (2 * Real.pi)

/-- The family with entries sᵢsⱼ cos((θᵢ - θⱼ)/2) on the edges. -/
def family (A : I → I → ℝ) (θ : I → ℝ) : Set (I → I → ℝ) :=
  {x | ∃ s : I → ℝ, (∀ i, s i ^ 2 = 1) ∧
    x = mask A (switchGram s (phaseGram (fun i => θ i / 2)))}

def IsCut (A x : I → I → ℝ) : Prop :=
  ∃ s : I → ℝ, (∀ i, s i ^ 2 = 1) ∧ x = fun i j => A i j * (s i * s j)

theorem synchronized_family : x ∈ family A 0 ↔ IsCut A x := by
  simp [funext_iff, family, IsCut, mask, switchGram, phaseGram]

/-- The family is the projected fiber of the doubling map. -/
theorem mem_family [Nonempty I] : x ∈ family A θ ↔
    ∃ C ∈ Planar I, mask A C = x ∧ doubleGram C = phaseGram θ := by
  constructor
  · rintro ⟨s, hs, rfl⟩
    exact ⟨_, switch_planar hs (phaseGram_planar _), rfl,
      (double_switch hs _).trans (half_phaseGram θ)⟩
  · rintro ⟨C, hc, rfl, hd⟩
    obtain ⟨s,hs,he⟩ := (double_fiber
      (phaseGram_planar (fun i => θ i / 2)) hc).mp (hd.trans (half_phaseGram θ).symm)
    exact ⟨s,hs,congrArg (mask A) he⟩

theorem family_eq [Nonempty I] (A : I → I → ℝ) (h : SameOrbit θ φ) :
    family A θ = family A φ := by
  ext x
  rw [mem_family, mem_family, phaseGram_eq_iff.mpr h]

variable [Fintype I]

/-- A strict local minimum of the Kuramoto energy modulo circle symmetries.
The factor two from counting both orientations does not change strictness. -/
def StrictPhase (A : I → I → ℝ) (θ : I → ℝ) : Prop :=
  ∃ ε > 0, ∀ φ : I → ℝ, dist φ θ < ε → ¬ SameOrbit φ θ →
    phaseEnergy A (phaseGram θ) < phaseEnergy A (phaseGram φ)

theorem strict_phase [Nonempty I] : StrictPhase A θ ↔
    StrictMaxOn (Planar I) (fun D => -phaseEnergy A D) (phaseGram θ) := by
  rw [strict_phase_iff]
  simp only [StrictPhase, SameOrbit, ne_eq, phaseGram_eq_iff]

theorem orbit_count [Nonempty I] (hA : DenseGraph A) (hθ : StrictPhase A θ) :
    Nonempty (Fin (2 ^ (Fintype.card I - 1)) ≃ ↥(family A θ)) := by
  have hp := phaseGram_planar (fun i => θ i / 2)
  have hs := strict_phase.mp hθ
  rw [← half_phaseGram θ] at hs
  obtain ⟨_, r, hr, h⟩ := (double_strict hp).mpr hs
  apply signed_count hA hp
  refine eventually_nhdsWithin_iff.mpr (Metric.eventually_nhds_iff.mpr
    ⟨r,hr,fun D hd hm => ?_⟩)
  by_cases e : D = phaseGram (fun i => θ i / 2)
  · exact e ▸ le_rfl
  · exact (h D hm hd e).le

variable [Nontrivial I]

/-- Every sign choice of every strict phase minimum attracts for all tie choices. -/
theorem attracts_of_family (hA : DenseGraph A) (hθ : StrictPhase A θ)
    (hx : x ∈ family A θ) : Attracts (elliptope A) score x := by
  obtain ⟨C,hc,he,hd⟩ := mem_family.mp hx
  refine (attracts_iff_planar hA).mpr ⟨C,(double_strict hc).mpr ?_,he⟩
  rw [hd]
  exact strict_phase.mp hθ

theorem attracts_iff_phases (hA : DenseGraph A) :
    Attracts (elliptope A) score x ↔ ∃ θ, StrictPhase A θ ∧ x ∈ family A θ := by
  constructor
  · intro ha
    obtain ⟨C,hs,he⟩ := (attracts_iff_planar hA).mp ha
    obtain ⟨θ,hθ⟩ := (planar_iff_phaseGram _).mp (double_planar hs.1)
    refine ⟨θ,strict_phase.mpr ?_,mem_family.mpr ⟨C,hs.1,he,hθ.symm⟩⟩
    rw [hθ]
    exact (double_strict hs.1).mp hs
  · rintro ⟨θ,hθ,hx⟩
    exact attracts_of_family hA hθ hx

theorem orbit_of_shared_point (hA : DenseGraph A) (hθ : StrictPhase A θ)
    (hx : x ∈ family A θ) (hy : x ∈ family A φ) : SameOrbit θ φ := by
  have ha := attracts_of_family hA hθ hx
  obtain ⟨C,hc,rfl,he⟩ := mem_family.mp hx
  obtain ⟨D,hd,hm,he'⟩ := mem_family.mp hy
  have e := completion_eq hA ha (planar_corr hc) (planar_corr hd) hm
  exact phaseGram_eq_iff.mp (he.symm.trans ((congrArg doubleGram e.symm).trans he'))

theorem cut_attracts (hA : DenseGraph A) (hx : IsCut A x) :
    Attracts (elliptope A) score x :=
  attracts_of_family hA (strict_phase.mpr (sync_strict hA)) (synchronized_family.mpr hx)

/-- The Kuramoto–Elliptope Theorem (Theorem 1) for masked matrices. It gives
uniqueness among all completions, the rank bound, both directions of the
classification, the exact count, disjointness for different orbits and the
identification of the synchronized orbit. -/
theorem theorem1 (hA : DenseGraph A) :
    (∀ x, Attracts (elliptope A) score x →
      ∃ C ∈ Corr I, mask A C = x ∧ (Matrix.of C).rank ≤ 2 ∧
        ∀ D ∈ Corr I, mask A D = x → D = C) ∧
    (∀ x, Attracts (elliptope A) score x ↔ ∃ θ, StrictPhase A θ ∧ x ∈ family A θ) ∧
    (∀ θ, StrictPhase A θ → Nonempty (Fin (2 ^ (Fintype.card I - 1)) ≃ ↥(family A θ))) ∧
    (∀ θ φ, SameOrbit θ φ → family A θ = family A φ) ∧
    (∀ θ φ, StrictPhase A θ → StrictPhase A φ → ¬ SameOrbit θ φ →
      Disjoint (family A θ) (family A φ)) ∧
    StrictPhase A 0 ∧ (∀ x, x ∈ family A 0 ↔ IsCut A x) :=
  ⟨fun _ => attractor_completion hA, fun _ => attracts_iff_phases hA,
    fun _ => orbit_count hA, fun _ _ => family_eq A,
    fun _ _ ht _ hn => Set.disjoint_left.mpr fun _ hx hy =>
      hn (orbit_of_shared_point hA ht hx hy),
    strict_phase.mpr (sync_strict hA), fun _ => synchronized_family⟩

end Elliptope

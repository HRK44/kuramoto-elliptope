import Elliptope.Classification
import Elliptope.Constant
import Elliptope.Density

/-!
# Corollary 2. Transfer of the sharp degree threshold

The graph-by-graph equivalence below is unconditional in the density range
of Theorem 1. The numerical statement uses two external inputs about the
circle energy. Both are propositions passed as explicit hypotheses. No
external estimate or example about the rounding iteration is assumed.
-/

open Filter Topology

noncomputable section
namespace Elliptope

section Graph

variable {I : Type} [Fintype I] {A : I → I → ℝ} {θ : I → ℝ}

def HasNoncut (A : I → I → ℝ) : Prop :=
  ∃ x, Attracts (elliptope A) score x ∧ ¬ IsCut A x

def HasNonsync (A : I → I → ℝ) : Prop :=
  ∃ θ, StrictPhase A θ ∧ ¬ SameOrbit θ 0

theorem StrictPhase.local_min [Nonempty I] (hθ : StrictPhase A θ) :
    IsLocalMin (fun φ => phaseEnergy A (phaseGram φ)) θ := by
  obtain ⟨r,hr,hh⟩ := hθ
  change ∀ᶠ φ in 𝓝 θ, phaseEnergy A (phaseGram θ) ≤ phaseEnergy A (phaseGram φ)
  refine Metric.eventually_nhds_iff.mpr ⟨r, hr, fun φ hφ => ?_⟩
  by_cases he : SameOrbit φ θ
  · rw [phaseGram_eq_iff.mpr he]
  · exact (hh φ hφ he).le

/-- A pointwise transfer, without any numerical circle theorem. -/
theorem noncut_iff [Nontrivial I] (hA : DenseGraph A) : HasNoncut A ↔ HasNonsync A := by
  constructor
  · rintro ⟨x,ha,hn⟩
    obtain ⟨θ,ht,hx⟩ := (attracts_iff_phases hA).mp ha
    refine ⟨θ,ht,fun he => hn (synchronized_family.mp ?_)⟩
    rwa [← family_eq A he]
  · rintro ⟨θ,ht,hn⟩
    let x := mask A (switchGram (fun _ => 1) (phaseGram (fun i => θ i / 2)))
    have hx : x ∈ family A θ := ⟨fun _ => 1, fun _ => one_pow _, rfl⟩
    exact ⟨x, attracts_of_family hA ht hx, fun hc =>
      hn (orbit_of_shared_point hA ht hx (synchronized_family.mpr hc))⟩

end Graph

/-- Upper input from the circle problem. All local minima synchronize. -/
def CircleUpper (μ : ℝ) : Prop :=
  ∀ {I : Type} [Fintype I] [Nontrivial I] (A : I → I → ℝ), SimpleOn A → μ ≤ density A →
    ∀ θ, IsLocalMin (fun φ => phaseEnergy A (phaseGram φ)) θ → SameOrbit θ 0

/-- Lower input from the circle problem. Strict nonsynchronous examples
exist within every positive density gap and above every size bound. -/
def CircleLower (μ : ℝ) : Prop :=
  ∀ ε > 0, ∀ N : ℕ, ∃ (I : Type) (_ : Fintype I) (_ : Nontrivial I) (A : I → I → ℝ),
    N ≤ Fintype.card I ∧ SimpleOn A ∧ μ - ε < density A ∧ HasNonsync A

/-- All minimum-degree ratios of simple graphs with a noncut attractor
and at least N vertices. The graph always has at least two vertices. -/
def noncutDensities (N : ℕ) : Set ℝ :=
  {d | ∃ (I : Type) (_ : Fintype I) (_ : Nontrivial I) (A : I → I → ℝ),
    N ≤ Fintype.card I ∧ SimpleOn A ∧ density A = d ∧ HasNoncut A}

def OnlyCutsAbove (μ : ℝ) : Prop :=
  ∀ {I : Type} [Fintype I] [Nontrivial I] (A : I → I → ℝ), SimpleOn A → μ ≤ density A →
    ∀ x, Attracts (elliptope A) score x → IsCut A x

theorem upper_transfer {μ : ℝ} (hμ : 11 / 16 ≤ μ) (hu : CircleUpper μ) :
    OnlyCutsAbove μ := by
  intro I _ _ A hs hd x ha
  by_contra hn
  obtain ⟨θ,ht,hnθ⟩ := (noncut_iff (hs.dense (hμ.trans hd))).mp ⟨x,ha,hn⟩
  exact hnθ (hu A hs hd θ ht.local_min)

theorem lower_transfer {μ : ℝ} (hμ : 11 / 16 < μ) (hl : CircleLower μ) :
    ∀ ε > 0, ∀ N : ℕ, ∃ d ∈ noncutDensities N, μ - ε < d := by
  intro ε hε N
  let η := min ε (μ - 11 / 16)
  have hη : 0 < η := lt_min hε (sub_pos.mpr hμ)
  obtain ⟨I,f,t,A,hn,hs,hd,ht⟩ := hl η hη N
  have hdense : 11 / 16 ≤ density A := by
    linarith only [hd, show η ≤ μ - 11 / 16 from min_le_right _ _]
  exact ⟨density A, ⟨I,f,t,A,hn,hs,rfl,(noncut_iff (hs.dense hdense)).mpr ht⟩,
    lt_of_le_of_lt (sub_le_sub_left (min_le_left _ _) _) hd⟩

/-- The same supremum holds even after removing every graph below a fixed size. -/
theorem sharp_transfer {μ : ℝ} (hμ : 11 / 16 < μ) (hu : CircleUpper μ)
    (hl : CircleLower μ) (N : ℕ) :
    IsLUB (noncutDensities N) μ ∧ sSup (noncutDensities N) = μ := by
  have h : IsLUB (noncutDensities N) μ := by
    constructor
    · rintro d ⟨I,f,t,A,_,hs,rfl,x,ha,hn⟩
      exact le_of_not_ge fun hd => hn (upper_transfer hμ.le hu A hs hd x ha)
    · intro b hb
      by_contra! hlt
      obtain ⟨d,hd,h⟩ := lower_transfer hμ hl (μ - b) (sub_pos.mpr hlt) N
      linarith only [h, show d ≤ b from hb hd]
  obtain ⟨d,hd,_⟩ := lower_transfer hμ hl 1 one_pos N
  exact ⟨h,h.csSup_eq ⟨d,hd⟩⟩

/-- Corollary 2 as stated in the paper, conditional on the two circle
results. The exact algebraic identification and the comparison with 11/16
are checked in this project. -/
theorem corollary2 {q : ℝ} (hq : 0 < q) (hp : octic q = 0)
    (hu : CircleUpper (constant q)) (hl : CircleLower (constant q)) :
    OnlyCutsAbove (constant q) ∧
    (∀ ε > 0, ∀ N : ℕ, ∃ d ∈ noncutDensities N, constant q - ε < d) ∧
    (∀ N : ℕ, IsLUB (noncutDensities N) (constant q) ∧
      sSup (noncutDensities N) = constant q) :=
  ⟨upper_transfer (constant_gt hq hp).le hu, lower_transfer (constant_gt hq hp) hl,
    sharp_transfer (constant_gt hq hp) hu hl⟩

end Elliptope

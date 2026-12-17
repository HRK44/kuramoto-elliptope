import Elliptope.Angles

/-!
# Local phase coordinates and strictness modulo symmetry

Every planar Gram matrix can be represented by phases in a compact cube.
For a fixed phase vector, the representatives whose entire orbit misses a
given open ball form a closed subset of that cube. The image of this subset
is compact, so nearby Gram matrices admit representatives inside the ball.
This also covers a synchronized configuration, where reflection fixes the orbit.
-/

open Real Set

noncomputable section
namespace Elliptope

variable {I : Type}

lemma phaseGram_cont : Continuous (phaseGram (I := I)) := by
  unfold phaseGram
  fun_prop

variable [Nonempty I]

/-- Representatives can always be chosen with every phase in [0, 2π]. -/
lemma planar_phase_cube {C : I → I → ℝ} (hc : C ∈ Planar I) :
    ∃ φ ∈ Icc (fun _ : I => (0 : ℝ)) (fun _ => 2 * π), phaseGram φ = C := by
  obtain ⟨ψ, rfl⟩ := (planar_iff_phaseGram C).mp hc
  choose n hn using fun i => (existsUnique_sub_zsmul_mem_Ico two_pi_pos (ψ i) 0).exists
  simp only [zsmul_eq_mul, zero_add] at hn
  refine ⟨fun i => ψ i - n i * (2 * π), ⟨fun i => (hn i).1, fun i => (hn i).2.le⟩, ?_⟩
  apply Eq.symm
  exact phaseGram_eq_iff.mpr ⟨0, 1, by simp, n, fun i => by ring⟩

variable [Fintype I]

/-- A sufficiently small change of the planar Gram matrix can be lifted to a
small change of any chosen real representative of the initial phases. -/
theorem phaseGram_local_lift (θ : I → ℝ) {ε : ℝ} (hε : 0 < ε) :
    ∃ δ > 0, ∀ C ∈ Planar I, dist C (phaseGram θ) < δ →
      ∃ φ, phaseGram φ = C ∧ dist φ θ < ε := by
  let cube := Icc (fun _ : I => (0 : ℝ)) (fun _ => 2 * π)
  let far := {φ : I → ℝ | ∀ t s : ℝ, ∀ n : I → ℤ, s^2 = 1 →
    ε ≤ dist (fun i => t + s * φ i + n i * (2 * π)) θ}
  have hfar : IsClosed far := by
    simp only [far, setOf_forall]
    exact isClosed_iInter fun t => isClosed_iInter fun s => isClosed_iInter fun n =>
      isClosed_iInter fun _ => isClosed_le continuous_const (by fun_prop)
  have hcompact : IsCompact (phaseGram '' (cube ∩ far)) :=
    (isCompact_Icc.inter_right hfar).image phaseGram_cont
  have hout : phaseGram θ ∈ (phaseGram '' (cube ∩ far))ᶜ := by
    rintro ⟨φ, ⟨_, hf⟩, he⟩
    obtain ⟨t, s, hs, n, hn⟩ := phaseGram_eq_iff.mp he.symm
    have h := hf t s n hs
    rw [← funext hn, dist_self] at h
    exact (not_le.mpr hε) h
  obtain ⟨δ, hδ, hball⟩ := Metric.isOpen_iff.mp hcompact.isClosed.isOpen_compl _ hout
  refine ⟨δ, hδ, fun C hc hd => ?_⟩
  obtain ⟨φ, hφ, he⟩ := planar_phase_cube hc
  by_contra h
  apply hball (Metric.mem_ball.mpr hd)
  refine ⟨φ, ⟨hφ, fun t s n hs => le_of_not_gt fun hlt => ?_⟩, he⟩
  exact h ⟨fun i => t + s * φ i + n i * (2 * π),
    (phaseGram_eq_iff.mpr ⟨t, s, hs, n, fun _ => rfl⟩).trans he, hlt⟩

/-- The strict maximum on the planar Gram space is exactly strict minimality
of the energy for nearby real phases outside the symmetry orbit. See
`phaseGram_eq_iff` for the description by rotations, reflection and full turns. -/
theorem strict_phase_iff (A : I → I → ℝ) (θ : I → ℝ) :
    StrictMaxOn (Planar I) (fun D => -phaseEnergy A D) (phaseGram θ) ↔
      ∃ ε > 0, ∀ φ : I → ℝ, dist φ θ < ε → phaseGram φ ≠ phaseGram θ →
        phaseEnergy A (phaseGram θ) < phaseEnergy A (phaseGram φ) := by
  constructor
  · rintro ⟨_, δ, hδ, h⟩
    obtain ⟨ε, hε, hcont⟩ := Metric.continuousAt_iff.mp
      (phaseGram_cont.continuousAt (x := θ)) δ hδ
    exact ⟨ε, hε, fun φ hd he =>
      neg_lt_neg_iff.mp (h _ (phaseGram_planar φ) (hcont hd) he)⟩
  · rintro ⟨ε, hε, h⟩
    obtain ⟨δ, hδ, hlift⟩ := phaseGram_local_lift θ hε
    refine ⟨phaseGram_planar θ, δ, hδ, fun C hc hd he => ?_⟩
    obtain ⟨φ, rfl, hφ⟩ := hlift C hc hd
    exact neg_lt_neg (h φ hφ he)

end Elliptope

import Elliptope.Basic
import Elliptope.Iteration
import Elliptope.Lift
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse

/-!
# Angle doubling on planar Gram matrices

The phase Gram matrix records exactly the orbit under simultaneous rotations
and reflections, with phases taken modulo full turns. Doubling is surjective
on planar Gram matrices. Its fibers consist of independent sign changes at
the vertices. Compactness and the finite ambiguity give the equivalence of
strict local extrema.
-/

open Filter Topology Real

noncomputable section

namespace Elliptope

variable {I : Type}

/-- Cosines of all pairwise phase differences, including nonedges. -/
def phaseGram (θ : I → ℝ) : I → I → ℝ := fun i j => cos (θ i - θ j)

/-- The sum over ordered pairs counts each undirected edge twice. -/
def phaseEnergy [Fintype I] (A C : I → I → ℝ) : ℝ :=
  ∑ i, ∑ j, A i j * (1 - C i j)

def doubleGram (C : I → I → ℝ) : I → I → ℝ := fun i j => 2 * C i j ^ 2 - 1

def switchGram (s : I → ℝ) (C : I → I → ℝ) : I → I → ℝ :=
  fun i j => s i * s j * C i j

private lemma exists_angle {x y : ℝ} (h : x * x + y * y = 1) :
    ∃ θ : ℝ, cos θ = x ∧ sin θ = y := by
  have hc := cos_arccos (x := x) (by nlinarith) (by nlinarith)
  have hs : sin (arccos x) = |y| := by
    rw [sin_arccos, show 1 - x ^ 2 = y ^ 2 by nlinarith, sqrt_sq_eq_abs]
  rcases le_total 0 y with hy | hy
  · exact ⟨arccos x, hc, hs.trans (abs_of_nonneg hy)⟩
  · exact ⟨-arccos x, by rw [cos_neg, hc], by rw [sin_neg, hs, abs_of_nonpos hy, neg_neg]⟩

lemma phaseGram_planar (θ : I → ℝ) : phaseGram θ ∈ Planar I := by
  refine ⟨fun i => ![cos (θ i), sin (θ i)], fun i => ?_, ?_⟩
  · simpa [dotProduct, Fin.sum_univ_two, sq] using cos_sq_add_sin_sq (θ i)
  · funext i j
    simp [gramOf, phaseGram, dotProduct, Fin.sum_univ_two, cos_sub]

lemma planar_iff_phaseGram (C : I → I → ℝ) :
    C ∈ Planar I ↔ ∃ θ, phaseGram θ = C := by
  constructor
  · rintro ⟨X, hX, rfl⟩
    have h (i : I) : X i 0 * X i 0 + X i 1 * X i 1 = 1 := by
      simpa only [dotProduct, Fin.sum_univ_two] using (show X i ⬝ᵥ X i = 1 from hX i)
    choose θ hc hs using fun i => exists_angle (h i)
    refine ⟨θ, ?_⟩
    funext i j
    simp only [phaseGram, cos_sub, hc, hs, gramOf, dotProduct, Fin.sum_univ_two]
  · rintro ⟨θ, rfl⟩
    exact phaseGram_planar θ

lemma double_phaseGram (θ : I → ℝ) :
    doubleGram (phaseGram θ) = phaseGram (fun i => 2 * θ i) := by
  funext i j
  simp only [doubleGram, phaseGram, ← mul_sub, cos_two_mul]

lemma half_phaseGram (θ : I → ℝ) :
    doubleGram (phaseGram (fun i => θ i / 2)) = phaseGram θ := by
  rw [double_phaseGram]
  congr 1
  funext i
  ring

lemma double_planar {C : I → I → ℝ} (hc : C ∈ Planar I) : doubleGram C ∈ Planar I := by
  obtain ⟨θ, rfl⟩ := (planar_iff_phaseGram _).mp hc
  rw [double_phaseGram]
  exact phaseGram_planar _

lemma switch_planar {s : I → ℝ} {C : I → I → ℝ}
    (hs : ∀ i, s i ^ 2 = 1) (hc : C ∈ Planar I) : switchGram s C ∈ Planar I := by
  obtain ⟨X, hX, rfl⟩ := hc
  refine ⟨fun i => s i • X i, fun i => ?_, ?_⟩
  · rw [smul_dotProduct, dotProduct_smul, smul_eq_mul, smul_eq_mul, ← mul_assoc,
      ← sq, hs, one_mul]
    exact hX i
  · funext i j
    simp only [gramOf, switchGram, smul_dotProduct, dotProduct_smul, smul_eq_mul, mul_assoc, mul_left_comm]

lemma double_switch {s : I → ℝ} (hs : ∀ i, s i ^ 2 = 1) (C : I → I → ℝ) :
    doubleGram (switchGram s C) = doubleGram C := by
  funext i j
  simp only [doubleGram, switchGram, mul_pow, hs, one_mul]

private lemma outer_eq {f g : I → ℝ} (h : ∀ i j, f i * f j = g i * g j) :
    (∀ i, f i = g i) ∨ (∀ i, f i = -g i) := by
  have hsq (i : I) : f i = g i ∨ f i = -g i :=
    sq_eq_sq_iff_eq_or_eq_neg.mp (by simpa only [sq] using h i i)
  by_cases hg : ∀ i, g i = 0
  · left
    intro i
    simpa [hg] using hsq i
  push_neg at hg
  obtain ⟨k, hk⟩ := hg
  rcases hsq k with he | he
  · left
    intro i
    exact mul_left_cancel₀ hk (by simpa only [he] using h k i)
  · right
    intro i
    apply mul_left_cancel₀ hk
    have hi := h k i
    rw [he, neg_mul] at hi
    rw [mul_neg, ← hi, neg_neg]

private lemma cos_sign {ε : ℝ} (hε : ε ^ 2 = 1) (x : ℝ) : cos (ε * x) = cos x := by
  rcases sq_eq_one_iff.mp hε with rfl | rfl <;> simp

/-- Equality of Gram matrices is exactly equality of phase orbits. The
common sign allows a reflection and the integer shifts record full turns. -/
lemma phaseGram_eq_iff [Nonempty I] {θ φ : I → ℝ} :
    phaseGram θ = phaseGram φ ↔
      ∃ t ε : ℝ, ε ^ 2 = 1 ∧ ∃ n : I → ℤ, ∀ i, θ i = t + ε * φ i + n i * (2 * π) := by
  constructor
  · intro h
    let a : I := Classical.arbitrary I
    let α := fun i => θ i - θ a
    let β := fun i => φ i - φ a
    have hc (i : I) : cos (α i) = cos (β i) := congrFun (congrFun h i) a
    have hs (i j : I) : sin (α i) * sin (α j) = sin (β i) * sin (β j) := by
      have hij : cos (α i - α j) = cos (β i - β j) := by
        simp only [α, β, sub_sub_sub_cancel_right]
        exact congrFun (congrFun h i) j
      rw [cos_sub (α i) (α j), cos_sub (β i) (β j), hc i, hc j] at hij
      exact add_left_cancel hij
    have horient : ∃ ε : ℝ, ε ^ 2 = 1 ∧ ∀ i, cos (α i - ε * β i) = 1 := by
      rcases outer_eq hs with he | he
      · refine ⟨1, by norm_num, fun i => ?_⟩
        rw [one_mul, cos_sub, hc, he, ← sq, ← sq, cos_sq_add_sin_sq]
      · refine ⟨-1, by norm_num, fun i => ?_⟩
        rw [neg_one_mul, cos_sub, hc, he, cos_neg, sin_neg, neg_mul_neg,
          ← sq, ← sq, cos_sq_add_sin_sq]
    obtain ⟨ε, hε, he⟩ := horient
    choose n hn using fun i => (cos_eq_one_iff _).mp (he i)
    refine ⟨θ a - ε * φ a, ε, hε, n, fun i => ?_⟩
    rw [hn]
    unfold α β
    ring
  · rintro ⟨t, ε, hε, n, hn⟩
    funext i j
    unfold phaseGram
    rw [hn i, hn j, show t + ε * φ i + n i * (2 * π) - (t + ε * φ j + n j * (2 * π)) =
      ε * (φ i - φ j) + n i * (2 * π) - n j * (2 * π) by ring]
    rw [cos_sub_int_mul_two_pi, cos_add_int_mul_two_pi, cos_sign hε]

/-- All half-angle representatives of an orbit are obtained by vertex signs. -/
lemma double_fiber [Nonempty I] {C D : I → I → ℝ}
    (hc : C ∈ Planar I) (hd : D ∈ Planar I) :
    doubleGram D = doubleGram C ↔
      ∃ s : I → ℝ, (∀ i, s i ^ 2 = 1) ∧ D = switchGram s C := by
  constructor
  · obtain ⟨θ, rfl⟩ := (planar_iff_phaseGram _).mp hc
    obtain ⟨φ, rfl⟩ := (planar_iff_phaseGram _).mp hd
    rw [double_phaseGram, double_phaseGram, phaseGram_eq_iff]
    rintro ⟨t, ε, hε, n, hn⟩
    refine ⟨fun i => (-1 : ℝ) ^ (n i), fun i => ?_, ?_⟩
    · rw [← zpow_natCast, ← zpow_mul, mul_comm, zpow_mul, zpow_natCast]
      norm_num
    funext i j
    have hdiff : φ i - φ j = ε * (θ i - θ j) + n i * π - n j * π := by
      linarith only [hn i, hn j]
    simp only [phaseGram, switchGram, hdiff, cos_sub_int_mul_pi, cos_add_int_mul_pi,
      cos_sign hε]
    ring
  · rintro ⟨s, hs, rfl⟩
    exact double_switch hs _

lemma double_image (I : Type) : doubleGram '' Planar I = Planar I := by
  ext C
  constructor
  · rintro ⟨X, hX, rfl⟩
    exact double_planar hX
  · intro hc
    obtain ⟨θ, rfl⟩ := (planar_iff_phaseGram _).mp hc
    exact ⟨_, phaseGram_planar _, half_phaseGram θ⟩

lemma double_cont : Continuous (doubleGram (I := I)) := by
  unfold doubleGram
  fun_prop

lemma switch_cont (s : I → ℝ) : Continuous (switchGram s) := by
  unfold switchGram
  fun_prop

lemma switch_switch {s : I → ℝ} (hs : ∀ i, s i ^ 2 = 1) (C : I → I → ℝ) :
    switchGram s (switchGram s C) = C := by
  funext i j
  simp only [switchGram, ← mul_assoc (s i * s j) (s i * s j), ← sq, mul_pow, hs, one_pow, one_mul]

variable [Fintype I]

lemma double_energy (A C : I → I → ℝ) :
    phaseEnergy A (doubleGram C) = 2 * (∑ i, ∑ j, A i j) - 2 * value A C := by
  unfold phaseEnergy doubleGram value
  simp only [Finset.mul_sum, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  ring

private lemma double_lt {A C D : I → I → ℝ} :
    -phaseEnergy A (doubleGram D) < -phaseEnergy A (doubleGram C) ↔
      value A D < value A C := by
  rw [double_energy, double_energy]
  constructor <;> intro h <;> linarith

private lemma double_finite (C : I → I → ℝ) :
    {D | doubleGram D = doubleGram C}.Finite := by
  let T := fun i j => ({C i j, -C i j} : Set ℝ)
  have hf : ∀ i j, (T i j).Finite := fun i j => (Set.finite_singleton _).insert _
  refine (Set.Finite.pi fun i => Set.Finite.pi (hf i)).subset ?_
  intro D hd i _ j _
  have hij : 2 * (D i j) ^ 2 - 1 = 2 * (C i j) ^ 2 - 1 := congrFun (congrFun hd i) j
  exact sq_eq_sq_iff_eq_or_eq_neg.mp (by linarith)

/-- Doubling takes a strict local maximum of the squared Gram objective to
a strict local minimum of the phase energy on the orbit space, and conversely. -/
theorem double_strict [Nonempty I] {A C : I → I → ℝ} (hc : C ∈ Planar I) :
    StrictMaxOn (Planar I) (value A) C ↔
      StrictMaxOn (Planar I) (fun D => -phaseEnergy A D) (doubleGram C) := by
  constructor
  · rintro ⟨_, r, hr, hm⟩
    rw [← double_image I]
    have hk : IsCompact (Planar I) := (frames_compact I (Fin 2)).image gram_cont
    refine strictMaxOn_image hk double_cont ⟨C, hc, rfl⟩ fun D hd he => ?_
    obtain ⟨s, hs, hsD⟩ := (double_fiber hd hc).mp he.symm
    have ht : Tendsto (switchGram s) (𝓝 D) (𝓝 C) := by
      rw [hsD]
      exact (switch_cont s).tendsto D
    filter_upwards [Metric.tendsto_nhds.mp ht r hr] with E hnear hE hne
    have hdiff : switchGram s E ≠ C := fun h => hne <|
      (double_switch hs E).symm.trans (congrArg doubleGram h)
    have h := double_lt (A := A) |>.mpr (hm _ (switch_planar hs hE) hnear hdiff)
    rwa [double_switch hs] at h
  · rintro ⟨_, r, hr, hm⟩
    let S := {D | doubleGram D = doubleGram C} \ {C}
    have hS : S.Finite := (double_finite C).diff
    have hnear : ∀ᶠ D in 𝓝 C, D ∉ S := hS.isClosed.isOpen_compl.mem_nhds fun h => h.2 rfl
    obtain ⟨ρ, hρ, hclose⟩ := Metric.eventually_nhds_iff.mp
      (hnear.and (Metric.tendsto_nhds.mp (double_cont.tendsto C) r hr))
    refine ⟨hc, ρ, hρ, fun D hD hd hne => ?_⟩
    obtain ⟨hdiff, hdist⟩ := hclose hd
    exact double_lt.mp (hm _ (double_planar hD) hdist (fun he => hdiff ⟨he, hne⟩))

end Elliptope

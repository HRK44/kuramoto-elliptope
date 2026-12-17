import Elliptope.Attraction

/-!
# From masked matrices to undirected edge vectors

Store exactly one coordinate for each edge. On the feasible set the omitted
entries are either constant or duplicates, so restriction preserves the sup
distance. The score is an affine function of the edge dot product with positive
slope. Consequently all maximizing steps, including every tie, correspond in
both directions.
-/

open Filter Topology

namespace Elliptope

variable {I : Type}

/-- The undirected edges, each indexed by its increasing pair of endpoints. -/
abbrev Edge [LinearOrder I] (A : I → I → ℝ) :=
  {p : I × I // p.1 < p.2 ∧ A p.1 p.2 = 1}

/-- Restriction to the visible, strictly upper triangular entries. -/
def edgeVector [LinearOrder I] (A x : I → I → ℝ) : Edge A → ℝ :=
  fun e => x e.val.1 e.val.2

/-- The graph elliptope in the original edge coordinates. -/
def edgeElliptope [LinearOrder I] [Fintype I] (A : I → I → ℝ) : Set (Edge A → ℝ) :=
  edgeVector A '' Corr I

variable [Fintype I] {A x y : I → I → ℝ}

private theorem feasible_entries (hA : DenseGraph A) (hx : x ∈ elliptope A) :
    (∀ i, x i i = 1) ∧ (∀ i j, x i j = x j i) ∧
      (∀ i j, A i j ≠ 1 → x i j = 0) := by
  obtain ⟨C, hC, rfl⟩ := hx
  obtain ⟨X, _, rfl⟩ := corr_orth hC
  refine ⟨fun i => ?_, fun i j => ?_, fun i j hn => ?_⟩
  · simp [mask, hA.diag, hC.2]
  · simp only [mask, gramOf, hA.symm i j, dotProduct_comm (X i) (X j)]
  · simp [mask, (hA.binary i j).resolve_right hn]

variable [LinearOrder I]

omit [Fintype I] in
@[simp] theorem edgeVector_mask (A C : I → I → ℝ) :
    edgeVector A (mask A C) = edgeVector A C := by
  ext e
  simp [edgeVector, mask, e.property.2]

theorem edgeVector_maps (A : I → I → ℝ) :
    Set.MapsTo (edgeVector A) (elliptope A) (edgeElliptope A) := by
  rintro _ ⟨C, hC, rfl⟩
  exact ⟨C, hC, (edgeVector_mask A C).symm⟩

theorem edgeVector_surj (A : I → I → ℝ) :
    Set.SurjOn (edgeVector A) (elliptope A) (edgeElliptope A) := by
  rintro _ ⟨C, hC, rfl⟩
  exact ⟨_, ⟨C, hC, rfl⟩, edgeVector_mask A C⟩

/-- Both finite function spaces use the sup metric. Removing repeated
coordinates and constant entries preserves distances, even for no edges. -/
theorem dist_edgeVector (hA : DenseGraph A) (hx : x ∈ elliptope A)
    (hy : y ∈ elliptope A) : dist (edgeVector A x) (edgeVector A y) = dist x y := by
  obtain ⟨hxd, hxs, hxz⟩ := feasible_entries hA hx
  obtain ⟨hyd, hys, hyz⟩ := feasible_entries hA hy
  apply le_antisymm
  · refine (dist_pi_le_iff dist_nonneg).mpr fun e => ?_
    exact (dist_le_pi_dist (x e.val.1) (y e.val.1) e.val.2).trans (dist_le_pi_dist x y e.val.1)
  · have upper (i j : I) (hij : i < j) :
        dist (x i j) (y i j) ≤ dist (edgeVector A x) (edgeVector A y) := by
      by_cases he : A i j = 1
      · exact dist_le_pi_dist (edgeVector A x) (edgeVector A y) ⟨(i, j), hij, he⟩
      · rw [hxz i j he, hyz i j he, dist_self]
        exact dist_nonneg
    refine (dist_pi_le_iff dist_nonneg).mpr fun i => (dist_pi_le_iff dist_nonneg).mpr fun j => ?_
    rcases lt_trichotomy i j with hij | rfl | hji
    · exact upper i j hij
    · rw [hxd, hyd, dist_self]
      exact dist_nonneg
    · rw [hxs i j, hys i j]
      exact upper j i hji

/-- Each feasible edge vector has exactly one masked matrix. -/
theorem edgeVector_bijOn (hA : DenseGraph A) :
    Set.BijOn (edgeVector A) (elliptope A) (edgeElliptope A) := by
  refine ⟨edgeVector_maps A, fun _ hx _ hy he => ?_, edgeVector_surj A⟩
  rw [← dist_eq_zero, ← dist_edgeVector hA hx hy, he, dist_self]

/-- The diagonal contributes `card I`, and each undirected edge contributes
twice its product of coordinates. -/
theorem score_eq_edge_dot (hA : DenseGraph A) (hx : x ∈ elliptope A)
    (hy : y ∈ elliptope A) :
    score x y = (Fintype.card I : ℝ) + 2 * (edgeVector A x ⬝ᵥ edgeVector A y) := by
  obtain ⟨hxd, hxs, hxz⟩ := feasible_entries hA hx
  obtain ⟨hyd, hys, _⟩ := feasible_entries hA hy
  let t := fun i j => if i < j ∧ A i j = 1 then x i j * y i j else 0
  have hdot : ∑ i, ∑ j, t i j = edgeVector A x ⬝ᵥ edgeVector A y := by
    rw [← Fintype.sum_prod_type' t]
    let p := fun q : I × I => q.1 < q.2 ∧ A q.1 q.2 = 1
    let f := fun q : I × I => x q.1 q.2 * y q.1 q.2
    exact (Finset.sum_filter (s := Finset.univ) p f).symm.trans
      (Finset.sum_subtype (Finset.univ.filter p) (p := p) (by simp) f)
  have hsplit (i j : I) :
      x i j * y i j = (if i = j then 1 else 0) + (t i j + t j i) := by
    rcases lt_trichotomy i j with hij | rfl | hji
    · by_cases he : A i j = 1
      · simp [t, hij, hij.ne, not_lt_of_ge hij.le, he]
      · simp [t, hij.ne, not_lt_of_ge hij.le, he, hxz i j he]
    · simp [t, hxd, hyd]
    · rw [hxs i j, hys i j]
      by_cases he : A j i = 1
      · simp [t, hji, hji.ne', not_lt_of_ge hji.le, he]
      · simp [t, hji.ne', not_lt_of_ge hji.le, he, hxz j i he]
  simp only [score, hsplit, Finset.sum_add_distrib]
  rw [Finset.sum_comm (f := fun i j => t j i), hdot, two_mul]
  simp

/-- The two representations have exactly the same ties. -/
theorem isStep_iff_edges (hA : DenseGraph A) (hx : x ∈ elliptope A)
    (hy : y ∈ elliptope A) :
    IsStep (elliptope A) score x y ↔
      IsStep (edgeElliptope A) dotProduct (edgeVector A x) (edgeVector A y) := by
  have hle (z) (hz : z ∈ elliptope A) :
      score x z ≤ score x y ↔
        edgeVector A x ⬝ᵥ edgeVector A z ≤ edgeVector A x ⬝ᵥ edgeVector A y := by
    rw [score_eq_edge_dot hA hx hz, score_eq_edge_dot hA hx hy]
    constructor <;> intro h <;> linarith
  constructor
  · intro hs
    refine ⟨edgeVector_maps A hy, fun e he => ?_⟩
    obtain ⟨z, hz, rfl⟩ := edgeVector_surj A he
    exact (hle z hz).mp (hs.2 z hz)
  · intro hs
    exact ⟨hy, fun z hz => (hle z hz).mpr (hs.2 _ (edgeVector_maps A hz))⟩

private theorem trajectory_feasible {X : Type} {K : Set X} {s : X → X → ℝ}
    {u : ℕ → X} (h₀ : u 0 ∈ K) (hs : ∀ n, IsStep K s (u n) (u (n + 1))) :
    ∀ n, u n ∈ K
  | 0 => h₀
  | n + 1 => (hs n).1

/-- Transport all trajectories across a distance-preserving bijection on
feasible points which preserves admissible steps in both directions. -/
private theorem attracts_transport {X Y : Type} [MetricSpace X] [MetricSpace Y]
    {K : Set X} {L : Set Y} {s : X → X → ℝ} {t : Y → Y → ℝ} {f : X → Y} {a : X}
    (ha : a ∈ K) (hf : Set.BijOn f K L)
    (hd : ∀ x ∈ K, ∀ y ∈ K, dist (f x) (f y) = dist x y)
    (hs : ∀ x ∈ K, ∀ y ∈ K, IsStep K s x y ↔ IsStep L t (f x) (f y)) :
    Attracts K s a ↔ Attracts L t (f a) := by
  have hlim (u : ℕ → X) (hu : ∀ n, u n ∈ K) :
      Tendsto u atTop (𝓝 a) ↔ Tendsto (f ∘ u) atTop (𝓝 (f a)) := by
    simp only [Metric.tendsto_nhds, Function.comp_apply, fun n => hd _ (hu n) _ ha]
  constructor
  · rintro ⟨hfix, r, hr, hconv⟩
    refine ⟨(hs _ ha _ ha).mp hfix, r, hr, fun u h₀ hdist hstep => ?_⟩
    choose v hv he using fun n => hf.surjOn (trajectory_feasible h₀ hstep n)
    have hd₀ : dist (v 0) a < r := by
      rw [← hd _ (hv 0) _ ha, he]
      exact hdist
    have hstep' (n : ℕ) : IsStep K s (v n) (v (n + 1)) := by
      apply (hs _ (hv n) _ (hv (n + 1))).mpr
      rw [he, he]
      exact hstep n
    rw [← (show f ∘ v = u from funext he)]
    exact (hlim v hv).mp (hconv v (hv 0) hd₀ hstep')
  · rintro ⟨hfix, r, hr, hconv⟩
    refine ⟨(hs _ ha _ ha).mpr hfix, r, hr, fun u h₀ hdist hstep => ?_⟩
    have hu := trajectory_feasible h₀ hstep
    apply (hlim u hu).mpr
    refine hconv (f ∘ u) (hf.mapsTo h₀) ?_ (fun n =>
      (hs _ (hu n) _ (hu (n + 1))).mp (hstep n))
    rwa [Function.comp_apply, hd _ h₀ _ ha]

/-- Attraction in masked matrix coordinates is exactly attraction in the
original dot-product iteration on undirected edge vectors. -/
theorem attracts_iff_edges (hA : DenseGraph A) (hx : x ∈ elliptope A) :
    Attracts (elliptope A) score x ↔
      Attracts (edgeElliptope A) dotProduct (edgeVector A x) :=
  attracts_transport hx (edgeVector_bijOn hA) (fun _ hu _ hv => dist_edgeVector hA hu hv)
    (fun _ hu _ hv => isStep_iff_edges hA hu hv)

/-- The strict local maximum characterization, stated entirely in the original
edge coordinates. No feasibility assumption is needed on the proposed point. -/
theorem edge_attracts_iff (hA : DenseGraph A) {e : Edge A → ℝ} :
    Attracts (edgeElliptope A) dotProduct e ↔
      StrictMaxOn (edgeElliptope A) (fun u => u ⬝ᵥ u) e := by
  by_cases he : e ∈ edgeElliptope A
  · obtain ⟨x, hx, rfl⟩ := edgeVector_surj A he
    rw [← attracts_iff_edges hA hx, attracts_iff hA]
    have hlt (y) (hy : y ∈ elliptope A) :
        score y y < score x x ↔
          edgeVector A y ⬝ᵥ edgeVector A y < edgeVector A x ⬝ᵥ edgeVector A x := by
      rw [score_eq_edge_dot hA hy hy, score_eq_edge_dot hA hx hx]
      constructor <;> intro h <;> linarith
    constructor
    · rintro ⟨_, r, hr, hmax⟩
      refine ⟨he, r, hr, fun d hd hdist hne => ?_⟩
      obtain ⟨y, hy, rfl⟩ := edgeVector_surj A hd
      rw [dist_edgeVector hA hy hx] at hdist
      exact (hlt y hy).mp (hmax y hy hdist (fun h => hne (congrArg (edgeVector A) h)))
    · rintro ⟨_, r, hr, hmax⟩
      refine ⟨hx, r, hr, fun y hy hdist hne => ?_⟩
      rw [← dist_edgeVector hA hy hx] at hdist
      exact (hlt y hy).mpr (hmax _ (edgeVector_maps A hy) hdist fun h =>
        hne ((edgeVector_bijOn hA).injOn hy hx h))
  · exact iff_of_false (fun ha => he ha.1.1) (fun hm => he hm.1)

end Elliptope

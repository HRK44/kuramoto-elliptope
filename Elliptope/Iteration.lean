import Mathlib.Topology.MetricSpace.Basic
import Mathlib.Topology.MetricSpace.Sequences
import Mathlib.Topology.Order.Compact
import Mathlib.Topology.Order.MonotoneConvergence

/-!
# Iteration by linear maximization

We assume a continuous score on a compact feasible set, strict increase of the
diagonal score on every nonconstant step, and a unique maximizing step at a
strict maximum. In the application the score is the inner product and its
diagonal is the squared norm.

We separate isolation of fixed points from the dynamical argument. Finiteness of
fixed-point values suffices for isolation at a strict maximum, even when there
are infinitely many fixed points.
-/

open Set Filter Topology

namespace Elliptope

variable {X : Type*}

/-- Every maximizer is an admissible next step, including in a tie. -/
def IsStep (K : Set X) (score : X → X → ℝ) (x y : X) : Prop :=
  y ∈ K ∧ ∀ z ∈ K, score x z ≤ score x y

variable [MetricSpace X]

/-- A strict local maximum relative to the feasible set. -/
def StrictMaxOn (K : Set X) (F : X → ℝ) (x : X) : Prop :=
  x ∈ K ∧ ∃ r > (0 : ℝ), ∀ y ∈ K, dist y x < r → y ≠ x → F y < F x

/-- No other fixed point lies sufficiently close to this fixed point. -/
def IsolatedFixed (K : Set X) (score : X → X → ℝ) (x : X) : Prop :=
  IsStep K score x x ∧ ∃ r > (0 : ℝ), ∀ y, IsStep K score y y → dist y x < r → y = x

/-- One radius works for every feasible start and every resolution of all ties. -/
def Attracts (K : Set X) (score : X → X → ℝ) (x : X) : Prop :=
  IsStep K score x x ∧ ∃ r > (0 : ℝ), ∀ u : ℕ → X, u 0 ∈ K → dist (u 0) x < r →
    (∀ n, IsStep K score (u n) (u (n + 1))) → Tendsto u atTop (𝓝 x)

variable {K : Set X} {score : X → X → ℝ} {x : X}

private theorem continuous_diagonal (hc : Continuous (Function.uncurry score)) :
    Continuous (fun a => score a a) :=
  hc.comp (continuous_id.prodMk continuous_id)

/-- Compactness makes the step relation total on a nonempty feasible set. -/
theorem exists_isStep (hK : IsCompact K) (hc : Continuous (Function.uncurry score))
    (h : K.Nonempty) (a : X) : ∃ b, IsStep K score a b := by
  have hcont : Continuous (score a) := hc.comp (continuous_const.prodMk continuous_id)
  obtain ⟨b, hb, hmax⟩ := hK.exists_isMaxOn h hcont.continuousOn
  exact ⟨b, hb, isMaxOn_iff.mp hmax⟩

/-- In particular the quantifier over trajectories in `Attracts` is nonvacuous. -/
theorem exists_trajectory (hK : IsCompact K) (hc : Continuous (Function.uncurry score))
    (hx : x ∈ K) : ∃ u : ℕ → X, u 0 = x ∧ ∀ n, IsStep K score (u n) (u (n + 1)) := by
  choose f hf using exists_isStep hK hc ⟨x, hx⟩
  refine ⟨fun n => f^[n] x, rfl, fun n => ?_⟩
  change IsStep K score (f^[n] x) (f^[n.succ] x)
  rw [Function.iterate_succ_apply']
  exact hf _

omit [MetricSpace X] in
private theorem trajectory_mem {u : ℕ → X} (h₀ : u 0 ∈ K)
    (hs : ∀ n, IsStep K score (u n) (u (n + 1))) : ∀ n, u n ∈ K
  | 0 => h₀
  | n + 1 => (hs n).1

omit [MetricSpace X] in
/-- The diagonal score never decreases along a feasible trajectory. -/
theorem trajectory_monotone
    (hi : ∀ a ∈ K, ∀ b, IsStep K score a b → b ≠ a → score a a < score b b)
    {u : ℕ → X} (h₀ : u 0 ∈ K) (hs : ∀ n, IsStep K score (u n) (u (n + 1))) :
    Monotone (fun n => score (u n) (u n)) := by
  apply monotone_nat_of_le_succ
  intro n
  by_cases he : u (n + 1) = u n
  · simp only [he, le_refl]
  exact (hi _ (trajectory_mem h₀ hs n) _ (hs n) he).le

/-- A different nearby fixed point would give a constant trajectory. -/
theorem Attracts.isolatedFixed (ha : Attracts K score x) : IsolatedFixed K score x := by
  obtain ⟨hx, r, hr, h⟩ := ha
  refine ⟨hx, r, hr, fun y hy hd => ?_⟩
  exact tendsto_nhds_unique tendsto_const_nhds (h (fun _ => y) hy.1 hd (fun _ => hy))

/-- Necessity uses neither finiteness of the fixed-point values nor uniqueness
of the maximizing step at a local maximum. -/
theorem Attracts.strictMaxOn (ha : Attracts K score x)
    (hK : IsCompact K) (hc : Continuous (Function.uncurry score))
    (hi : ∀ a ∈ K, ∀ b, IsStep K score a b → b ≠ a → score a a < score b b) :
    StrictMaxOn K (fun z => score z z) x := by
  obtain ⟨hx, r, hr, h⟩ := ha
  refine ⟨hx.1, r, hr, fun y hy hd hne => ?_⟩
  obtain ⟨u, h₀, hs⟩ := exists_trajectory hK hc hy
  subst y
  have hu := h u hy hd hs
  have hm := trajectory_monotone hi hy hs
  have hlim := ((continuous_diagonal hc).tendsto x).comp hu
  apply lt_of_not_ge
  intro hge
  -- At or above the target value, even one nonconstant step is impossible.
  have hconst : ∀ n, u n = u 0 := by
    intro n
    induction n with
    | zero => rfl
    | succ n ih =>
      have he : u (n + 1) = u n := by
        by_contra hne'
        have hlt := hi _ (trajectory_mem hy hs n) _ (hs n) hne'
        exact (not_lt_of_ge (hm.ge_of_tendsto hlim (n + 1))) <|
          (hge.trans (hm (Nat.zero_le n))).trans_lt hlt
      exact he.trans ih
  exact hne (tendsto_nhds_unique (tendsto_const_nhds.congr' (Eventually.of_forall
    (fun n => (hconst n).symm))) hu)

/-- Closedness of each comparison, together with compactness of both factors. -/
theorem isCompact_stepGraph (hK : IsCompact K) (hc : Continuous (Function.uncurry score)) :
    IsCompact {p : X × X | p.1 ∈ K ∧ IsStep K score p.1 p.2} := by
  refine (hK.prod hK).of_isClosed_subset ?_ (fun _ hp => ⟨hp.1, hp.2.1⟩)
  simp only [IsStep, setOf_and, setOf_forall]
  refine (hK.isClosed.preimage continuous_fst).inter
    ((hK.isClosed.preimage continuous_snd).inter ?_)
  exact isClosed_biInter fun _ _ =>
    isClosed_le (hc.comp (continuous_fst.prodMk continuous_const)) hc

/-- If a trajectory stays in a closed region containing at most one fixed point,
then it converges to that point. A cluster pair of successive iterates must be
a constant step, since the first coordinate already realizes the limiting score. -/
theorem tendsto_of_trapped (hK : IsCompact K) (hc : Continuous (Function.uncurry score))
    (hi : ∀ a ∈ K, ∀ b, IsStep K score a b → b ≠ a → score a a < score b b)
    {u : ℕ → X} (h₀ : u 0 ∈ K) (hs : ∀ n, IsStep K score (u n) (u (n + 1)))
    {A : Set X} (hA : IsClosed A) (hstay : ∀ n, u n ∈ A)
    (hfix : ∀ z ∈ A, IsStep K score z z → z = x) :
    Tendsto u atTop (𝓝 x) := by
  have hm := trajectory_monotone hi h₀ hs
  have hF := continuous_diagonal hc
  refine tendsto_of_subseq_tendsto fun ns hns => ?_
  let q := fun n => (u (ns n), u (ns n + 1))
  obtain ⟨⟨a, b⟩, ⟨ha, hb⟩, ms, hms, hlim⟩ :=
    (isCompact_stepGraph hK hc).tendsto_subseq (x := q) fun n =>
      ⟨trajectory_mem h₀ hs (ns n), hs (ns n)⟩
  have hub : ∀ m, score (u m) (u m) ≤ score a a := by
    intro m
    apply ge_of_tendsto ((hF.tendsto a).comp hlim.fst_nhds)
    exact ((hns.comp hms.tendsto_atTop).eventually (eventually_ge_atTop m)).mono
      (fun _ hn => hm hn)
  have hle : score b b ≤ score a a :=
    le_of_tendsto' ((hF.tendsto b).comp hlim.snd_nhds) (fun n => hub (ns (ms n) + 1))
  have he : b = a := by
    by_contra hne
    exact (not_lt_of_ge hle) (hi a ha b hb hne)
  have ham : a ∈ A := hA.mem_of_tendsto hlim.fst_nhds
    (Eventually.of_forall fun n => hstay (ns (ms n)))
  have hstep : IsStep K score a b := hb
  rw [he] at hstep
  refine ⟨ms, ?_⟩
  rw [← hfix a ham hstep]
  exact hlim.fst_nhds

/-- All steps escaping the radius-`R` ball start strictly below the score of
`x`. Compactness makes this separation uniform over the possible tie choices. -/
private theorem eventually_beats_exits (hK : IsCompact K)
    (hc : Continuous (Function.uncurry score)) {R : ℝ} (hR : 0 < R)
    (hmax : ∀ z ∈ K, dist z x ≤ R → z ≠ x → score z z < score x x)
    (hu : ∀ y, IsStep K score x y → y = x) :
    ∀ᶠ y in 𝓝 x, ∀ a ∈ K, ∀ b, IsStep K score a b → dist a x ≤ R →
      R ≤ dist b x → score a a < score y y := by
  let E := {p : X × X | p.1 ∈ K ∧ IsStep K score p.1 p.2} ∩
    {p | dist p.1 x ≤ R ∧ R ≤ dist p.2 x}
  have hE : IsCompact E := by
    apply (isCompact_stepGraph hK hc).inter_right
    exact (isClosed_le (continuous_fst.dist continuous_const) continuous_const).inter
      (isClosed_le continuous_const (continuous_snd.dist continuous_const))
  have hgap : ∀ p ∈ E, score p.1 p.1 < score x x := by
    rintro ⟨a, b⟩ ⟨⟨ha, hab⟩, had, hbd⟩
    refine hmax a ha had (fun he => ?_)
    change IsStep K score a b at hab
    change R ≤ dist b x at hbd
    rw [he] at hab
    rw [hu b hab, dist_self] at hbd
    exact hR.not_ge hbd
  have hF := continuous_diagonal hc
  have hgap' : ∀ᶠ y in 𝓝 x, ∀ p ∈ E, score p.1 p.1 < score y y := by
    refine hE.eventually_forall_of_forall_eventually fun p hp => ?_
    exact (hF.comp (continuous_fst.comp continuous_snd)).continuousAt.eventually_lt
      (hF.comp continuous_fst).continuousAt (hgap p hp)
  exact hgap'.mono fun _ h a ha b hab had hbd => h (a, b) ⟨⟨ha, hab⟩, had, hbd⟩

/-- A strict maximum with a unique maximizing step attracts as soon as it is
isolated among fixed points. -/
theorem StrictMaxOn.attracts_of_isolated (hm : StrictMaxOn K (fun z => score z z) x)
    (hK : IsCompact K) (hc : Continuous (Function.uncurry score))
    (hi : ∀ a ∈ K, ∀ b, IsStep K score a b → b ≠ a → score a a < score b b)
    (hu : ∀ y, IsStep K score x y → y = x) (hiso : IsolatedFixed K score x) :
    Attracts K score x := by
  obtain ⟨_, r, hr, hmax⟩ := hm
  obtain ⟨hx, δ, hδ, hfix⟩ := hiso
  obtain ⟨R, hR, hsmall⟩ := exists_between (lt_min hr hδ)
  have hmax' : ∀ z ∈ K, dist z x ≤ R → z ≠ x → score z z < score x x :=
    fun z hz hd => hmax z hz (hd.trans_lt (lt_min_iff.mp hsmall).1)
  obtain ⟨ρ, hρ, hgap⟩ := Metric.eventually_nhds_iff.mp
    (eventually_beats_exits hK hc hR hmax' hu)
  refine ⟨hx, min R ρ, lt_min hR hρ, fun u h₀ hd hs => ?_⟩
  have hmono := trajectory_monotone hi h₀ hs
  obtain ⟨hdR, hdρ⟩ := lt_min_iff.mp hd
  have hstay : ∀ n, dist (u n) x < R := by
    intro n
    induction n with
    | zero => exact hdR
    | succ n ih =>
      apply lt_of_not_ge
      intro hexit
      exact (not_lt_of_ge (hmono (Nat.zero_le n))) <|
        hgap hdρ _ (trajectory_mem h₀ hs n) _ (hs n) ih.le hexit
  apply tendsto_of_trapped hK hc hi h₀ hs (Metric.isClosed_closedBall (x := x) (ε := R))
    (fun n => (hstay n).le)
  exact fun z hz hzfix => hfix z hzfix
    ((Metric.mem_closedBall.mp hz).trans_lt (lt_min_iff.mp hsmall).2)

/-- The exact dynamical criterion before imposing any finiteness condition. -/
theorem attracts_iff_strictMaxOn_and_isolated
    (hK : IsCompact K) (hc : Continuous (Function.uncurry score))
    (hi : ∀ a ∈ K, ∀ b, IsStep K score a b → b ≠ a → score a a < score b b)
    (hu : StrictMaxOn K (fun z => score z z) x → ∀ y, IsStep K score x y → y = x) :
    Attracts K score x ↔ StrictMaxOn K (fun z => score z z) x ∧ IsolatedFixed K score x :=
  ⟨fun ha => ⟨ha.strictMaxOn hK hc hi, ha.isolatedFixed⟩,
    fun ⟨hm, hiso⟩ => hm.attracts_of_isolated hK hc hi (hu hm) hiso⟩

/-- Finitely many fixed-point values rule out accumulation at a strict maximum.
Continuity excludes every fixed-point value other than that of `x` near `x`,
and strictness excludes every other point with that same value. -/
theorem StrictMaxOn.isolatedFixed_of_finite (hm : StrictMaxOn K (fun z => score z z) x)
    (hc : Continuous (Function.uncurry score)) (hx : IsStep K score x x)
    (hf : ((fun z => score z z) '' {z | IsStep K score z z}).Finite) :
    IsolatedFixed K score x := by
  let S := ((fun z => score z z) '' {z | IsStep K score z z}) \ {score x x}
  have hS : S.Finite := hf.diff
  have hev : ∀ᶠ y in 𝓝 x, score y y ∉ S :=
    (hS.isClosed.isOpen_compl.preimage (continuous_diagonal hc)).mem_nhds fun h => h.2 rfl
  obtain ⟨δ, hδ, hexcl⟩ := Metric.eventually_nhds_iff.mp hev
  obtain ⟨_, r, hr, hmax⟩ := hm
  refine ⟨hx, min r δ, lt_min hr hδ, fun y hy hd => ?_⟩
  obtain ⟨hd₁, hd₂⟩ := lt_min_iff.mp hd
  by_contra hne
  exact hexcl hd₂ ⟨⟨y, hy, rfl⟩, (hmax y hy.1 hd₁ hne).ne⟩

/-- For compact maximization with strict ascent, unique response at a strict
maximum, and finitely many fixed-point values, attraction for all tie choices
is equivalent to strict local maximality of the diagonal score. -/
theorem attracts_iff_strictMaxOn
    (hK : IsCompact K) (hc : Continuous (Function.uncurry score))
    (hi : ∀ a ∈ K, ∀ b, IsStep K score a b → b ≠ a → score a a < score b b)
    (hu : StrictMaxOn K (fun z => score z z) x → ∀ y, IsStep K score x y → y = x)
    (hf : ((fun z => score z z) '' {z | IsStep K score z z}).Finite) :
    Attracts K score x ↔ StrictMaxOn K (fun z => score z z) x := by
  rw [attracts_iff_strictMaxOn_and_isolated hK hc hi hu]
  refine ⟨And.left, fun hm => ⟨hm, ?_⟩⟩
  obtain ⟨y, hy⟩ := exists_isStep hK hc ⟨x, hm.1⟩ x
  rw [hu hm y hy] at hy
  exact hm.isolatedFixed_of_finite hc hy hf

end Elliptope

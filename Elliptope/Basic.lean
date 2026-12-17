import Mathlib.Analysis.Matrix.Order
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-! Real Gram matrices and the edge-projected elliptope. We store both orientations
of each edge, together with the diagonal. This adds a constant to the score
and doubles the edge sum. Vertices can be labeled by any finite type. -/
open Matrix Filter Topology
noncomputable section
namespace Elliptope

variable {I J : Type} [Fintype I] [Fintype J]

structure DenseGraph (A : I → I → ℝ) : Prop where
  binary : ∀ i j, A i j = 0 ∨ A i j = 1
  symm : ∀ i j, A i j = A j i
  diag : ∀ i, A i i = 1
  degree : ∀ i, 11 / 16 * (Fintype.card I : ℝ) ≤ ∑ j, A i j

variable {A : I → I → ℝ}

lemma DenseGraph.nn (h : DenseGraph A) (i j : I) : 0 ≤ A i j := by
  rcases h.binary i j with e|e <;> simp [e]
lemma DenseGraph.le (h : DenseGraph A) (i j : I) : A i j ≤ 1 := by
  rcases h.binary i j with e|e <;> simp [e]

def Frames (I J : Type) [Fintype J] : Set (I → J → ℝ) := {X | ∀ i, X i ⬝ᵥ X i = 1}

def gramOf (X : I → J → ℝ) : I → I → ℝ := fun i j => X i ⬝ᵥ X j
def mask (A C : I → I → ℝ) : I → I → ℝ := fun i j => A i j * C i j
def score (x y : I → I → ℝ) : ℝ := ∑ i, ∑ j, x i j * y i j
def value (A C : I → I → ℝ) : ℝ := ∑ i, ∑ j, A i j * (C i j)^2
def Corr (I : Type) [Fintype I] : Set (I → I → ℝ) :=
  {C | (Matrix.of C).PosSemidef ∧ ∀ i, C i i = 1}
def elliptope (A : I → I → ℝ) := mask A '' Corr I
def Planar (I : Type) : Set (I → I → ℝ) := gramOf '' Frames I (Fin 2)
def Orth (X : I → J → ℝ) : Prop :=
  ∀ k l, k ≠ l → ∑ i, X i k * X i l = 0
def OrthFrames (I J : Type) [Fintype I] [Fintype J] :=
  {X : I → J → ℝ | X ∈ Frames I J ∧ Orth X}

omit [Fintype I] in
lemma gram_cont : Continuous (gramOf (I := I) (J := J)) := by
  unfold gramOf dotProduct
  fun_prop
omit [Fintype I] in
lemma mask_cont (A : I → I → ℝ) : Continuous (mask A) := by
  unfold mask; fun_prop
lemma score_cont : Continuous (Function.uncurry (score (I := I))) := by
  change Continuous fun x : (I → I → ℝ) × (I → I → ℝ) => score x.1 x.2
  unfold score; fun_prop
lemma mask_score (h : DenseGraph A) (C : I → I → ℝ) :
    score (mask A C) (mask A C) = value A C := by
  unfold score mask value
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  rcases h.binary i j with e|e <;> simp [e, sq]

omit [Fintype I] in
lemma gram_mat (X : I → J → ℝ) :
    Matrix.of (gramOf X) = Matrix.of X * (Matrix.of X)ᴴ := by
  ext i j
  simp [gramOf, Matrix.mul_apply, dotProduct]

lemma gram_corr {X : I → J → ℝ} (h : X ∈ Frames I J) : gramOf X ∈ Corr I := by
  exact ⟨by rw [gram_mat]; exact posSemidef_self_mul_conjTranspose _,h⟩

lemma gram_rank_le (X : I → J → ℝ) :
    (Matrix.of (gramOf X)).rank ≤ Fintype.card J := by
  rw [gram_mat]
  exact (Matrix.rank_mul_le_left _ _).trans (Matrix.rank_le_card_width _)

lemma frames_compact (I J : Type) [Fintype I] [Fintype J] : IsCompact (Frames I J) := by
  have hc : IsClosed (Frames I J) := by
    simp only [Frames, Set.setOf_forall]
    exact isClosed_iInter fun i => isClosed_eq (by unfold dotProduct; fun_prop) continuous_const
  refine (isCompact_Icc (a := fun _ : I => fun _ : J => (-1 : ℝ))
    (b := fun _ : I => fun _ : J => (1 : ℝ))).of_isClosed_subset hc ?_
  intro X h
  have hb (i : I) (j : J) : X i j * X i j ≤ 1 := by
    rw [← (show ∀ i, X i ⬝ᵥ X i = 1 from h) i]
    exact Finset.single_le_sum (f := fun k => X i k * X i k)
      (fun k _ => mul_self_nonneg _) (Finset.mem_univ j)
  exact ⟨fun i j => show -1 ≤ X i j by nlinarith [hb i j],
    fun i j => show X i j ≤ 1 by nlinarith [hb i j]⟩

lemma orth_compact (I J : Type) [Fintype I] [Fintype J] :
    IsCompact (OrthFrames I J) := by
  have hc : IsClosed {X : I → J → ℝ | Orth X} := by
    simp only [Orth, Set.setOf_forall]
    exact isClosed_iInter fun k => isClosed_iInter fun l => isClosed_iInter fun _ =>
      isClosed_eq (by fun_prop) continuous_const
  exact (frames_compact I J).inter_right hc

lemma corr_orth {C : I → I → ℝ} (h : C ∈ Corr I) :
    ∃ X : I → I → ℝ, X ∈ OrthFrames I I ∧ gramOf X = C := by
  classical
  have hp := h.1
  let U : Matrix I I ℝ := hp.1.eigenvectorUnitary.val
  let d := hp.1.eigenvalues
  let D : Matrix I I ℝ := diagonal (fun i => Real.sqrt (d i))
  let Y := U * D
  have hU : Uᴴ * U = 1 := unitary.coe_star_mul_self hp.1.eigenvectorUnitary
  have hD : Dᴴ = D := by ext i j; by_cases hh : i = j <;> simp [D, eq_comm, hh]
  have h2 : D * D = diagonal d := by
    unfold D
    rw [diagonal_mul_diagonal]
    exact congrArg diagonal (funext fun i => Real.mul_self_sqrt (hp.eigenvalues_nonneg i))
  have hG : Y * Yᴴ = Matrix.of C := by
    unfold Y
    rw [conjTranspose_mul, hD, ← Matrix.mul_assoc, Matrix.mul_assoc U, h2]
    simpa only [RCLike.ofReal_real_eq_id, Function.id_comp] using hp.1.spectral_theorem.symm
  have he : gramOf (fun i => Y i) = C := by
    apply Matrix.of.injective
    rw [gram_mat]
    exact hG
  have hO : Yᴴ * Y = diagonal d := by
    unfold Y
    rw [conjTranspose_mul, hD, Matrix.mul_assoc, ← Matrix.mul_assoc Uᴴ U, hU,
      Matrix.one_mul, h2]
  refine ⟨fun i => Y i, ⟨fun i => ?_,fun k l hkl => ?_⟩,he⟩
  · exact (congrFun (congrFun he i) i).trans (h.2 i)
  · have ho := congrArg (fun M : Matrix I I ℝ => M k l) hO
    simpa [Matrix.mul_apply, hkl] using ho

lemma corr_image (I : Type) [Fintype I] :
    Corr I = gramOf '' OrthFrames I I := by
  ext C
  exact ⟨corr_orth, fun ⟨_,h,e⟩ => e ▸ gram_corr h.1⟩

lemma compact_K (A : I → I → ℝ) : IsCompact (elliptope A) := by
  rw [elliptope, corr_image]
  exact ((orth_compact I I).image gram_cont).image (mask_cont A)

end Elliptope

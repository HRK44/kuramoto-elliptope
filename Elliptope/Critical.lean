import Mathlib.Analysis.Real.Hyperreal
import Mathlib.Data.Matrix.Mul
import Mathlib.RingTheory.AlgebraicIndependent.TranscendenceBasis
import Mathlib.RingTheory.Etale.Field
import Mathlib.RingTheory.Etale.Kaehler
import Mathlib.RingTheory.Kaehler.Polynomial

/-!
# Finite stationary values of the Gram objective

An infinite family of distinct stationary values would give a transcendental
stationary value in an ultrapower of the reals. A derivation sending that value
to one would differentiate each unit row into a tangent vector, contradicting
stationarity. This replaces the curve selection argument for isolating a strict
local maximum among fixed points.
-/

noncomputable section

namespace Elliptope

open Filter

section Differential

open KaehlerDifferential

/-- Extend a derivation through a formally étale algebra by base change. -/
private theorem extend_derivation (R S T : Type) [CommRing R] [CommRing S] [CommRing T]
    [Algebra R S] [Algebra R T] [Algebra S T] [IsScalarTower R S T]
    [Algebra.FormallyEtale S T] (d : Derivation R S T) :
    ∃ δ : Derivation R T T, ∀ s : S, δ (algebraMap S T s) = d s := by
  let e := tensorKaehlerEquivOfFormallyEtale R S T
  let f := d.liftKaehlerDifferential.liftBaseChange T
  refine ⟨(f.comp e.symm.toLinearMap).compDer (D R T), fun s => ?_⟩
  change f (e.symm (D R T (algebraMap S T s))) = d s
  rw [tensorKaehlerEquivOfFormallyEtale_symm_D_algebraMap, LinearMap.liftBaseChange_tmul,
      one_smul, Derivation.liftKaehlerDifferential_comp_D]

open scoped IntermediateField.algebraAdjoinAdjoin

/-- The polynomial algebra in a transcendence basis maps formally étale to
the field, by localization followed by a separable algebraic extension. -/
private theorem derivation_basis {F E ι : Type} [Field F] [Field E] [CharZero E]
    [Algebra F E] {x : ι → E} (hx : IsTranscendenceBasis F x) :
    ∃ δ : Derivation F E E, ∀ i, δ (x i) = 1 := by
  let P := MvPolynomial ι F
  let S := Algebra.adjoin F (Set.range x)
  let K := IntermediateField.adjoin F (Set.range x)
  let e : P ≃ₐ[F] S := hx.1.aevalEquiv
  letI : Algebra P K := ((algebraMap S K).comp e.toRingEquiv.toRingHom).toAlgebra
  haveI : IsFractionRing P K :=
    (IsFractionRing.isFractionRing_iff_of_base_ringEquiv (R := S) K
      e.symm.toRingEquiv).mp inferInstance
  letI : Algebra P E := (MvPolynomial.aeval (R := F) x).toAlgebra
  haveI : IsScalarTower F P E :=
    .of_algebraMap_eq fun a => ((MvPolynomial.aeval x).commutes a).symm
  haveI : IsScalarTower P K E := .of_algebraMap_eq fun p =>
    (hx.1.algebraMap_aevalEquiv p).symm
  haveI : Algebra.IsAlgebraic K E := hx.isAlgebraic_field
  haveI : Algebra.FormallyEtale P K := .of_isLocalization (nonZeroDivisors P)
  haveI : Algebra.FormallyEtale K E := .of_isSeparable K E
  haveI : Algebra.FormallyEtale P E := .comp P K E
  let d : Derivation F P E := MvPolynomial.mkDerivation F (fun _ => (1 : E))
  obtain ⟨δ, hδ⟩ := extend_derivation F P E d
  refine ⟨δ, fun i => ?_⟩
  have h : algebraMap P E (MvPolynomial.X i) = x i := MvPolynomial.aeval_X x i
  rw [← h, hδ, MvPolynomial.mkDerivation_X]

/-- A transcendental element of a field extension in characteristic zero
can be sent to one by a derivation annihilating the base field. -/
theorem exists_derivation_of_transcendental {F E : Type} [Field F] [Field E]
    [CharZero E] [Algebra F E] {x : E} (hx : Transcendental F x) :
    ∃ δ : Derivation F E E, δ x = 1 := by
  have h : AlgebraicIndepOn F id {x} :=
    (algebraicIndependent_singleton_iff (⟨x, rfl⟩ : ({x} : Set E))).mpr hx
  obtain ⟨t, ht, hb⟩ := exists_isTranscendenceBasis_superset h
  obtain ⟨δ, hδ⟩ := derivation_basis hb
  exact ⟨δ, hδ ⟨x, ht rfl⟩⟩

end Differential

section Ultraproduct

local instance : Algebra ℝ ℝ* :=
  ((Germ.coeRingHom (hyperfilter ℕ : Filter ℕ)).comp (Pi.constRingHom ℕ ℝ)).toAlgebra

private def seq : (ℕ → ℝ) →ₐ[ℝ] ℝ* where
  toRingHom := Germ.coeRingHom (hyperfilter ℕ : Filter ℕ)
  commutes' _ := rfl

private theorem seq_zero {f : ℕ → ℝ} :
    seq f = 0 ↔ ∀ᶠ n in hyperfilter ℕ, f n = 0 :=
  Germ.coe_eq (g := fun _ => (0 : ℝ))

/-- No nonzero real polynomial vanishes on an injective sequence
on an ultrafilter-large set of indices. -/
private theorem transcendental_seq {f : ℕ → ℝ} (hf : Function.Injective f) :
    Transcendental ℝ (seq f) := by
  rintro ⟨p, hp, h⟩
  rw [Polynomial.aeval_algHom_apply, Polynomial.aeval_pi_apply, seq_zero] at h
  apply ((Polynomial.finite_setOf_isRoot hp).preimage hf.injOn).notMem_hyperfilter
  exact h

private theorem finite_of_derivations_zero {s : Set ℝ}
    (h : ∀ f : ℕ → ℝ, (∀ n, f n ∈ s) → ∀ δ : Derivation ℝ ℝ* ℝ*, δ (seq f) = 0) :
    s.Finite := by
  by_contra hi
  let e := Set.Infinite.natEmbedding s hi
  let f : ℕ → ℝ := fun n => e n
  have hf : Function.Injective f := Subtype.val_injective.comp e.injective
  obtain ⟨δ, hδ⟩ := exists_derivation_of_transcendental (transcendental_seq hf)
  exact zero_ne_one ((h f (fun n => (e n).property) δ).symm.trans hδ)

private theorem seq_sum {I : Type*} [Fintype I] (f : ℕ → I → ℝ) :
    seq (fun n => ∑ i, f n i) = ∑ i, seq (fun n => f n i) := by
  rw [← map_sum]
  congr 1
  ext n
  rw [Finset.sum_apply]

private theorem seq_mul (f g : ℕ → ℝ) :
    seq (fun n => f n * g n) = seq f * seq g :=
  map_mul seq f g

private theorem seq_add (f g : ℕ → ℝ) :
    seq (fun n => f n + g n) = seq f + seq g :=
  map_add seq f g

private theorem seq_sq (f : ℕ → ℝ) :
    seq (fun n => f n ^ 2) = seq f ^ 2 :=
  map_pow seq f 2

private theorem seq_const (r : ℝ) :
    seq (fun _ => r) = algebraMap ℝ ℝ* r := rfl

private theorem seq_dot {J : Type*} [Fintype J] (u v : ℕ → J → ℝ) :
    seq (fun n => u n ⬝ᵥ v n) =
      (fun k => seq fun n => u n k) ⬝ᵥ (fun k => seq fun n => v n k) := by
  simp only [dotProduct, seq_sum, seq_mul]

private theorem deriv_dot {J : Type*} [Fintype J]
    (δ : Derivation ℝ ℝ* ℝ*) (u v : J → ℝ*) :
    δ (u ⬝ᵥ v) = (δ ∘ u) ⬝ᵥ v + u ⬝ᵥ (δ ∘ v) := by
  simp only [dotProduct, map_sum, Derivation.leibniz, smul_eq_mul, Finset.sum_add_distrib,
    Function.comp_apply]
  rw [add_comm]
  simp only [mul_comm]

private theorem deriv_sq (δ : Derivation ℝ ℝ* ℝ*) (x : ℝ*) :
    δ (x ^ 2) = 2 * x * δ x := by
  rw [pow_two, Derivation.leibniz, smul_eq_mul, two_mul, add_mul]

/-- The stationary Gram objective on a product of unit spheres takes
only finitely many values. The weights need not be symmetric or positive. -/
theorem finite_stationary_values {I J : Type*} [Fintype I] [Fintype J] (A : I → I → ℝ) :
    {r : ℝ | ∃ X : I → J → ℝ, (∀ i, X i ⬝ᵥ X i = 1) ∧
      (∀ v : I → J → ℝ, (∀ i, v i ⬝ᵥ X i = 0) →
        ∑ i, ∑ j, A i j * (2 * (X i ⬝ᵥ X j) * (v i ⬝ᵥ X j + X i ⬝ᵥ v j)) = 0) ∧
      ∑ i, ∑ j, A i j * (X i ⬝ᵥ X j)^2 = r}.Finite := by
  apply finite_of_derivations_zero
  intro f hf δ
  choose X hu hs hv using hf
  let U : I → J → ℝ* := fun i k => seq fun n => X n i k
  have hU (i : I) : U i ⬝ᵥ U i = 1 := by
    have h := congrArg seq (funext fun n => hu n i)
    simpa only [seq_dot, seq_const, map_one] using h
  -- Differentiate the unit constraints, and represent the tangent vector by sequences.
  have htan (i : I) : (δ ∘ U i) ⬝ᵥ U i = 0 := by
    have h := congrArg δ (hU i)
    rw [deriv_dot, dotProduct_comm (U i), Derivation.map_one_eq_zero] at h
    exact add_self_eq_zero.mp h
  choose v hv' using fun i k => Hyperreal.ofSeq_surjective (δ (U i k))
  have hd (i : I) : (fun k => seq (v i k)) = δ ∘ U i := funext (hv' i)
  let V : ℕ → I → J → ℝ := fun n i k => v i k n
  have ht : ∀ᶠ n in hyperfilter ℕ, ∀ i, V n i ⬝ᵥ X n i = 0 := by
    apply eventually_all.mpr
    intro i
    rw [← seq_zero, seq_dot]
    change (fun k => seq (v i k)) ⬝ᵥ U i = 0
    rw [hd, htan]
  -- All tangent constraints hold simultaneously on a large set of indices.
  have h := ht.mono fun n hn => hs n (V n) hn
  rw [← seq_zero] at h
  simp only [seq_sum, seq_mul, seq_add, seq_dot, seq_const, map_ofNat] at h
  have he := congrArg seq (funext hv)
  simp only [seq_sum, seq_mul, seq_sq, seq_dot, seq_const] at he
  rw [← he]
  simp only [map_sum, Derivation.leibniz, Derivation.map_algebraMap, smul_eq_mul,
    mul_zero, add_zero, deriv_sq, deriv_dot]
  simp only [V, hd] at h
  exact h

end Ultraproduct

end Elliptope

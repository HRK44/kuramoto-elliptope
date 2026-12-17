import Std

/-!
# Exact scalar certificates for the graph elliptope rank bound

Checked with Lean 4.24.0 using `lean RankCertificates.lean`.
Only the standard library is used. The final commands report the
axiom dependencies of the two contradiction theorems.

All divisions are cleared. The proofs apply to any linearly ordered
commutative ring with the displayed Lean.Grind instances. They establish
the scalar contradictions of sections 6 and 7. The geometric argument
giving the input inequalities and the later classification of attractors
are outside this file.
-/

namespace RankCertificates

set_option maxHeartbeats 2000000

open Std Lean.Grind

variable {R : Type} [CommRing R]

/-! ## Ranks at least four (section 6)

Let r = w + 4, n > 0 and P = 256 r n p. Multiply
L_r(p) - (25/256 + 1/r) by 256 r (r+2) (r+4) n.
The result is gapLarge. The two upper bounds for P correspond to
p₁ = 5/32 + 1/r and p₂ = 25/256 + 21/(16r).
-/

def gapLarge (w n P : R) : R :=
  176 * (w+4) * (w+6) * (w+8) * n - 1536 * (w+4) * n
    - 2 * (w+2) * (w+6) * P - (25 * (w+4) + 256) * (w+6) * (w+8) * n

theorem firstCertificate (w n P : R) :
    gapLarge w n P =
      n * ((w+4) * ((71*w + 706)*w + 144)) +
      (2 * (w+2) * (w+6)) * ((40 * (w+4) + 256) * n - P) := by
  unfold gapLarge
  grind

theorem secondCertificate (w n P : R) :
    gapLarge w n P =
      n * (((101*w + 1190)*w + 3008)*w + 96) +
      (2 * (w+2) * (w+6)) * ((25 * (w+4) + 336) * n - P) := by
  unfold gapLarge
  grind

section

variable [LE R] [LT R] [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R]

/-- Bound the moment before applying the two endpoint certificates.
A, B and P stand for 256 r times a, b and p respectively. -/
theorem momentEndpoints (r A B P : R) (hr : 4 ≤ r)
    (ha : A ≤ 80*r + 256) (hab : A+B ≤ 80*r + 512)
    (hp : P ≤ A) (hp' : 256*r*P ≤ A*A + B*(256*r-A)) :
    P ≤ 40*r + 256 ∨ P ≤ 25*r + 336 := by
  by_cases h : A ≤ 40*r + 256
  · exact Or.inl (by grind)
  have hs : 0 < 256*r := by grind
  have hb : 0 ≤ (80*r + 512 - A - B)*(256*r-A) :=
    OrderedRing.mul_nonneg (by grind) (by grind)
  by_cases hmid : A ≤ 128*r
  · left
    have hx : 0 ≤ 2*(A-(40*r+256))*(128*r-A) :=
      OrderedRing.mul_nonneg (by grind) (by grind)
    have heq : 256*r*((40*r+256)-P) =
        A*A + B*(256*r-A) - 256*r*P +
        (80*r + 512 - A - B)*(256*r-A) + 2*(A-(40*r+256))*(128*r-A) := by grind
    apply Classical.byContradiction
    intro hbad
    have hneg : 256*r*((40*r+256)-P) < 0 :=
      OrderedRing.mul_neg_of_pos_of_neg hs (by grind)
    grind
  · right
    have hx : 0 ≤ 2*((80*r+256)-A)*(A-88*r) :=
      OrderedRing.mul_nonneg (by grind) (by grind)
    have heq : 256*r*((25*r+336)-P) =
        A*A + B*(256*r-A) - 256*r*P +
        (80*r + 512 - A - B)*(256*r-A) + 2*((80*r+256)-A)*(A-88*r) := by grind
    apply Classical.byContradiction
    intro hbad
    have hneg : 256*r*((25*r+336)-P) < 0 :=
      OrderedRing.mul_neg_of_pos_of_neg hs (by grind)
    grind

theorem rankAtLeastFour (w n P : R) (hw : 0 ≤ w) (hn : 0 < n)
    (hp : P ≤ (40 * (w+4) + 256) * n ∨ P ≤ (25 * (w+4) + 336) * n) :
    0 < gapLarge w n P := by
  have hfactor : 0 ≤ 2 * (w+2) * (w+6) := OrderedRing.mul_nonneg (by grind) (by grind)
  cases hp with
  | inl h =>
    rw [firstCertificate]
    have hq : 0 ≤ (71*w + 706)*w := OrderedRing.mul_nonneg (by grind) hw
    have hr : 0 < (w+4) * ((71*w + 706)*w + 144) := OrderedRing.mul_pos (by grind) (by grind)
    have hmain := OrderedRing.mul_pos hn hr
    have hs : 0 ≤ (40 * (w+4) + 256) * n - P := by grind
    have hrest := OrderedRing.mul_nonneg hfactor hs
    grind
  | inr h =>
    rw [secondCertificate]
    have hq : 0 ≤ (101*w + 1190)*w := OrderedRing.mul_nonneg (by grind) hw
    have hr : 0 ≤ ((101*w + 1190)*w + 3008)*w := OrderedRing.mul_nonneg (by grind) hw
    have hm : 0 < ((101*w + 1190)*w + 3008)*w + 96 := by grind
    have hmain := OrderedRing.mul_pos hn hm
    have hs : 0 ≤ (25 * (w+4) + 336) * n - P := by grind
    have hrest := OrderedRing.mul_nonneg hfactor hs
    grind

/-- Contradiction from the scalar inequalities in section 6.
Here a, b, p and m (the average λ) have their original, unscaled values.
The first two bounds come from (3)–(4), the moment bounds from the ordered
eigenvalues, the upper bound from (3) with ℓ = k/r, and the lower from (6). -/
theorem excludeLargeRank (r a b p m : R) (hr : 4 ≤ r)
    (ha : 16*r*a ≤ 5*r + 16) (hab : 16*r*(a+b) ≤ 5*r + 32)
    (hp : p ≤ a) (hp' : p ≤ a*a + b*(1-a))
    (upper : 16*r*m ≤ 5*r*a + 11)
    (lower : 11*(r+2)*(r+4) ≤ 16*(r+2)*(r+4)*m + 96 + 32*(r-2)*(r+2)*p) :
    False := by
  have hs : 0 ≤ 256*r := by grind
  have hpScaled := OrderedRing.mul_le_mul_of_nonneg_left hp hs
  have hpScaled' := OrderedRing.mul_le_mul_of_nonneg_left hp' (OrderedRing.mul_nonneg hs hs)
  have bounds := momentEndpoints r (256*r*a) (256*r*b) (256*r*p) hr
    (by grind) (by grind) hpScaled (by grind)
  have gap := rankAtLeastFour (r-4) 1 (256*r*p) (by grind) (by grind) (by grind)
  have hup : 256*r*m ≤ 25*r + 256 := by grind
  have hden : 0 ≤ (r+2)*(r+4) := OrderedRing.mul_nonneg (by grind) (by grind)
  have hupper := OrderedRing.mul_le_mul_of_nonneg_left hup hden
  have hlower := OrderedRing.mul_le_mul_of_nonneg_left lower (show 0 ≤ 16*r by grind)
  unfold gapLarge at gap
  grind

end

/-! ## Rank three (section 7)

Scale the eigenvalues to a/(32n), b/(32n), 2c/(32n), with b = 32n-a-2c.
In these units ℓ = 11n-c, d = 21n-c and u = max(ℓ, a-10n).
The scalar gap L₃(p) - (a' + u' - 3a'u') for a' = a/(32n), u' = u/(32n)
is multiplied by 35840 n². Both branches admit a direct factorization.
-/

def gapThree (n a c u : R) : R :=
  18496 * (n*n)
    - 10 * (a*a + (32*n-a-2*c)*(32*n-a-2*c) + 4*c*c)
    - 1120*n*(a+u) + 105*a*u

def joinValue (n c : R) : R :=
  11 * (n*n) + 5 * ((3*c-16*n)*(3*c-16*n))

theorem leftCertificate (n a c : R) :
    gapThree n a c (11*n-c) =
      joinValue n c + (21*n-c-a) * (10*(a-(32*n-a-2*c)) + 65*n + 105*c) := by
  unfold gapThree joinValue
  grind

theorem rightCertificate (n a c : R) :
    gapThree n a c (a-10*n) =
      joinValue n c + (a-(21*n-c)) * (150*n + 70*((32*n-a-2*c)-2*c) + 155*(a-(21*n-c))) := by
  unfold gapThree joinValue
  grind

variable [LE R] [LT R] [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R] [DecidableLE R]

theorem rankThreeBound (n a c : R) (hn : 0 < n) (hc : 0 ≤ c)
    (hab : 32*n-a-2*c ≤ a) (hbc : 2*c ≤ 32*n-a-2*c) :
    joinValue n c ≤ gapThree n a c (if a ≤ 21*n-c then 11*n-c else a-10*n) := by
  by_cases h : a ≤ 21*n-c
  · rw [if_pos h, leftCertificate]
    have hx : 0 ≤ 21*n-c-a := by grind
    have hy : 0 ≤ 10*(a-(32*n-a-2*c)) + 65*n + 105*c := by grind
    have hprod := OrderedRing.mul_nonneg hx hy
    grind
  · rw [if_neg h, rightCertificate]
    have hx : 0 ≤ a-(21*n-c) := by grind
    have hy : 0 ≤ 150*n + 70*((32*n-a-2*c)-2*c) + 155*(a-(21*n-c)) := by grind
    have hprod := OrderedRing.mul_nonneg hx hy
    grind

private theorem squareNonneg (x : R) : 0 ≤ x*x := by
  by_cases h : 0 ≤ x
  · exact OrderedRing.mul_nonneg h h
  · have hneg : 0 ≤ -x := by grind
    have heq : x*x = (-x)*(-x) := by grind
    rw [heq]
    exact OrderedRing.mul_nonneg hneg hneg

/-- Dividing by 35840 n² gives the positive gap of at least 11/35840. -/
theorem rankThree (n a c : R) (hn : 0 < n) (hc : 0 ≤ c)
    (hab : 32*n-a-2*c ≤ a) (hbc : 2*c ≤ 32*n-a-2*c) :
    0 < 11 * (n*n) ∧
    11 * (n*n) ≤ gapThree n a c (if a ≤ 21*n-c then 11*n-c else a-10*n) := by
  have hbound := rankThreeBound n a c hn hc hab hbc
  unfold joinValue at hbound
  have hs := squareNonneg (3*c-16*n)
  have hn2 := OrderedRing.mul_pos hn hn
  grind

/-- Contradiction from the scalar inequalities in section 7.
The eigenvalues a, b, c, the bound u and the average m are unscaled.
The condition on u means u = max((11/16-c)/2, a-5/16).
The upper and lower inequalities are (3) and (6) at r = 3. -/
theorem excludeRankThree (a b c u m : R) (hc : 0 ≤ c) (hbc : c ≤ b) (hab : b ≤ a)
    (hsum : a + b + c = 1)
    (hu : 32*u = if 32*a ≤ 21-16*c then 11-16*c else 32*a-10)
    (upper : m ≤ a + u - 3*a*u)
    (lower : 289 ≤ 560*m + 160*(a*a+b*b+c*c)) :
    False := by
  have gap := rankThree 1 (32*a) (16*c) (by grind) (by grind) (by grind) (by grind)
  have hu' : (if 32*a ≤ 21*1-16*c then 11*1-16*c else 32*a-10*1) = 32*u := by grind
  rw [hu'] at gap
  have hb : 32*1-32*a-2*(16*c) = 32*b := by grind
  unfold gapThree at gap
  rw [hb] at gap
  grind

#print axioms excludeLargeRank
#print axioms excludeRankThree


end RankCertificates

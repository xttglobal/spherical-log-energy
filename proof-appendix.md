# Detailed proof of the spherical lower bound

Julius Chandler, XTT. The results and proofs in this appendix were produced by AI systems in research directed by the author at XTT.

The energy counts ordered pairs on the unit two-sphere. Sections 2–8 construct the trial field and reduce the lower bound to one scalar inequality. Section 9 gives the interval proof of that inequality. Sections 10–12 assemble the uniform bound.

## 0. Statement

Let S² be the unit sphere in R³ with the Euclidean (chordal) distance |x − y| and the
surface measure dA (total mass 4π). For a tuple X = (x_1, …, x_N) of distinct points of S² put

    E(X) = Σ_{i≠j} log(1/|x_i − x_j|)   (ordered pairs; Smale's V_N(X) is E(X)/2 [Sm, Problem 7]),
    E_N = min_X E(X),   I = 1/2 − log 2,
    C_BHS = 2 log 2 + (1/2) log(2/3) + 3 log(√π / Γ(1/3)) = −0.0556053049433925….

**Theorem A.** For every N ≥ 3 and every configuration X ⊂ S² with
min_{i≠j} |x_i − x_j| ≥ 2/√N,

    E(X) ≥ I N² − (N/2) log N + C_BHS N − 5,000,000.                          (0.1)

**Theorem B.** For every N ≥ 3,

    E_N ≥ I N² − (N/2) log N + C_BHS N − 5,000,000.

*Proof of B from A.* By Dragnev's separation theorem (Section 4, [Dr]) every minimiser has
min_{i≠j}|x_i − x_j| ≥ 2/√(N−1) > 2/√N. ∎

**Corollary C.** The coefficient of the linear term is C_BHS. Theorem B gives a lower limit at least C_BHS for (E_N − I N² + (N/2) log N)/N. Bétermin and Sandier [BS, Theorem 1.5 and §7.3] give the matching upper limit by evaluating the planar renormalised energy of Sandier and Serfaty [SS] on the triangular lattice. The formal development also proves the upper estimate by constructing spherical configurations. Together the two inequalities give the claimed limit. Rakhmanov, Saff and Zhou [RSZ, Conjecture 4.1] predicted a linear term, and Brauchart, Hardin and Saff [BHS, Conjecture 4, d = 2] proposed its value. OpenAI obtained this corollary independently, from planar triangular minimality [O, Corollary 1.3 and §8.1]. Its torus dual identity and sector calibration [O, Proposition 4.3 and §§5–7] are the planar analogue of the clipped spherical comparison here.

## 1. Conventions

- On the sphere, ∇ and Δ are the intrinsic gradient and Laplace–Beltrami operator, dA the
  surface measure, dℓ arclength, B_ε(p) the open geodesic ball. On the plane, polar
  coordinates (r, θ), dA = r dr dθ.
- E(u) := (1/2π) ∫ |∇u|² dA for u ∈ H¹ (on S² or on a planar region).
- A function u has *unit logarithmic singularities* at p_1, …, p_N if u is continuous away
  from the p_i, u is in H¹ away from the p_i, and u(x) + log|x − p_i| extends continuously
  to p_i (chordal distance on S², Euclidean distance on the plane); the extended value is
  u_reg(p_i).
- Renormalised energy: for such u on S²,
      E_ren(u) := lim_{ε→0} [ (1/2π) ∫_{S² ∖ ∪_i B_ε(p_i)} |∇u|² dA − N log(1/ε) ];
  for u on a planar region V with a single singularity at 0 ∈ int V,
      E_ren,V(u) := lim_{ε→0} [ (1/2π) ∫_{V ∖ B_ε(0)} |∇u|² dA − log(1/ε) ].
  The limits exist whenever u_reg is Lipschitz near the singularities, which is the
  case for all functions below.
- q(r) := −log r + π r²/2 on the plane. Then −Δq = 2π δ_0 − 2π, q_reg(0) = 0.
## 2. The triangular lattice and its constants

    a := (2/√3)^{1/2} = 1.07456993182354…,   Λ := a Z ⊕ a e^{iπ/3} Z  (covolume 1),
    d_* := a/2 = 0.53728496591177…,          R := a/√3 ≈ 0.620403239401400,
    σ := 1/√π = 0.56418958354776…,           κ := π/a,   q := e^{−π√3},   t_j := (−1)^j q^j.

d_* is the inradius and R the circumradius of the Voronoi hexagon of Λ; R cos(π/6) = d_*;
(R/a)^6 = 1/27. The vertex v_* := (d_*, R/2) = R e^{iπ/6} is a hexagon vertex.

**Lemma 2.1 (lattice potential).** There is a unique (up to equality almost everywhere) Λ-periodic h_Λ ∈ L¹_loc(R²) with

    −Δ h_Λ = 2π ( Σ_{ω∈Λ} δ_ω − 1 ),    ∫_{fundamental cell} h_Λ = 0.

Writing z = x + iy,

    h_Λ(z) = −log|2 sin(πz/a)| + π√3/12 − Σ_{j≥1} log|1 − 2 t_j cos(2πz/a) + t_j²| + π y².   (2.1)

Its regular constant R0 := lim_{z→0} (h_Λ(z) + log|z|) equals

    R0 = −log(2π/a) + π√3/12 − 2 Σ_{j≥1} log(1 − t_j) = −1.32111742842803791….             (2.2)

*Proof.* Uniqueness: the difference of two solutions is harmonic and periodic, hence
constant, hence zero by the mean condition. Existence is shown by verifying (2.1).

(i) Singularities. Since 1 − 2t cos u + t² = (1 − t e^{iu})(1 − t e^{−iu}), the j-th product
term is log|1 − t_j e^{2πiz/a}| + log|1 − t_j e^{−2πiz/a}|. The factor 1 − t_j e^{2πiz/a}
vanishes iff e^{2πiz/a} = 1/t_j, i.e. e^{−2πy/a} = q^{−j} and e^{2πix/a} = (−1)^j, i.e.
y = −j a√3/2 (using 2π/a · a√3/2 = π√3) and x ≡ ja/2 (mod a): exactly the j-th lattice row
below the real axis, each zero simple. The other factor gives the rows above. The term
−log|2 sin(πz/a)| has simple logarithmic singularities −log|z − ka| on the real row. Hence
h_Λ + log|z − ω| is smooth near every ω ∈ Λ.

(ii) Laplacian. Away from Λ each logarithmic term is log|analytic| and harmonic; Δ(πy²) = 2π.
Together with (i), −Δh_Λ = 2π(Σδ_ω − 1).

(iii) Periods. Period a is visible. For ω₂ := a e^{iπ/3} = a/2 + i a√3/2: write
|2 sin(πz/a)| = e^{πy/a} |1 − e^{2πiz/a}| and set P(z) := |2 sin(πz/a)| Π_{j≥1}
|1 − t_j e^{2πiz/a}| |1 − t_j e^{−2πiz/a}| = e^{πy/a} Π_{j≥0} |1 − t_j e^{2πiz/a}| ·
Π_{j≥1} |1 − t_j e^{−2πiz/a}| with t_0 = 1. Since e^{2πi(z+ω₂)/a} = t_1 e^{2πiz/a}, the shift
z ↦ z + ω₂ maps the factor with index j of the first product to index j+1 and the factor
with index j of the second product to index j−1, the new j = 0 factor being
|1 − e^{−2πiz/a}| = e^{2πy/a}|1 − e^{2πiz/a}|. Hence P(z + ω₂) = P(z) e^{π√3/2 + 2πy/a}, so
−log P changes by −π√3/2 − 2πy/a, while π(y + a√3/2)² − πy² = π√3 a y + 3πa²/4 =
2πy/a + π√3/2 because a² = 2/√3. The changes cancel.

(iv) Mean. Let 0 < y < a√3/2 = 1/a. For each factor, |t_j e^{2πiz/a}| = q^j e^{−2πy/a} < 1 and
|t_j e^{−2πiz/a}| = e^{−jπ√3 + 2πy/a} < 1, and |e^{2πiz/a}| < 1; the mean over x ∈ [0, a] of
log|1 − c e^{±2πix/a}| is 0 for |c| < 1 (mean value property of the harmonic function
log|1 − w| on the circle |w| = |c|). Therefore the x-mean of h_Λ at height y is
−πy/a + π√3/12 + πy², and its mean over y ∈ [0, 1/a] is
−π/(2a²) + π√3/12 + π/(3a²) = √3π(−1/4 + 1/12 + 1/6) = 0. The rectangle [0,a] × [0,1/a] is
a fundamental domain (area 1).

(v) R0. As z → 0, −log|2 sin(πz/a)| = −log|z| − log(2π/a) + o(1) and the product at z = 0
equals Π_j (1 − t_j)², giving (2.2). The series converges geometrically (q = 0.00433…). ∎

**Lemma 2.2 (the constant).**

    R0 = log(2π) + (1/2) log 2 − (1/2) log 3 − 3 log Γ(1/3),   hence   R0 + (1/2) log(4π) = C_BHS.

*Proof.* Let τ := e^{iπ/3}. Then (−1)^j q^j = e^{2πijτ}, so Π_{j≥1}(1 − t_j) =
Π_{j≥1}(1 − e^{2πijτ}) = e^{−iπτ/12} η(τ) with Dedekind's η(τ) = e^{iπτ/12} Π(1 − e^{2πijτ}),
and |Π(1 − t_j)| = |η(τ)| e^{π Im τ/12} = |η(τ)| e^{π√3/24}. Thus
−2 Σ log(1 − t_j) = −2 log|η(τ)| − π√3/12 and (2.2) becomes
R0 = −log(2π/a) − 2 log|η(e^{iπ/3})| = −log(2π) + (1/2) log(2/√3) − 2 log|η(e^{2πi/3})|,
using η(τ + 1) = e^{iπ/12} η(τ). The Chowla–Selberg evaluation
|η(e^{2πi/3})| = 3^{1/8} Γ(1/3)^{3/2} / (2π) [CS], specialised in [BS, §7.3], gives
−2 log|η| = 2 log(2π) − (1/4) log 3 − 3 log Γ(1/3), whence the first formula. (At τ = e^{2πi/3}
the product factors 1 − t_j are positive and the prefactor contributes the phase e^{−πi/24}.) Then
R0 + (1/2) log(4π) = (5/2) log 2 + (3/2) log π − (1/2) log 3 − 3 log Γ(1/3), which is C_BHS
written out. ∎

**Definition 2.3.** Let h_v = h_Λ(v_*) denote the value at a Voronoi vertex. Set C = R0 − h_v ≈ −1.04646.

**Lemma 2.4 (harmonic expansion).** On 0 < |z| < a,

    h_Λ(z) = −log r + π r²/2 + R0 + Σ_{k≥1} a_{6k} r^{6k} cos(6kφ),   z = r e^{iφ},          (2.3)

with real coefficients a_m = (1/m) Σ_{ω∈Λ∖{0}} ω^{−m} (m ≥ 3, absolutely convergent; zero
unless 6 | m), satisfying

    |m a_m| ≤ 26 a^{−m}   (m ≥ 6),   hence   Σ_{k≥1} |6k a_{6k}| R^{6k} ≤ 1,   Σ_{k≥1} |a_{6k}| R^{6k} ≤ 1/6.   (2.4)

*Proof.* Let σ_Λ(z) = z Π_{ω≠0} (1 − z/ω) e^{z/ω + z²/(2ω²)} be the Weierstrass sigma
function. Write ζ = exp(iπ/3). Rotation of the product gives σ_Λ(ζz) = ζσ_Λ(z). Its quasi-periods therefore satisfy η(ζa) = ζ⁻¹η(a). Legendre's relation η(a)ζa − η(ζa)a = 2πi and a² sin(π/3) = 1 give η(a) = πa and hence η(ω) = π conjugate(ω) for every period ω. The logarithm of the modulus of the sigma quasi-periodicity factor is then π Re(conjugate(ω)z) + π|ω|²/2. This is exactly the increment of π|z|²/2 under z ↦ z+ω. Thus −log|σ_Λ(z)| + π|z|²/2 is periodic and agrees with h_Λ up to a constant. It follows that
h_Λ(z) + log|z| − π|z|²/2 − R0 = −log|σ_Λ(z)/z| + const with value 0 at z = 0, i.e.
= Re F(z), F(z) := Σ_{ω≠0} [−log(1 − z/ω) − z/ω − z²/(2ω²)]. For |z| < a the double series
Σ_ω Σ_{m≥3} |z|^m/(m|ω|^m) ≤ Σ_ω |z|³/(|ω|³(1 − |z|/|ω|)) converges, so F(z) =
Σ_{m≥3} z^m (1/m) Σ_ω ω^{−m}; the coefficient vanishes unless 6 | m because ω ↦ e^{iπ/3}ω
permutes Λ, and is real because ω ↦ ω̄ permutes Λ. This gives (2.3). For (2.4): the disks
of radius a/2 about lattice points are disjoint, so the annulus ja ≤ |ω| < (j+1)a contains
at most 16j + 8 ≤ (2j+3)² lattice points (area comparison), whence
|m a_m| ≤ a^{−m} Σ_{j≥1} (2j+3)² j^{−m} ≤ a^{−m} (4ζ(4) + 12ζ(5) + 9ζ(6)) < 26 a^{−m}. The two
sums follow from (R/a)^6 = 1/27: 26 Σ_k 27^{−k} = 1 and 26 Σ_k 27^{−k}/(6k) ≤ 1/6. ∎

## 3. The renormalised dual identity on the sphere

Let X = (x_1, …, x_N) be distinct points of S² and h_X(x) := Σ_i log(1/|x − x_i|).

**Lemma 3.1.** (i) −Δ h_X = 2π Σ_i δ_{x_i} − N/2 on S². (ii) ∫_{S²} h_X dA = 4π N I.
(iii) E_ren(h_X) = E(X) − I N².

*Proof.* (i) For fixed y, with φ the geodesic distance to y, |x − y| = 2 sin(φ/2) and
f(φ) := −log(2 sin(φ/2)) satisfies sin φ · f′(φ) = −cos²(φ/2), so Δf = (sin φ f′)′/sin φ
= 1/2 away from y; near y, f = −log φ + O(φ²), giving the point mass 2π δ_y.
(ii) (1/4π) ∫_{S²} log|x − y| dA(x) = (1/2) ∫_0^π log(2 sin(φ/2)) sin φ dφ =
2 ∫_0^1 t log(2t) dt = log 2 − 1/2 = −I.
(iii) Let Ω_ε := S² ∖ ∪_i B_ε(x_i), ν the outward normal of Ω_ε (pointing towards x_i on
∂B_ε(x_i)). Green's identity gives ∫_{Ω_ε} |∇h_X|² = ∫_{Ω_ε} h_X (−Δh_X) + Σ_i ∮_{∂B_ε(x_i)}
h_X ∂_ν h_X dℓ. By (i), (ii) the first term is −(N/2) ∫_{S²} h_X + o(1) = −2π N² I + o(1). On
∂B_ε(x_i), h_X = log(1/(2 sin(ε/2))) + S_i + O(ε) with S_i := Σ_{j≠i} log(1/|x_i − x_j|),
∂_ν h_X = (1/2) cot(ε/2) + O(1), dℓ = sin ε dθ, so the boundary term is
2π cos²(ε/2)[log(1/ε) + S_i] + O(ε log ε) = 2π[log(1/ε) + S_i] + o(1). Summing over i and
dividing by 2π, (1/2π)∫_{Ω_ε}|∇h_X|² = −N² I + N log(1/ε) + E(X) + o(1). ∎

**Lemma 3.2 (dual identity).** Let z have unit logarithmic singularities at x_1, …, x_N with
z_reg continuous at each x_i, let z ∈ H¹(S² ∖ ∪B_ε) for every ε > 0 and E_ren(z) finite,
and assume h_X − z ∈ H¹(S²). Then

    E(X) − I N² = 2 Σ_i z_reg(x_i) − (N/2π) ∫_{S²} z dA − E_ren(z) + E(h_X − z),   E(h_X − z) ≥ 0.   (3.1)

*Proof.* On Ω_ε, |∇h_X|² − |∇(h_X − z)|² = 2∇h_X·∇z − |∇z|². By Green's identity with
Lemma 3.1(i), ∫_{Ω_ε} ∇h_X·∇z = ∫_{Ω_ε} z (−Δh_X) + Σ_i ∮_{∂B_ε(x_i)} z ∂_ν h_X dℓ =
−(N/2) ∫_{Ω_ε} z + Σ_i 2π[log(1/ε) + z_reg(x_i)] + o(1), using z = log(1/|x − x_i|) +
z_reg(x_i) + o(1) on ∂B_ε(x_i) and the expansion of ∂_ν h_X from Lemma 3.1. Hence
(1/2π)∫_{Ω_ε}|∇h_X|² − N log(1/ε) = 2Σ z_reg(x_i) − (N/2π)∫ z − [(1/2π)∫_{Ω_ε}|∇z|² − N log(1/ε)]
+ (1/2π)∫_{Ω_ε}|∇(h_X − z)|² + o(1). Let ε → 0 and use Lemma 3.1(iii); the last integral
converges to E(h_X − z) by monotone convergence. ∎

Only integrations by parts against the smooth function h_X are used, so z may have
derivative jumps across interfaces: z ∈ H¹ away from the singularities suffices.

## 4. Separation and the gnomonic reduction

**Theorem 4.1 (minimiser separation [Dr; BDS, Proposition 15]).** For N ≥ 3, every minimiser of E on S² satisfies
min_{i≠j} |x_i − x_j| ≥ 2/√(N−1). Dragnev [Dr, Theorem 2, (4)] proves this for N ≥ 2. (Kuijlaars–Saff–Sun [KSS, Introduction] restate it as
"the minimum separation of the minimal logarithmic energy points on S² [is at least]
2(N−1)^{−1/2}", Euclidean distance on the unit sphere.)

Throughout Sections 4–12, X is a configuration with δ(X) := min_{i≠j}|x_i − x_j| ≥ 2/√N,
N ≥ 3. Put

    ρ := √(N/(4π)),   so that   N/ρ² = 4π,   ρ ≥ √(3/(4π)) > 0.4886.

**Charts.** Fix a site x_i and the open hemisphere H_i := {x ∈ S² : x·x_i > 0}. Every
p ∈ H_i is p = cos φ x_i + sin φ e with 0 ≤ φ < π/2 and a unit vector e ⊥ x_i (φ is the
geodesic distance to x_i). The scaled gnomonic chart is

    z(p) := ρ tan φ · e ∈ R² ≅ T_{x_i}S²,   r := |z| = ρ tan φ.

For every other site x_j = cos θ_j x_i + sin θ_j e_j (0 < θ_j ≤ π; e_j arbitrary if
θ_j = π) define the *effective site*

    y_j := 2ρ tan(θ_j/2) e_j   (θ_j < π);   sites with θ_j = π are omitted.

The set of effective sites of x_i is thus indexed by {j ≠ i : θ_j < π}: it omits exactly
the sites antipodal to x_i and nothing else, and by Lemma 4.2 those impose no condition
on H_i.

**Lemma 4.2 (bisectors).** For p ∈ H_i and θ_j < π: |p − x_i| ≤ |p − x_j| ⟺ z(p)·y_j ≤ |y_j|²/2.
For θ_j = π the condition |p − x_i| ≤ |p − x_j| holds for every p ∈ H_i.

*Proof.* |p − x_i| ≤ |p − x_j| ⟺ p·x_i ≥ p·x_j ⟺ cos φ (1 − cos θ_j) ≥ sin φ sin θ_j (e·e_j)
⟺ cos φ tan(θ_j/2) ≥ sin φ (e·e_j) (divide by sin θ_j > 0 and use 1 − cos θ_j =
sin θ_j tan(θ_j/2)) ⟺ tan(θ_j/2) ≥ tan φ (e·e_j) ⟺ 2ρ² tan²(θ_j/2) ≥ (ρ tan φ e)·(2ρ tan(θ_j/2) e_j),
which is |y_j|²/2 ≥ z·y_j. For θ_j = π, p·x_j = −p·x_i < 0 < p·x_i. ∎

**Lemma 4.3 (chord identity).** For x = cos θ x_i + sin θ e and x′ = cos θ′ x_i + sin θ′ e′
with 0 ≤ θ, θ′ < π and y := 2ρ tan(θ/2) e, y′ := 2ρ tan(θ′/2) e′:

    |y − y′| = ρ |x − x′| sec(θ/2) sec(θ′/2).

*Proof.* |y − y′|² cos²(θ/2) cos²(θ′/2) = ρ²[4 sin²(θ/2) cos²(θ′/2) + 4 cos²(θ/2) sin²(θ′/2)
− 2 sin θ sin θ′ (e·e′)] = ρ²[2 − 2 cos θ cos θ′ − 2 sin θ sin θ′ (e·e′)] = ρ²|x − x′|². ∎

**Corollary 4.4 (effective separation).** For all j ≠ k different from i, and for all j ≠ i,
with the omitted antipodal site excluded,

    |y_j − y_k| ≥ ρ δ(X) ≥ 2ρ/√N = 1/√π = σ,     |y_j| ≥ ρ δ(X) ≥ σ.

*Proof.* Lemma 4.3 with sec ≥ 1, and with (x, θ) = (x_i, 0) for the second inequality. ∎

**Clipped cells.** Let V_i := {p ∈ S² : |p − x_i| ≤ |p − x_j| ∀ j} be the spherical Voronoi
cell and

    V̂_i := {p ∈ V_i : dist(p, x_i) ≤ arctan(R/ρ)}   (the clipped cell),   K_i := z(V̂_i) ⊂ R².

(For p ∈ H_i, that is for dist(p, x_i) < π/2, this is the condition ρ tan(dist(p, x_i)) ≤ R;
it is stated through the arctangent because tan is negative beyond π/2, where the latter
inequality would hold vacuously.) Since arctan(R/ρ) < π/2, V̂_i ⊂ H_i and the chart is
defined on it. By Lemma 4.2,

    K_i = { z ∈ R² : |z| ≤ R,  z·y_j ≤ |y_j|²/2 for all effective sites y_j },              (4.1)

a compact convex set: the intersection of the disk B̄_R with the planar Voronoi cell of 0
in the point set {0} ∪ {y_j}. By Corollary 4.4 every half-plane boundary in (4.1) is at
distance |y_j|/2 ≥ σ/2 from 0, so B_{σ/2}(0) ⊂ K_i.

**Far sites and small N.** No restriction θ_j < π/2 is imposed: every non-antipodal site
enters (4.1) with a finite y_j, and Corollary 4.4 holds for all of them because Lemma 4.3
holds for all θ, θ′ < π. If ρ > R, i.e. N ≥ 5 (ρ ≥ √(5/(4π)) > 0.6307 > R), then a
site with θ_j ≥ π/2 has |y_j|/2 = ρ tan(θ_j/2) ≥ ρ > R and its half-plane contains B̄_R, so
it can be dropped from (4.1); for N = 3, 4 (ρ ≈ 0.4886, 0.5642 respectively, both below R) such half-planes may cut
B̄_R and are simply kept. The geodesic radius of the clip disk is arctan(R/ρ) ≤
arctan(R√(4π/3)) < 51.8°, so V̂_i lies in H_i for every N ≥ 3. Antipodal sites impose no
condition on H_i (Lemma 4.2) and are correctly omitted. The clipped cells V̂_i ⊂ V_i are
pairwise disjoint up to boundaries.

**Sectors.** The boundary of K_i consists of finitely many closed straight segments
(*facets*), each contained in a line {z·y_j = |y_j|²/2}, and finitely many circular arcs of
∂B_R. Since 0 ∈ int K_i and K_i is convex, the radial projection from 0 is a bijection of
∂K_i onto the circle of directions; the *straight sectors* are the triangles conv({0} ∪
facet) over facets of positive length, the *circular sectors* are the closed sectors of
B̄_R over maximal arcs. They tile K_i with disjoint interiors and their angles sum to 2π.
Write m_i for the number of straight sectors (facets of positive length) of K_i.

## 5. The admissible sector domain (D)

Let a facet of K_i lie on the bisector of 0 and y_j, at distance d := |y_j|/2 from 0. Choose
planar coordinates in which the foot of the perpendicular is (d, 0). The facet is
{(d, t) : t_− ≤ t ≤ t_+} with t_− < t_+, and its endpoints are seen from 0 at the angles
θ_± := arctan(t_±/d) ∈ (−π/2, π/2). Put

    m := (θ_+ + θ_−)/2,   w := (θ_+ − θ_−)/2 > 0.

Reflecting in the axis (t ↦ −t) if necessary we may and do assume m ≥ 0. The sector is
then {(r, θ) : θ_− ≤ θ ≤ θ_+, 0 ≤ r ≤ L(θ)} with L(θ) := d/cos θ, its area is
d²(tan θ_+ − tan θ_−)/2, and its far endpoint is at angle θ_+ = m + w (because |θ_−| ≤ θ_+
when m ≥ 0).

**Definition 5.1.** (D) is the set of (d, m, w) ∈ R³ with

    d ≥ σ/2,   m ≥ 0,   w ≥ 0,   m + w < π/2,   d ≤ R cos(m + w),   d² ≥ (σ²/2)(1 + sin(m − w)).

On (D) one has m + w ≤ arccos(σ/(2R)) ≈ 1.098766 < 1.11, and R cos(1.11) < 0.276 < σ/2, so (D) is contained in the box [σ/2, R] × [0, 1.11] × [0, 1.11] and any box point
with m + w > 1.11 is outside (D).

**Lemma 5.2 (endpoint constraints).** Let b(d) := (σ² − 2d²)/(2√(σ² − d²)) for d < σ. Each
endpoint of the facet is either a vertex of the planar Voronoi diagram of {0} ∪ {y_j} or a
point of ∂B_R. If the upper endpoint (d, t_+) is a Voronoi vertex and d < σ then t_+ ≥ b(d);
if it is on ∂B_R then t_+ = √(R² − d²). Symmetrically, t_− ≤ −b(d) or t_− = −√(R² − d²).

*Proof.* Let (d, t) be a Voronoi vertex bounding the facet from above. The circle centred
(d, t) through 0 and y_j = (2d, 0) contains a point (d + u, v) in its interior iff
u² + v² − 2tv < d². As t increases from t_− the point (d, t) stays on the facet exactly while
this open disk contains no effective site; a site below the axis (v < 0) that is outside at
some t stays outside for all larger t, so the first site to enter as t increases is a site
y_k = (d + u, v) with v > 0, and (d, t_+) is the circumcentre of the triangle 0, y_j, y_k.
Let ψ be the angle of that triangle at y_k and α₁ := |y_k|, β₁ := |y_k − y_j|; by Corollary
4.4, α₁, β₁ ≥ σ. The law of cosines gives
cos ψ = (α₁² + β₁² − 4d²)/(2α₁β₁) = 1 − [4d² − (α₁ − β₁)²]/(2α₁β₁) ≥ 1 − 2d²/σ²,
and the circumcentre lies at signed height t_+ = d cot ψ above the axis (this holds for
acute and obtuse ψ alike, the circumcentre lying below the axis exactly when ψ is obtuse).
For d < σ, the bound cos ψ ≥ 1 − 2d²/σ² = cos(2 arcsin(d/σ)) gives ψ ≤ 2 arcsin(d/σ) and,
cot being decreasing on (0, π), t_+ ≥ d cot(2 arcsin(d/σ)) = b(d). If instead the facet is
cut by ∂B_R, its upper endpoint is (d, √(R² − d²)). The lower endpoint is treated by
reflection. ∎

**Lemma 5.3 (clipping preserves the constraint).** For σ/2 ≤ d ≤ σ/√2, √(R² − d²) ≥ b(d) +
0.389. For σ/√2 < d < σ, b(d) < 0. Consequently, in all cases, t_+ ≥ min(b(d), √(R²−d²)) ≥ b(d)
when d < σ, and t_− ≤ −b(d) when d < σ.

*Proof.* Set u = σ² − d², so b(d) = √u − σ²/(2√u). The derivative of √(R² − d²) − b(d) equals

    d [1/√u + σ²/(2u^{3/2}) − 1/√(R² − d²)].

This is positive since R² > σ². At d = σ/2 the difference is √(R² − σ²/4) − σ/(2√3) > 0.5525 − 0.163 > 0.389, using σ² = 1/π and R² = 2/(3√3). For d > σ/√2 the numerator σ² − 2d² of b(d) is negative. ∎

**Lemma 5.4.** For every straight sector of every clipped cell, (d, m, w) ∈ (D) after the
reflection m ≥ 0.

*Proof.* d ≥ σ/2 by Corollary 4.4. The far endpoint (d, d tan(m+w)) lies in B̄_R, so
d/cos(m + w) ≤ R. If d ≥ σ, then (σ²/2)(1 + sin(m − w)) ≤ σ² ≤ d². If d < σ, Lemmas 5.2–5.3
give t_− = d tan(m − w) ≤ −b(d) = −d cot(2 arcsin(d/σ)) = d tan(2 arcsin(d/σ) − π/2); tan is
increasing on (−π/2, π/2) and both arguments lie there, so m − w ≤ 2 arcsin(d/σ) − π/2, and
sin is increasing on [−π/2, π/2], so sin(m − w) ≤ −cos(2 arcsin(d/σ)) = 2d²/σ² − 1, i.e.
d² ≥ (σ²/2)(1 + sin(m − w)). ∎

Remarks. (a) Only the lower-endpoint constraint is recorded in (D); the upper one,
θ_+ ≥ arctan(b(d)/d), follows from θ_+ = m + w ≥ w − m = −θ_−. (b) A facet not containing its
foot (θ_− > 0) forces an obtuse Delaunay angle, hence d > σ/√2; (D) encodes this. (c)
At a non-simple upper vertex, a third site supplying an active upper constraint suffices in Lemma 5.2. At a lower vertex use the reflected argument. (d) A facet with both endpoints on ∂B_R has m = 0 and d = R cos w, with (d, 0, w) ∈ (D). (e) Zero-length
facets are not counted; they contribute no sector.

## 6. The canonical trace, the ray trace and the trial

**Definition 6.1 (edge trace F).** With s = r²,

    F(r) := h_Λ(d_*, √(r² − d_*²)) − h_v                       for d_* ≤ r < a,
    F(r) := h_Λ(d_* − √(d_*² − r²), 0) − π(d_*² − r²) − h_v       for 0 < r < d_*.

The clipped sectors have r ≤ R. The same analytic expression extends above R when differentiating in a neighbourhood of the reference parameters.

For d_* ≤ r ≤ R, F is the trace of h_Λ − h_v along a Voronoi edge of Λ as a function of the
distance r to the centre (the edge {x = d_*} at height t = √(r² − d_*²)). Write Φ(s) = F(√s). For 0 < s ≤ R²,

    Φ(s) = −log[C(s)/C(R²)] − Σ_{j≥1} log[D_j(s)/D_j(R²)] + π(s − R²),                   (6.1)
    C(s) := cosh(κ√(s − d_*²))  (entire in s),   D_j(s) := (1 − t_j)² + 4 t_j C(s)².

*Proof of (6.1).* On z = d_* + iu, (2.1) gives sin(πz/a) = cosh(κu), cos(2πz/a) =
−cosh(2κu) = 1 − 2C(s)², s = d_*² + u², so h_Λ = −log(2C(s)) + π√3/12 − Σ log D_j(s) +
π(s − d_*²); subtracting the value at the vertex s = R² gives (6.1) for s ≥ d_*². For
s < d_*², put u = iv, v = √(d_*² − s): the same expression is h_Λ(d_* − v, 0) with π(Im z)² = 0
replaced by π(s − d_*²) = −πv², which is the second line of Definition 6.1. ∎

The analytic expression (6.1) supplies the value and the derivative with respect to s on [σ²/4, R²]. The estimates below use |Φ| ≤ 20 and |Φ′| ≤ 100 on this interval. The radial estimate |dF/dr| ≤ 200r is [edgeTrace_radial_bound](EdgeTraceSlope.lean). Division by 2r gives the slope in s since r ≥ σ/2 > 0.

**Definition 6.2 (ray trace G).** G(r) := h_Λ(r cos(π/6), r sin(π/6)) − h_v =
q(r) + C + Σ_{k≥1} ε_k a_{6k} r^{6k}, ε_k := (−1)^k, for 0 < r ≤ R (by Lemma 2.4 and
cos(6k·π/6) = ε_k). G(R) = h_Λ(v_*) − h_v = 0.

**Definition 6.3 (sector trial).** For a straight sector with parameters (d, m, w) and w > 0, in its
own polar coordinates (θ measured from the facet normal), let

    L(θ) := d/cos θ,   φ(θ) := (π/(6w))(θ − m),   η := (6w/π)²,
    U(r, θ) := Σ_{k≥1} a_{6k} r^{6k} [ ε_k + η (cos(6k φ(θ)) − ε_k) ],
    δ(θ) := F(L(θ)) − q(L(θ)) − C − U(L(θ), θ),
    Z(r, θ) := q(r) + C + U(r, θ) + (r/L(θ))² δ(θ).                                       (Z)

For a circular sector, Z(r, θ) := G(r). At w = 0 there is no straight sector of positive area. In the scalar comparison take J(d,m,0) = 0. Indeed, after θ = m + wu the factor w multiplies a bounded integrand (the angular derivative of U carries a factor w). Outside all clipped cells, Z := 0. The global trial
z_X on S² is Z composed with the chart of the cell containing the point.

**Lemma 6.4 (traces and continuity).** (i) On the facet, Z(L(θ), θ) = F(L(θ)). (ii) On a
bounding ray of a straight sector ending at distance L_± = L(θ_±),
Z(r, θ_±) = G(r) + (r/L_±)² [F(L_±) − G(L_±)]; in particular Z = G on a ray ending on ∂B_R.
(iii) Z is continuous on each closed sector minus the apex, smooth up to the boundary, and
Z(r,θ) + log r is Lipschitz near the apex, with value C at r = 0. (iv) z_X is continuous on S²
away from the sites, has unit logarithmic singularities at the sites with
(z_X)_reg(x_i) = C − log ρ, and h_X − z_X ∈ H¹(S²).

*Proof.* (i) is the definition of δ. (ii) At θ_±, φ = ±π/6, cos(6k φ) = cos(kπ) = ε_k, so
U(r, θ_±) = Σ ε_k a_{6k} r^{6k} = G(r) − q(r) − C and δ(θ_±) = F(L_±) − G(L_±). (iii) η/w² =
(6/π)², so U and its θ-derivative are bounded uniformly as w → 0; L(θ) is smooth and
bounded below by d ≥ σ/2. For each positive-width sector, δ and δ′ are bounded on its closed angle interval. The correction r²δ/L² has radial derivative O(r) and angular derivative O(r²). The differentiated harmonic series has even higher powers of r. Thus the Euclidean gradient of Z + log r stays bounded at the apex. (iv) Interfaces: two sectors of one cell share a ray and its
endpoint, so (ii) gives the same trace from both sides (the trace depends only on r and
L_±); a straight sector meets an adjacent circular sector along a ray ending on ∂B_R,
where both traces equal G. Facets: the facet of K_i on the bisector with y_j corresponds
to the spherical bisector of x_i and x_j; there the geodesic distances to x_i and x_j
agree, hence r_i = ρ tan(dist) = r_j, and (i) gives F(r_i) = F(r_j) from both sides; the clipped
parts {r_i ≤ R} and {r_j ≤ R} of the spherical facet coincide. Corners: F(L_vertex) from
both facets. The clipping circle: on a circular arc Z = G(R) = 0, and a straight sector
meets ∂B_R only at facet endpoints, where F(R) = 0; outside, Z = 0. Singularity: near a site,
in the chart z_X = −log r + C + O(r²) with r = ρ tan φ, and log(2 sin(φ/2)) − log(ρ tan φ) →
−log ρ, so (z_X)_reg = C − log ρ and h_X − z_X is bounded with bounded gradient near the
site; elsewhere both are piecewise smooth and continuous. ∎

## 7. The per-cell dual expression and the sector actions

**Lemma 7.1 (flat cell identity).** Let K ⊂ R² be compact, convex, 0 ∈ int K, with piecewise
smooth boundary, and let z = q + v with v ∈ C(K) ∩ H¹(K), v smooth on P ∖ B_ε(0)
for every closed piece P of a finite decomposition of K and every ε > 0. Then

    2 v(0) − 2∫_K z dA − E_ren,K(z) = −∫_K q dA − (1/2π)∮_{∂K} q ∂_n q dℓ − (1/π)∮_{∂K} v ∂_n q dℓ − (1/2π)∫_K |∇v|² dA.   (7.1)

What cancels: the terms 2v(0) and −2∫_K v on the left cancel against the terms
+2v(0) and −2∫_K v produced by the cross term of E_ren,K. A constant c added to v changes
both sides by −2c(|K| − 1) (right side: −(1/π) c ∮ ∂_n q = −2c(|K| − 1)); nothing forces this
to vanish, and the argument below never assumes it.

*Proof.* With Ω_ε := K ∖ B_ε(0) and ν the outward normal of Ω_ε, Green's identity and
−Δq = −2π on Ω_ε give ∫_{Ω_ε}|∇q|² = −2π∫_{Ω_ε} q + ∮_{∂K} q ∂_n q + ∮_{∂B_ε} q ∂_ν q, and on ∂B_ε,
∂_ν q = −∂_r q = 1/ε − πε, q = log(1/ε) + O(ε²), so the last term is 2π log(1/ε) + o(1).
Similarly ∫_{Ω_ε}∇q·∇v = −2π∫_{Ω_ε} v + ∮_{∂K} v ∂_n q + 2π v(0) + o(1). Hence
E_ren,K(z) = −∫_K q + (1/2π)∮ q ∂_n q − 2∫_K v + 2v(0) + (1/π)∮ v ∂_n q + (1/2π)∫_K|∇v|²,
and 2v(0) − 2∫_K(q + v) − E_ren,K(z) is the right side of (7.1). Also
∮_{∂K} ∂_n q = ∫_{Ω_ε} Δq − ∮_{∂B_ε} ∂_ν q = 2π(|K| − πε²) − 2π(1 − πε²) = 2π(|K| − 1). ∎

Applied to K = K_i and z = Z: the integrals ∫_K q, ∫_K|∇v|² split over the sectors, and
∂K consists of facets and arcs only (the rays are interior), so (7.1) is exactly the sum
of the following sector actions, with no interface, vertex or boundary term left over.

**Lemma 7.2 (straight sector action).** For a straight sector with parameters (d, m, w)
and v := Z − q,

    J(d, m, w) := ∫_{θ_−}^{θ_+} [ πL⁴/8 − L²/2 + log L/(2π) − F(L)(L² − 1/π) − D(θ)/(2π) ] dθ,   L = L(θ),
    D(θ) := ∫_0^{L(θ)} |∇v|²(r, θ) r dr,                                                        (7.2)

is the contribution of the sector to the right side of (7.1).

*Proof.* −∫_S q dA = ∫dθ ∫_0^L (log r − πr²/2) r dr = ∫dθ [L² log L/2 − L²/4 − πL⁴/8]. On the
facet x = d the outward normal is the facet normal, ∂_n q = ∂_x q = d(π − 1/L²) and
dℓ = d sec²θ dθ = (L²/d) dθ, so ∂_n q dℓ = (πL² − 1) dθ; with v = F(L) − q(L) on the facet,
−(1/2π) q(L)(πL² − 1) − (1/π)(F(L) − q(L))(πL² − 1) = (1/2π) q(L)(πL² − 1) − F(L)(L² − 1/π).
Since (1/2π)(−log L + πL²/2)(πL² − 1) = −L² log L/2 + log L/(2π) + πL⁴/4 − L²/4, the
non-Dirichlet terms add up to πL⁴/8 − L²/2 + log L/(2π) − F(L)(L² − 1/π). ∎

In the variables of the certificate (s = L², u ∈ [−1, 1], θ = m + wu), the
integrand of (7.2) is π s²/8 − s/2 + (log s)/(4π) − Φ(s)(s − 1/π) − D/(2π), and with
v = C + Σ_p c_p(θ) r^p over p ∈ {2, 6, 12, …} (c_2 = δ/L², c_{6k} = a_{6k}[ε_k + η(cos 6kφ − ε_k)]),
D(θ) = Σ_{p,p′} [p p′ c_p c_{p′} + (dc_p/dθ)(dc_{p′}/dθ)] L^{p+p′}/(p + p′), where primes on the coefficients denote d/dθ and
(c_2)′L² = δ′ − 2δ tan θ, δ′ = (2sΦ′(s) + 1 − πs) tan θ − U_r L tan θ − U_θ. 

**Lemma 7.3 (circular sector action).** A circular sector of angle Δθ with trial G
contributes

    J_circ = Δθ (Q_disk − loss)/(2π),   Q_disk := log R − πR² + π²R⁴/4,   loss := ∫_0^R [G′(r) + 1/r − πr]² r dr.

*Proof.* On the arc r = R, ∂_n q dℓ = (−1/R + πR) R dθ = (πR² − 1) dθ and v = G(R) − q(R) =
−q(R); the non-Dirichlet part per unit angle is πR⁴/8 − R²/2 + log R/(2π) exactly as in
Lemma 7.2 with F(R) = 0, and this equals Q_disk/(2π). The Dirichlet part is
−(1/2π)∫_0^R (G′ − q′)² r dr = −loss/(2π) since q′ = −1/r + πr. ∎

By Definition 6.2, loss = Σ_{k,l≥1} 36 k l ε_k ε_l a_{6k} a_{6l} R^{6(k+l)}/(6(k+l)); the [Arb enclosure for the sum with its tail](constants.json) lies inside [0.003738613561952507, 0.003738613561952509].

## 8. The constants α, β, γ and the reference identities

**Definition 8.1.**

    α := (2/R) ∫_0^{R/2} [ −2F(√(d_*² + t²)) − F_t(t)²/(2π) ] dt,   F_t(t) := (d/dt) F(√(d_*² + t²)),
    β := (Q_disk − loss)/(2π) − αR²/2,
    γ := (R0 − Q_disk + loss + α(πR² − 1))/6.

(The Voronoi edge of Λ has length R and half-length R/2 = √(R² − d_*²); α is the mean over
the edge of the "pressure" p = −2(h_Λ − h_v) − |∂_τ h_Λ|²/(2π).) Then

    α + 2πβ + 6γ = R0   (identically),                                                     (8.1)

with −0.05 < α < 0 and γ < 0. The calibrated values are approximately −0.0493061 for α, −0.201357 for β and −0.00110822 for γ.

**Lemma 8.2 (circular sectors are exact).** J_circ = α · (ΔθR²/2) + β · Δθ, i.e. the
circular-sector action equals α·area + β·angle.

*Proof.* Lemma 7.3 and the definition of β. ∎

**Definition 8.3 (margin).** For (d, m, w) ∈ (D),

    f(d, m, w) := J(d, m, w) − α d²(tan(m+w) − tan(m−w))/2 − 2βw − γ.

**Lemma 8.4 (reference value).** At the reference sector (d_*, 0, π/6): η = 1, φ(θ) = θ,
U(r,θ) = Σ a_{6k} r^{6k} cos(6kθ), hence q + C + U = h_Λ − h_v on the sector (Lemma 2.4;
r ≤ R < a), δ ≡ 0 (on the edge h_Λ − h_v = F), Z = h_Λ − h_v, and

    J(d_*, 0, π/6) = R0/6,   f(d_*, 0, π/6) = 0.

*Proof.* For the exact potential z = h_Λ − h_v on the reference hexagon K (area 1, six
congruent sectors), (7.1) can be evaluated directly: v(0) = R0 − h_v; ∫_K z = 0 − h_v by the
zero mean and |K| = 1; E_ren,K(z) = (1/2π)[∫ z(−Δz) + ∮_{∂K} z ∂_n z + boundary at ε] − log(1/ε)
with ∂_n h_Λ = 0 on the edges (reflection symmetry of Λ in each edge line) and
∫_K h_Λ = 0, so E_ren,K(z) = R0. Hence the left side of (7.1) is 2(R0 − h_v) + 2h_v − R0 = R0,
and by the sixfold symmetry each sector action is R0/6. The area of the reference
sector is d_*² tan(π/6) = 1/6 and its angle is π/3, so f = R0/6 − α/6 − βπ/3 − γ = 0 by
(8.1). ∎

**Lemma 8.5 (stationarity).** ∇f(d_*, 0, π/6) = 0.

*Proof.* Write the sector action as a functional J(S, Z) of the sector S and the field
Z = q + v on it. Its first variation splits into a field part and a domain part. Field part:
by Lemma 7.1 the field enters through −(1/π)∮_{∂S} v ∂_n q − (1/2π)∫_S|∇v|², whose
variation in the direction v̇ is −(1/π)∮_{∂S} v̇ ∂_n q − (1/π)∫_S ∇v·∇v̇ = −(1/π)∮_{∂S} v̇ (∂_n q + ∂_n v)
+ (1/π)∫_S v̇ Δv. At the reference, by Lemma 2.4 (applicable since r ≤ R < a),

    v = h_Λ − h_v − q = (R0 − h_v) + Σ_{k≥1} a_{6k} r^{6k} cos(6kθ)

on the sector: the logarithmic singularities of h_Λ and of q cancel exactly, so v is smooth
*and harmonic* on the closed sector including the apex, and Green's identity above applies
on the whole sector with no excision. Since Δv = 0 on S, and ∂_n(q + v) = ∂_n h_Λ = 0 both on the edge (reflection
in the edge line) and on the two rays (reflection in the lines through the centre and a
vertex, which are lattice symmetries: reflection in the line of angle π/6 exchanges a and
a e^{iπ/3}), the field part equals −(1/π)∮_{∂S} v̇ ∂_n h_Λ dℓ = 0. Thus the field part
vanishes for every admissible variation,
in particular for the variation of Z induced by moving (d, m, w). For the domain variation we use the original field on the moving facet and the finite action (7.2) on a rotating ray. Holding the angles fixed keeps the share of the pole subtraction fixed.
(d) Moving the facet at fixed angles (V_n = δd on the facet, 0 on the rays) changes J by
δd ∫_edge [−2(h_Λ − h_v) − |∂_τ h_Λ|²/(2π)] dℓ = δd · R · α (mean pressure times edge length,
|∇h_Λ| = |∂_τ h_Λ| on the edge because ∂_n h_Λ = 0), and the area by δd · R (the edge
length); hence ∂_d f = Rα − αR = 0.
(w) Rotating the ray θ_+ by δ at fixed d and θ_−: from (7.2), ∂J/∂θ_+ = g(θ_+) + (field part) =
g(θ_+), where g is the integrand of (7.2) at θ_+ = π/6: L(θ_+) = R, F(R) = 0, and on the ray
|∇v|² = (G′ − q′)² (the angular derivative of h_Λ vanishes on the vertex ray by symmetry),
so g(θ_+) = Q_disk/(2π) − loss/(2π) = β + αR²/2 (Lemma 7.3). The area derivative is
L(θ_+)²/2 = R²/2 and ∂(2βw)/∂θ_+ = β. Hence ∂f/∂θ_+ = 0, and by symmetry ∂f/∂θ_− = 0, which
gives ∂_w f = ∂_m f = 0 (∂_m f = 0 also follows from f(d, −m, w) = f(d, m, w)). ∎

## 9. The sector inequality (computer-assisted lemma)

**Lemma 9.1 (S).** For every (d, m, w) ∈ (D),

    f(d, m, w) ≥ 0,   with equality only at (d_*, 0, π/6);   i.e.   J ≥ α · area + 2βw + γ.   (S)

Write J₁₂(θ) for the finite version of the integrand in (7.2). At Gauss nodes u_j with weights ω_j put θ_j = m + wu_j and s_j = (d/cos θ_j)². The finite calibrated action is

    Q(d,m,w) = w Σ_j ω_j [J₁₂(θ_j) − α s_j/2 − β] − γ.

This puts the area correction inside the same quadrature as the action. The finite evaluation uses (a) Φ and its s-derivative from the surrogate Φ_12 := −log(C_12(s) S_8(C_12(s)²)/𝒩) + π(s − R²), where
C_12 is the degree-12 Taylor polynomial of C(s) in s − d_*², S_8(c) := Π_{j=1}^{8}
[(1 − t_j)² + 4t_j c], 𝒩 := C_12(R²) S_8(C_12(R²)²); (b) the harmonic series truncated to
n = 6, 12, …, 72 (twelve terms) with certified interval coefficients; (c) the θ-integral
replaced by the 96-point Gauss–Legendre rule on u ∈ [−1, 1], θ = m + wu, nodes and weights
enclosed rigorously by Arb; (d) all constants (α, β, γ, C, π, d_*², R², σ², polynomial
coefficients) taken as the interval enclosures in `constants.hpp`. Q and its derivatives to
third order in (d, m, w) are evaluated in interval arithmetic (`interval_jet.hpp`: outward-
rounded binary64 enclosures for +, −, ×, ÷ and squares; MPFR with directed rounding for √, log, sin and
cos; monotonicity ranges checked; forward-mode jets with product and chain rules).

**Uniform error.** For each admissible triple the estimate `exactMargin_finite_error` gives |f − Q| ≤ 19/10¹⁴. The finite evaluation uses the 96-node rule, and the analytic bounds account for the quadrature error, the omitted harmonic modes and the truncation of the edge trace.

**Reference box.** On [0.5372, 0.5374] × [0, 0.0003] × [0.5232, 0.5239], the Hessian enclosure, Lemmas 8.4–8.5 and Taylor's theorem give

    f(d,m,w) ≥ 0.0018 ((d−d_*)² + m² + (w−π/6)²).

The theorem `SectorJet.SharedHessian.local_sector_quadratic` in the Lean library proves this estimate throughout the box.

**Replaying the local leaves.** The stand-alone Python and C++ checkers accept a local leaf when its three coordinate intervals lie within the binary64 radius `0.0005` about $(d_*,0,\pi/6)$. The curvature estimate uses the smaller rational box above. Lean checks its six endpoint inequalities in `Box.withinLocal` for each local leaf. [Python checker](certificate/inputs/verify_partition.py) · [C++ checker](certificate/inputs/sector_bounds.cpp) · [Lean box and containment test](SectorCover.lean)

For a stand-alone replay, run `python3 replay.py --partition-only` in the certificate directory to check the tree. In the cover trace, select the rows tagged `L` (one-based rows 15853, 15860, 15872 and 15877). Their first six hexadecimal fields after the tag are the lower and upper endpoints in $d,m,w$ order. Reading each field `s` as an exact dyadic rational with `float.fromhex(s).as_integer_ratio()`, take the least lower endpoint and greatest upper endpoint in each coordinate. The resulting six comparisons put every point of all four leaves in the curvature box. [Replay instructions](certificate/REPLAY.md) · [Cover trace](certificate/cover/cover.steps)

| Coordinate | Box lower bound ≤ least leaf endpoint | Greatest leaf endpoint ≤ box upper bound |
| --- | --- | --- |
| $d$ | $5372/10000 \le 2419469907342695/2^{52}$ | $4839683762829273/2^{53} \le 5374/10000$ |
| $m$ | $0 \le 0$ | $4998995586381251/2^{64} \le 3/10000$ |
| $w$ | $5232/10000 \le 589176054522839/2^{50}$ | $2359145133905019/2^{52} \le 5239/10000$ |

**Remaining boxes.** The subdivision starts with outward-rounded endpoints enclosing [σ/2,R] × [0,1.11] × [0,1.11]. Of its 17,337 nodes, 8,668 split, 1,779 violate a domain constraint and four are contained in the reference box. The remaining 6,886 are numerical boxes. Write c for the centre of the box, r_i for its radii
and g_i for the upper bound on |∂_i Q(c)| from the corresponding gradient interval.

V — direct interval evaluation of Q on the box.
M — the mean-value bound Q(c) − Σ_j r_j · sup_box |∂_j Q|.
Q — the scaled-diagonal quadratic bound with exact per-coordinate minimisation, which is
    the routine `quadratic_lower` of `sector_bounds.cpp`. With H an interval enclosure of
    the Hessian of Q on the box and the fixed positive scaling vector v (the binary64 value nearest 0.1, followed by 1 and 1), put

        λ_i := inf H_ii − Σ_{j≠i} sup|H_ij| · v_j/v_i .

    Then xᵀHx ≥ Σ_i λ_i x_i² for every x and every symmetric H in the enclosure, by
    |x_i||x_j| ≤ ½(v_j/v_i · x_i² + v_i/v_j · x_j²); hence, on the box,

        inf Q ≥ Q(c) + Σ_i min_{|t| ≤ r_i} ( −|g_i| t + λ_i t²/2 )
              = Q(c) + Σ_i [ −g_i²/(2λ_i)            if λ_i > 0 and |g_i| ≤ λ_i r_i,
                             −|g_i| r_i + λ_i r_i²/2  otherwise ],

    the displayed formula giving the exact scalar minimum. The implementation rounds the bound outwards. In the positive-curvature case it uses the unrestricted minimum when g_i ≤ the upper endpoint of λ_i r_i. An ambiguous comparison then still gives a lower bound. Otherwise the constrained minimum is at the endpoint. For method Q the enclosure H is the engine's
    interval Hessian over the whole box.
T — the same routine `quadratic_lower`, with H taken instead as the Hessian at the centre
    widened entrywise by Σ_j r_j × the enclosed third derivatives on the box (used only in
    a neighbourhood of the reference).
The external checker recomputed a lower bound over each numerical box, using 51 value bounds, 628 mean-value bounds, 6,036 interval Hessian bounds and 171 third-derivative refinements. The smallest returned lower bound was 1.8039872875022064 × 10⁻¹⁰. This exceeds 10⁻¹⁰, and subtracting 19/10¹⁴ still leaves a strictly positive margin at every admissible point in a numerical box. The partition covers the domain. The reference-box estimate gives nonnegativity with equality only at the reference. ∎

The [replay package](certificate/REPLAY.md) contains the checker and the exact subdivision. The [Lean library](README.md) derives the main statements from these 6,886 bounds. The external interval calculation supplies all of these bounds. The finite premise quantifies over the entire closed numerical box. The exact-to-finite error is needed only on its intersection with (D). The Lean proofs discharge the finite premise on 152 of the numerical leaves, leaving 6,734 to the external checker.

## 10. Summation over a cell and over the configuration

**Lemma 10.1 (per cell).** For every clipped cell K_i with flat area A_i and m_i facets,

    Σ_{sectors of K_i} (sector action) ≥ α A_i + 2πβ + γ m_i.

*Proof.* Lemma 7.1 with the decomposition of Section 7 writes the cell's dual expression
as Σ_straight J + Σ_circ J_circ. By Lemmas 5.4, 9.1 and 8.2, each straight sector gives
≥ α·area + β·angle + γ and each circular sector = α·area + β·angle. The areas sum to A_i
and the angles to 2π. ∎

**Lemma 10.2 (Euler).** Σ_i m_i ≤ 6N − 12 for N ≥ 3.

*Proof.* Each positive-length facet of K_i maps back to a subarc of an edge of the spherical
Voronoi diagram of X. Its gnomonic image on a fixed bisector is a single interval by
convexity. Thus each Voronoi edge is counted at most twice. The diagram is a cell
decomposition of S² with N faces, E edges and V vertices; for N ≥ 3 every edge is an arc
with two endpoints and every vertex has degree ≥ 3. There is no boundary component without
a vertex: such a component of ∂V_i would be a single great circle, i.e. H_{ij} ⊆ H_{ik} for
every k, which forces x_i − x_j = λ(x_i − x_k) with λ > 0; taking norms on the unit sphere
gives (λ − 1)(1 − x_i·x_k) = 0, hence λ = 1 and x_j = x_k, impossible for N ≥ 3. Nor does
connectivity of the 1-skeleton have to be assumed: if it has c ≥ 1 components then
V − E + F = 1 + c, and with 2E ≥ 3V this gives E ≤ 3N − 3 − 3c ≤ 3N − 6. In the connected
case (c = 1) this is Euler's formula V − E + N = 2 together with 2E ≥ 3V, giving
E ≤ 3N − 6. (For three points, or for points on a
common great circle, the diagram consists of N lunes meeting at two antipodal vertices:
E = N ≤ 3N − 6.) ∎

**Lemma 10.3 (area).** Σ_i A_i ≤ N (1 + 4πR²/N)^{3/2} ≤ N + 6πR² √(1 + 4πR²/3) < N + 11.73
for N ≥ 3.

*Proof.* From Lemma 11.1 below, dA_flat = ρ²(1 + r²/ρ²)^{3/2} dA_sph ≤ ρ²(1 + R²/ρ²)^{3/2} dA_sph
on each clipped cell; the clipped cells are disjoint, so Σ A_i ≤ ρ²(1 + R²/ρ²)^{3/2} · 4π =
N(1 + x)^{3/2} with x = 4πR²/N. Since (1 + x)^{3/2} − 1 ≤ (3/2) x √(1 + x) and x ≤ 4πR²/3 for
N ≥ 3, the second bound follows; 6πR² ≈ 7.2552, √(1 + 4πR²/3) ≈ 1.6163. ∎

**Corollary 10.4.** Σ_i Σ_sectors (sector action) ≥ R0 N − 0.587.

*Proof.* Sum Lemma 10.1: ≥ αΣA_i + 2πβN + γΣm_i. As α < 0 and ΣA_i < N + 11.73,
αΣA_i ≥ αN − 0.05·11.73 ≥ αN − 0.587. As γ < 0 and Σm_i ≤ 6N − 12, γΣm_i ≥ 6γN − 12γ ≥ 6γN.
Then (8.1) gives (α + 2πβ + 6γ)N = R0 N. ∎

## 11. The gnomonic transfer

**Lemma 11.1 (metric factors).** In the chart of Section 4, with r = ρ tan φ,

    dA_sph = ρ^{−2} b(r) r dr dθ,   b(r) := (1 + r²/ρ²)^{−3/2},
    |∇_{S²} u|² dA_sph = [ u_r² μ(r) + (u_θ²/r²) μ(r)^{−1} ] r dr dθ,   μ(r) := (1 + r²/ρ²)^{1/2},

and 0 ≤ μ − 1 ≤ r²/(2ρ²), 0 ≤ 1 − μ^{−1} ≤ r²/(2ρ²), 0 ≤ 1 − b ≤ 3r²/(2ρ²).

*Proof.* The round metric is dφ² + sin²φ dθ² with dφ = dr/(ρ(1 + r²/ρ²)) and
sin φ = (r/ρ)(1 + r²/ρ²)^{−1/2}; substitute. The inequalities are elementary for x = r²/ρ² ≥ 0:
√(1+x) − 1 ≤ x/2, 1 − (1+x)^{−1/2} ≤ x/2, 1 − (1+x)^{−3/2} ≤ 3x/2. ∎

**Lemma 11.2 (transfer of the three terms).** Let v_i := Z − q on K_i and let
E_ren,i := E_ren,K_i(Z) be the flat renormalised energy of cell i. Then

    (z_X)_reg(x_i) = v_i(0) − log ρ,
    (N/2π) ∫_{S²} z_X dA = 2 Σ_i ∫_{K_i} Z b dA_flat,
    E_ren(z_X) = Σ_i E_ren,i − N log ρ + Σ_i err_i,   err_i := (1/2π) ∫_{K_i} [ Z_r²(μ − 1) + (Z_θ²/r²)(μ^{−1} − 1) ] dA_flat,

so that, with (3.1),

    E(X) − IN² ≥ Σ_i [ 2v_i(0) − 2∫_{K_i} Z dA_flat − E_ren,i ] − N log ρ − 2Σ_i ∫_{K_i} Z (b − 1) dA_flat − Σ_i err_i.   (11.1)

*Proof.* The first identity is Lemma 6.4(iv). The second is Lemma 11.1 with N/(2πρ²) = 2
and z_X = 0 outside the clipped cells. For the third, the geodesic ball B_ε(x_i) is
{r < ρ tan ε} in chart i (for ε < π/2) and lies inside K_i for small ε; by Lemma 11.1,
(1/2π)∫_{K_i ∖ B_ε}|∇z_X|² dA_sph = (1/2π)∫_{K_i ∖ {r<ρ tan ε}}|∇Z|²_flat dA_flat + err_i + o(1) =
E_ren,i + log(1/(ρ tan ε)) + err_i + o(1); summing over i, subtracting N log(1/ε) and
letting ε → 0 (log(tan ε/ε) → 0) gives the claim. Then (11.1) follows from (3.1) by
dropping E(h_X − z_X) ≥ 0 and using Lemma 7.1's left side for each cell. ∎

**Lemma 11.3 (pointwise bounds on the trial).** On every straight sector of positive width with parameters in
(D) and on every circular sector, for 0 < r ≤ L(θ) resp. r ≤ R,

    |Z| ≤ −log r + 36,   |Z_r| ≤ 21/r + 800 r,   |Z_θ| ≤ 3 + 6300 r².                        (11.2)

*Proof.* Straight sectors. Since m + w ≤ 1.0988, A := 6w/π ≤ 2.1 and the angular multipliers
satisfy |ε_k + η(cos 6kφ − ε_k)| ≤ 1 + 2η ≤ 10 ≤ 20. By (2.4), Σ|a_n| r^n ≤ 1/6 and
Σ n|a_n| r^n ≤ 1 for r ≤ R. Hence |U| ≤ 20/6, |U_r| ≤ 20/r, |U_θ| ≤ A Σ n|a_n| r^n ≤ 3 (using
∂_θ cos(6kφ) = −(6k/A) sin(6kφ), so U_θ = −A Σ_k 6k a_{6k} r^{6k} sin(6kφ)). Also
|q(r)| ≤ −log r + πR²/2 for r ≤ R < 1, |C| < 2, and at the facet |q(L(θ))| ≤ −log(σ/2) +
πR²/2 < 2, |F| ≤ 20, so |δ| ≤ 20 + 2 + 2 + 20/6 < 30. Therefore |Z| ≤ −log r + πR²/2 + 2 +
20/6 + 30 < −log r + 36. Next Z_r = q′ + U_r + 2rδ/L(θ)² with L(θ) ≥ d ≥ σ/2, so
|Z_r| ≤ 1/r + πr + 20/r + 2r·30/(σ²/4) ≤ 21/r + (π + 754) r ≤ 21/r + 800 r. Finally
Z_θ = U_θ + (r/L(θ))² [δ′ − 2δ tan θ] and, with |Φ′(s)| ≤ 100, s ≤ R², |U_r L| ≤ 20,
|δ′ − 2δ tan θ| ≤ (2R²·100 + 1 + πR² + 20 + 60) tan(1.11) + 3 < 500, so
|Z_θ| ≤ 3 + (4r²/σ²)·500 ≤ 3 + 6300 r². Circular sectors: Z = G = q + C + Σ ε_k a_{6k} r^{6k}
satisfies |G| ≤ −log r + πR²/2 + 2 + 1/6, |G′| ≤ 1/r + πr + 1/r, G_θ = 0. ∎

**Lemma 11.4 (explicit transfer constants).**

    | 2 Σ_i ∫_{K_i} Z (b − 1) dA_flat | ≤ 12π B,   B := ∫_{B_R} (−log r + 36) r² dA = 2πR⁴(−(log R)/4 + 1/16 + 9),   12πB < 322.209;
    | Σ_i err_i | ≤ D,   D := 2π ( 450 R² + 80,660,000 R⁶/6 ) < 4,817,583.975.

*Proof.* Each K_i ⊂ B_R in its chart. By Lemma 11.1 and (11.2), the first term is at most
2 Σ_i (3/(2ρ²)) ∫_{B_R} (−log r + 36) r² dA = (3N/ρ²) B = 12π B, using ∫_0^R r³ log r dr =
R⁴ log R/4 − R⁴/16. For the second, Lemma 11.1 gives |err_i| ≤ (1/2π)(1/(2ρ²)) ∫_{K_i}
(Z_r² + Z_θ²/r²) r² dA ≤ (1/(4πρ²)) ∫_{B_R} [(21 + 800r²)² + (3 + 6300r²)²] dA, and
(21 + 800r²)² + (3 + 6300r²)² ≤ 2(441 + 640000 r⁴) + 2(9 + 39,690,000 r⁴) = 900 + 80,660,000 r⁴;
summing N cells and using N/(4πρ²) = 1 gives D. Numerically R² ≈ 0.384900, R⁶ ≈ 0.0570222488, and D ≈ 4,817,583.9741. ∎

## 12. Proof of Theorem A

Let N ≥ 3 and δ(X) ≥ 2/√N. Sections 4–6 construct z_X; Lemma 6.4 makes Lemma 3.2 applicable.
By (11.1), Lemma 7.1 applied to each cell (its left side equals its right side, which is
the sum of the sector actions by Lemmas 7.2–7.3), Corollary 10.4 and Lemma 11.4,

    E(X) − IN² ≥ R0 N − 0.587 − N log ρ − 12πB − D
              ≥ R0 N − (N/2) log N + (N/2) log(4π) − 0.587 − 322.209 − 4,817,583.975,

since −N log ρ = −(N/2) log(N/(4π)). By Lemma 2.2, R0 + (1/2) log(4π) = C_BHS, and
0.587 + 322.209 + 4,817,583.975 = 4,817,906.771 < 5,000,000. This is (0.1). ∎

The constant 5,000,000 is crude; it is dominated by the term 80,660,000 R⁶/6 of D, which
comes from squaring the pointwise bound 6300 r² on Z_θ.

## References

[BDS] J. S. Brauchart, P. D. Dragnev and E. B. Saff, Riesz external field problems on the hypersphere and optimal point separation, Potential Anal. 41 (2014), 647–678, [arXiv:1310.2765](https://arxiv.org/abs/1310.2765).

[BHS] J. S. Brauchart, D. P. Hardin and E. B. Saff, The next-order term for optimal Riesz and logarithmic energy asymptotics on the sphere, Contemp. Math. 578 (2012), 31–61, [arXiv:1202.4037](https://arxiv.org/abs/1202.4037).

[BS] L. Bétermin and E. Sandier, Renormalized energy and asymptotic expansion of optimal logarithmic energy on the sphere, Constr. Approx. 47 (2018), 39–74, [arXiv:1404.4485](https://arxiv.org/abs/1404.4485).

[CS] A. Selberg and S. Chowla, On Epstein’s zeta-function, J. reine angew. Math. 227 (1967), 86–110, [doi:10.1515/crll.1967.227.86](https://doi.org/10.1515/crll.1967.227.86).

[Dr] P. D. Dragnev, On the separation of logarithmic points on the sphere, in: Approximation Theory X: Abstract and Classical Analysis (C. K. Chui, L. L. Schumaker and J. Stöckler, eds.), Vanderbilt Univ. Press (2002), 137–144.

[KSS] A. B. J. Kuijlaars, E. B. Saff and X. Sun, On separation of minimal Riesz energy points on spheres in Euclidean spaces, J. Comput. Appl. Math. 199 (2007), 172–180, [arXiv:math-ph/0503063](https://arxiv.org/abs/math-ph/0503063).

[O] OpenAI, Triangular minimality for planar Coulomb renormalized energy, preprint, 23 September 2026, <https://github.com/openai/math/blob/main/preprints/Triangular-minimality-for-planar-Coulomb-renormalized-energy-September-23-2026/paper.pdf>.

[RSZ] E. A. Rakhmanov, E. B. Saff and Y. M. Zhou, Minimal discrete energy on the sphere, Math. Res. Lett. 1 (1994), 647–662, [doi:10.4310/MRL.1994.v1.n6.a3](https://doi.org/10.4310/MRL.1994.v1.n6.a3).

[Sm] S. Smale, Mathematical problems for the next century, Math. Intelligencer 20 (1998), 7–15, [doi:10.1007/BF03025291](https://doi.org/10.1007/BF03025291).

[SS] E. Sandier and S. Serfaty, From the Ginzburg–Landau model to vortex lattice problems, Comm. Math. Phys. 313 (2012), 635–743, [arXiv:1011.4617](https://arxiv.org/abs/1011.4617).

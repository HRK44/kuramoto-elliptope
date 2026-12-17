"""Seven-page research note with the classification theorem."""

from layout import Layout, L, R, slate, teal, span
from publication import THEOREM_NAME, REPOSITORY

doc = Layout(
    "paper/Graph_Elliptope_Theorem.pdf",
    THEOREM_NAME,
    "Research note prepared with OpenAI",
    pages=7,
    # Page-specific changes to font size, line spacing and paragraph spacing.
    spacing={
        2: (-.10, -.78, -.6),
        3: (0, .65, .9),
        4: (0, -.30, -.3),
        5: (-.10, -.78, -.6),
        6: (-.14, -.65, -.5),
        7: (-.14, -.53, -1),
    },
)
begin, end, ref = doc.begin, doc.end, doc.ref
p, sub, math, gap = doc.paragraph, doc.sub, doc.math, doc.gap
line, rect, txt = doc.line, doc.rect, doc.txt

begin(1,'THEOREM AND COROLLARY',THEOREM_NAME,30)
p('Strict local minima of the Kuramoto energy classify the attracting fixed points of correlation rounding on dense graphs. The same degree threshold governs both problems.',n=11.85,lead=15.9,after=6)

sub('Setup')
p('Let G = (V, E) be a finite simple graph with n ≥ 2 labeled vertices and minimum degree δ. Its elliptope K consists of the edge entries of all real correlation matrices [1]. Starting at x in K, iterate by choosing any maximizer in T(x), where')
math(r'K=\{(C_{ij})_{ij\in E}: C=C^\top\succeq 0,\ C_{ii}=1\},\qquad T(x)=\underset{y\in K}{\mathrm{argmax}}\ \langle x,y\rangle .',15.3)
p('A fixed point attracts if every nearby feasible start converges to it for every tie choice. Cuts have entries sᵢsⱼ with sᵢ = ±1. For complete graphs, exactly the cuts attract [2, Theorem 20]. On G, with phases modulo 2π, define')
math(r'V_G(\theta)=\sum_{\{i,j\}\in E}\left(1-\cos(\theta_i-\theta_j)\right).',15.3)
p('Identify phase configurations related by a common rotation or reflection. A local minimum is strict modulo these symmetries if all sufficiently close configurations outside its orbit have larger energy.',after=11)
top=doc.y
rect(L,doc.y,R-L,161)
rect(L,doc.y,3,161,teal)
gap(10)
txt(L+15,doc.y+10,'Theorem 1     ·     Kuramoto–Elliptope Theorem','bold',13.6,teal)
txt(R-15,doc.y+10,'VERIFIED IN LEAN 4','bold',9.4,teal,1)
gap(23)
p('Suppose (δ + 1)/n ≥ 11/16. Every attracting fixed point has a unique correlation matrix completion of rank at most two. The attracting fixed points are precisely',n=11.38,lead=15.2,x=L+15,width=R-L-31,after=5)
math(r'x_{ij}=s_i s_j\cos\left(\frac{\theta_i-\theta_j}{2}\right),\qquad \{i,j\}\in E,\quad s_i\in\{-1,1\},',15.7,after=7)
p('where θ represents a strict local minimum of the energy modulo these symmetries. Each orbit gives exactly 2ⁿ⁻¹ distinct attracting points. Different orbits give disjoint sets, and the synchronized orbit gives exactly the cuts.',n=11.38,lead=15.2,x=L+15,width=R-L-31,after=0)
doc.y=top+168

sub('Corollary 2     ·     Sharp threshold for the rounding iteration')
p('Assume the circle theorems in [5, 6]. If δ/(n − 1) ≥ μ*, all attracting fixed points are cuts. For every ε > 0, arbitrarily large simple graphs with δ/(n − 1) > μ* − ε admit a noncut attracting point. In particular,')
math(r'\sup_{G\ {\rm with\ a\ noncut\ attractor}}\frac{\delta(G)}{|V|-1}=\mu_* = 0.692907706369586363\ldots\ .',16.7,after=10)
p('Page 6 gives the exact value. The conclusion concerns local attraction only.',n=11.3,lead=15)
line(L,doc.y+2,R,doc.y+2)
gap(11)
p('Lean 4 verifies Theorem 1. Only Corollary 2 assumes the two circle results in [5, 6].',n=10.45,lead=14.1,co=slate,after=3)
repo_label = 'Formal proof and verification instructions    ·    ' + REPOSITORY.removeprefix('https://')
txt(L,doc.y+9,repo_label,'bold',10.45,teal)
baseline = doc.height - doc.y
doc.canvas.linkURL(REPOSITORY, (L,baseline-13,L+span(repo_label,'bold',10.45),baseline+1),thickness=0)
gap(14)
end()

begin(2,'PROOF     /     THE ITERATION','Why a local maximum attracts')
p('Let K be the graph elliptope. It is compact and convex. It is also semialgebraic, meaning that finitely many polynomial conditions and Boolean operations describe it. Indeed, the positive semidefinite constraint uses principal minors, and coordinate projection preserves semialgebraicity by Tarski–Seidenberg [3].')

sub('1    Attraction is equivalent to strict local maximality of squared norm')
p('For x in K and y in T(x), the admissible choice x gives ⟨x, y⟩ ≥ ‖x‖². Expanding the distance yields')
math(r'\Vert y\Vert^2\ \geq\ \Vert x\Vert^2+\Vert y-x\Vert^2.',16,num=1)
p('A distinct starting point with at least the same norm as a proposed attractor cannot converge to it. Even one nonzero step would put the norm strictly above the target. This proves necessity.')
p('Conversely, suppose x is a strict local maximum. If a different y in K satisfied ⟨x, y⟩ ≥ ‖x‖², points on the segment from x toward y would immediately have larger norm. Thus T(x) consists only of x.')
p('The fixed points form a semialgebraic set, since the condition ⟨u, v⟩ ≤ ‖u‖² for every v in K is a quantified polynomial condition. If x were a limit of other fixed points, analytic curve selection [3] would give a differentiable arc c(t) of other fixed points tending to x as t decreases to zero. For each interior t, the function s ↦ ⟨c(t), c(s)⟩ has a maximum at s = t. Then ⟨c(t), c′(t)⟩ = 0, so the arc has constant norm equal to ‖x‖. Strictness rules this out.')
p('Take a closed ball of radius R around x in which x is the only fixed point and strictly beats every other feasible point in norm. The graph of T is closed by continuity of the objective. Compactness and T(x) = {x} therefore give a radius 0 < ρ < R whose entire ball maps inside the R-ball.')
p('Start within ρ, sufficiently close to x to beat the maximum norm on the compact feasible shell between ρ and R. By (1) every iterate stays within ρ. The norms are bounded, so the squared steps are summable. Every cluster point is fixed by closedness, hence is x. This proves convergence for every tie choice.')

sub('2    Realize the correlations as inner products')
p('Any feasible completion C is a Gram matrix XXᵀ of unit row vectors xᵢ in real n-space. On unit vectors in any ambient dimension m ≥ 2 define')
math(r'F_m(X)=\sum_{\{i,j\}\in E} (x_i^\top x_j)^2.',15.4,num=2)
p('A local maximum of squared norm on K lifts to a local maximum of (2) for every representing X by continuity. Conversely, a strict local maximum of (2) for m = n, modulo a common orthogonal transformation, gives a strict local maximum on K. To see this first pass to full Gram matrices using the continuous positive semidefinite square root. Two factorizations of a given Gram matrix differ only by an orthogonal transformation.')
p('The resulting full matrix must be the unique completion of its visible entries. A second one would give a whole line segment of completions at unchanged objective. Compactness now forces all completions of nearby edge vectors to approach this matrix as the edge vectors converge. Strictness passes to K.')
end()

begin(3,'PROOF     /     THE RANK BOUND','Two tests for a local maximum')
p('We prove that any local maximum of (2) spans at most a plane whenever (δ + 1)/n ≥ 11/16. The dimension m is unrestricted. Assume the span has dimension r ≥ 3 and work in that span. Add loops for counting, so A is adjacency plus identity, B has entries 1 − Aᵢⱼ, k = 11/16 and h = 1 − k = 5/16. Each row of B sums to at most hn. Averages below are uniform over vertices or independent ordered pairs, including equal pairs.')
math(r'P_i=x_i x_i^\top,\quad t_{ij}=x_i^\top x_j,\quad M=\mathbb{E}_i P_i,\quad S_i=\mathbb{E}_j A_{ij}P_j,\quad \lambda_i=x_i^\top S_i x_i.',14.5)
p('Let a ≥ b ≥ … be the eigenvalues of M. They are positive and sum to 1. Write p = tr(M²) = E t² and λ̄ = E λᵢ = E Aᵢⱼ t², with t standing for tᵢⱼ. The added loops contribute only a constant to the objective.')

sub('3    An upper bound from single-vector changes')
p('With all other vectors fixed, xᵢ maximizes a Rayleigh quotient locally and so is a top eigenvector. Adding Pᵢ/n afterward preserves that property. Thus Sᵢxᵢ = λᵢxᵢ, tr Sᵢ ≥ k and M ≽ Sᵢ ≽ λᵢPᵢ. Conjugating by the inverse square root of M gives λᵢ xᵢᵀM⁻¹xᵢ ≤ 1. For any common lower bound 0 < ℓ ≤ λᵢ ≤ a,')
math(r'r=\mathbb{E}_i x_i^\top M^{-1}x_i\ \leq\ \mathbb{E}_i\frac{1}{\lambda_i}\ \leq\ \frac{a+\ell-\bar{\lambda}}{a\ell},\qquad \ell\leq\frac{1}{r},\quad \bar{\lambda}\leq a+\ell-ra\ell.',14.3,num=3)
p('The second inequality follows by bounding 1/x by its chord on [ℓ, a]. The trace of M − Sᵢ is at most h. Testing Sᵢ on the first one and first two eigenvectors of M, and using its own trace, gives')
math(r'\lambda_i\ \geq\ \max\{ k/r,\ a-h,\ (a+b-h)/2\}.',15,num=4)

sub('4    A lower bound from collective changes')
p('For each matrix H in a Frobenius-orthonormal basis of the real symmetric r × r matrices, move all vectors at once. Set vᵢ = (I − Pᵢ)Hxᵢ and normalize xᵢ + s vᵢ to unit length. For each pair the coefficient of s² in its squared inner product is')
math(r'(v_i^\top x_j+x_i^\top v_j)^2 + 2t\,v_i^\top v_j - t^2(\Vert v_i\Vert^2+\Vert v_j\Vert^2).',15)
p('Sum over H. The three terms use the following identities.')
math(r'\sum_H (v_i^\top x_j+x_i^\top v_j)^2=2(1-t^2)^2,\quad \sum_H v_i^\top v_j=\frac{(r-3)t+2t^3}{2},\quad \sum_H\Vert v_i\Vert^2=\frac{r-1}{2}.',14.2)
p('Each follows by expanding with the completeness identity for symmetric matrices,')
math(r'\sum_H (u^\top Hv)(w^\top Hz)=\frac{(u^\top w)(v^\top z)+(u^\top z)(v^\top w)}{2}.',14.2)
p('The summed coefficient is 2f(t) for f(t) = (1 − t²)(1 − 2t²), also the rank-one identity in [4]. It must be nonpositive after summing over the graph. Since f(t) ≤ 1 − t², the missing pairs give')
math(r'1-3p+2\mathbb{E}t^4=\mathbb{E}f(t)\leq\mathbb{E} B_{ij}f(t)\leq h-p+\bar{\lambda}.',14.7,num=5)
end()

begin(4,'PROOF     /     THE RANK BOUND','Excluding every rank above two')

sub('5    The fourth moment',0)
p('Let U be the average of the tensors xᵢ raised to the fourth tensor power. Contracting any two indices gives M, and the squared Frobenius norm of U is E t⁴. Define D as below. Let V be the symmetrization of I ⊗ D, averaging over the six choices of positions for the two indices of I.')
math(r'D=\frac{6M}{r+4}-\frac{3I}{(r+2)(r+4)},\qquad \mathrm{Tr}_{12}V=\frac{(r+4)D+\mathrm{tr}(D)I}{6}=M.',14.5)
p('Every two-index trace of U − V vanishes, so ⟨U − V, V⟩ = 0. This gives E t⁴ ≥ ⟨U, V⟩ = tr(MD). Substitution in (5) yields the lower bound')
math(r'\bar{\lambda}\ \geq\ L_r(p)\ :=\ k-\frac{6}{(r+2)(r+4)}-\frac{2(r-2)}{r+4}\,p.',15,num=6)

sub('6    Four or more dimensions')
p('Since min λᵢ ≤ 1/r by (3), (4) gives a ≤ h + 1/r and a + b ≤ h + 2/r. Using ℓ = k/r in (3) gives λ̄ ≤ ha + k/r ≤ h² + 1/r. The sum p of squared eigenvalues satisfies')
math(r'p\leq a^2+b(1-a)\leq\max\{p_1,p_2\},\qquad p_1=h/2+1/r,\quad p_2=h^2+(1+h)/r.',14.2)
p('Indeed p ≤ a if a ≤ p₁. Otherwise substitute b ≤ h + 2/r − a. The resulting convex quadratic has its maximum at an endpoint of [p₁, h + 1/r]. Write w = r − 4. Direct subtraction gives')
math(r'L_r(p_1)-h^2-1/r=\frac{71w^2+706w+144}{256(w+6)(w+8)},',14.3,after=6)
math(r'L_r(p_2)-h^2-1/r=\frac{101w^3+1190w^2+3008w+96}{256(w+4)(w+6)(w+8)}.',14.3)
p('Both are positive for w ≥ 0. Since Lᵣ decreases with p, the lower bound exceeds the upper bound.')

sub('7    Three dimensions')
p('Write c = 1 − a − b for the smallest eigenvalue. Hold c fixed and put ℓ = (k − c)/2, d = ℓ + h and u = max{ℓ, a − h}. By (3) and (4), u ≤ 1/3 and λ̄ ≤ a + u − 3au. Consider the gap')
math(r'g(a)=L_3\left(a^2+(1-a-c)^2+c^2\right)-(a+u-3au).',14.6)
p('If a ≤ d, then u = ℓ. The gap is nonincreasing up to d since a ≥ b and 1 − 3ℓ ≥ 0. If a > d, then u = a − h. On that branch the derivative is increasing with a and satisfies')
math(r"g'(a)=-\frac{4}{7}(a-b)-2+6a-3h,\qquad g'(d^+)=1-3c-\frac{4h}{7}.",14.3)
p('Since a > d and b ≥ c imply 3c < k, this right derivative is positive whenever the second branch is needed. In either case the gap is at least')
math(r'g(d)=\frac{9}{28}\left(c-\frac{1}{3}\right)^2+\frac{11}{35840}>0.',15.1)
p('This contradicts (3) and (6), completing the rank bound.',f='bold',co=teal)
end()

begin(5,'PROOF     /     SHARPNESS','Why the planar examples survive')
p('A rank bound gives only the upper half of the result. A maximum among vectors in the plane might become a saddle when extra coordinates are available. The following argument rules out this failure.')

sub('8    Tilting out of the plane')
p('Let X have n unit rows spanning a plane, and suppose it locally maximizes F₂. Use A, B and λᵢ as before. Write G₀ = XXᵀ, D = diag(λᵢ). For a normal direction give row i height s zᵢ, multiplying its planar component by √(1 − s²zᵢ²). The negative of the coefficient of s² in F, divided by n, equals')
math(r'z^\top Q z,\qquad Q=D-\frac{A\circ G_0}{n},\qquad QX=0.',16,num=7)
p('Here ∘ is entrywise multiplication. Expanding one edge gives t²(zᵢ² + zⱼ²) − 2tzᵢzⱼ for the negative coefficient. The added loops cancel. The last identity is stationarity Sᵢxᵢ = λᵢxᵢ. Different normal coordinates contribute separate copies of this form.')
p('The two columns of X correspond to rigid tilts. For z orthogonal to both columns, G₀z = 0. Each absolute row sum of (B ∘ G₀)/n is at most h. Since λᵢ ≥ k/2 by the planar trace bound,')
math(r'z^\top Qz=z^\top\left(D+\frac{B\circ G_0}{n}\right)z\ \geq\ (k/2-h)\Vert z\Vert^2=\frac{1}{32}\Vert z\Vert^2.',15,num=8)
p('To remove the rigid tilts, take any nearby n × m configuration Y, with the original X extended by zeros. Apply a common orthogonal change close to the identity that makes the row space of XᵀY the first coordinate plane. This is possible since XᵀX is invertible and the two rows vary continuously. The new normal block Z satisfies XᵀZ = 0.')
p('Normalize each remaining planar row to obtain nearby planar unit vectors. Holding these unit vectors fixed, the normal derivative at Z = 0 vanishes by reflection. By continuity, (8) keeps the negative Hessian positive definite on this fixed subspace in a neighborhood. Taylor’s theorem therefore gives a strict loss whenever Z ≠ 0. Planar local maxima persist in every dimension, with strictness modulo common orthogonal transformations preserved.')

sub('9    Uniqueness of completion')
p('Let x be any local maximum of squared norm on K. Every completion lifts by §2 to a local maximum of (2), so every completion has rank at most two. Choose one of maximum rank r and factor it as C = XXᵀ with X of full column rank. For any other completion C′, the midpoint is again a completion. Since both matrices are positive semidefinite, the kernel of their sum is the intersection of their kernels.')
p('Maximality of r therefore gives range(C′) ⊆ range(X), so C′ = XHXᵀ for a symmetric r × r matrix H. In rank one the diagonal forces H = I. In rank two, G is connected since each closed neighborhood has more than half the vertices. Some edge must have two independent rows of X, or all rows would be collinear. The visible inner product on that edge and both diagonal entries fix the entire bilinear form H in this basis. Hence H = I in both cases.')
p('If x is a strict local maximum, uniqueness makes its planar factor a strict local maximum modulo common orthogonal transformations. Indeed, a nearby factor with the same edge vector must have the same full Gram matrix and so lies on the same orbit.')
end()

begin(6,'PROOF     /     CLASSIFICATION','Counting the attracting fixed points')

sub('10    Proof of the Kuramoto–Elliptope Theorem',0)
p('Represent planar unit rows by angles αᵢ and put θᵢ = 2αᵢ modulo 2π. Then')
math(r'F_2=|E|-\frac{1}{2}V_G(\theta),\qquad x_{ij}=\cos(\alpha_i-\alpha_j).',16)
p('Doubling is locally invertible and commutes with reflection. Nearby common rotations of θ lift to common rotations of α by half the angle. A reflected orbit is either identical to the rotation orbit or compact and disjoint from it. Thus strict planar maxima correspond locally to strict phase minima modulo these symmetries.')
p('Every attracting point gives a strict planar maximum by §§1, 2 and 9, hence a strict phase minimum. Conversely, choose one real representative for each θᵢ at a strict minimum. Each choice of half-angles, with π optionally added at each vertex, yields a strict planar maximum modulo common orthogonal transformations. In rank two this stays strict in dimension n by §8. In rank one it is a global maximum, isolated modulo common orthogonal transformations because a connected graph with all edge magnitudes one forces collinearity. Sections 1–2 give attraction in both cases.')
p('To count the choices, keep only edges with nonzero inner product. This subgraph is connected. Otherwise rotate one of its components slightly. Every crossing edge had zero inner product and now gains a positive squared inner product, while every other term stays unchanged. This contradicts local maximality.')
p('Adding π to αᵢ multiplies its vector by −1. Two sign choices give the same edge vector precisely when their ratio is constant across each nonzero edge, hence constant on G. The number of distinct choices is therefore')
math(r'\frac{2^n}{2}=2^{n-1}.',16.2)
p('Changing real representatives, rotating, or reflecting θ only permutes these choices. Conversely, uniqueness of completion means that two planar lifts of the same edge vector differ by a common orthogonal transformation. Their doubled phases lie on the same orbit. A synchronized orbit produces all cuts, and a cut forces synchronization along every edge. This proves Theorem 1.')

sub('11    Proof of Corollary 2')
p('Let q be the unique positive root of the polynomial below. There is exactly one sign change, and the values at zero and one have opposite signs. The two preprints [5, 6] give the same constant μ*.')
math(r'9q^8+72q^7+288q^6+448q^5+470q^4+88q^3-208q^2-128q-15=0,',14.5,after=6)
math(r'\mu_*=\frac{4+2q}{7+q}=0.692907706369586363\ldots\ >\frac{11}{16}.',15.2)
p('If δ/(n − 1) ≥ μ*, then (δ + 1)/n ≥ 11/16. By [6, Theorem 1(a)] every local phase minimum is synchronous. Theorem 1 therefore gives only cuts. Conversely [5, Theorem 1] supplies strict nonsynchronous minima on arbitrarily large graphs approaching μ* from below. Choose the gap smaller than both ε and μ* − 11/16. Theorem 1 gives noncut attractors, proving sharpness.')
end()

begin(7,'APPLICATIONS     /     SOURCES','Two physical interpretations')
p('The proof on pages 3–6 applies in every fixed dimension m ≥ 2. In both examples the threshold is a worst-case guarantee for local energy minima on simple graphs.')

sub('Unoriented molecules in three dimensions')
p('Consider the Lebwohl–Lasher pair interaction [7] on a graph. Each axis xᵢ is a unit vector in three dimensions, with opposite signs representing the same molecule orientation. Equal attractive couplings J > 0 give the energy')
math(r'\mathcal{H}=-J\sum_{\{i,j\}\in E}\frac{3(x_i^\top x_j)^2-1}{2}=\frac{J}{2}\,|E|-\frac{3J}{2} F_3.',15.5)
p('How many neighbors per molecule force all local energy minima to be aligned? The same fraction is sharp. It gives no transition temperature for a particular crystal lattice.')

sub('Cameras with exact relative rotations')
p('In chordal rotation averaging [8], take consistent relative rotations Cᵢⱼ = UⱼUᵢᵀ for unknown true camera orientations Uᵢ in SO(3). Use the usual unweighted sum of squared Frobenius residuals. For estimates Rᵢ, set Xᵢ = UᵢᵀRᵢ and represent each error Xᵢ by a unit quaternion qᵢ in four dimensions. Then')
math(r'\Vert C_{ij}R_i-R_j\Vert_F^2=\Vert X_i-X_j\Vert_F^2=8\big(1-(q_i^\top q_j)^2\big).'.replace(r'\big(',r'\left(').replace(r'\big)',r'\right)'),15.3)
p('Indeed the relative rotation angle β gives squared distance 8 sin²(β/2), and |qᵢᵀqⱼ| = |cos(β/2)|. The quaternion cover is locally invertible. Thus minimizing the summed loss is equivalent locally to maximizing F₄. Above the threshold every local solution is exact up to one shared right rotation. This proof assumes noiseless data and the specified loss.')

sub('What was already known')
p('Eriksson [4, Open Problem 7.1] asked a broader question about real Grassmannians. This argument addresses the local-extremum threshold for lines, including the 3D director case. Higher-dimensional subspaces and convergence for arbitrary initial conditions are outside the claim. The Lean formalization uses a different proof of isolation in §1 and a direct perturbation estimate in §8. This note has not been peer reviewed.',n=11.15,lead=15)

sub('Linked sources',pre=3,after=8)
ref(1,'M. Laurent & A. Varvitsiotis, Computing the Grothendieck constant of some graph classes, §2.', 'https://optimization-online.org/wp-content/uploads/2011/06/3060.pdf')
ref(2,'P. Felzenszwalb, C. Klivans & A. Paul, Iterated Linear Optimization, Definition 6 and Theorem 20 (2021).','https://cs.brown.edu/people/pfelzens/papers/iterated.pdf')
ref(3,'M. Coste, Real Algebraic Sets, Chapter 1, in particular analytic curve selection, Theorem 1.15 (2005).','https://perso.univ-rennes1.fr/michel.coste/polyens/RASroot.pdf')
ref(4,'L. Eriksson, The Jordan–Dyson Synchronization Dichotomy, §§3–4 and 7, AIRR preprint (2 Dec 2026).','https://airr.science/papers/ARR-2026-6YSRCP21FJ9MQ8WP/ARR-2026-6YSRCP21FJ9MQ8WP-v1.pdf#page=16')
ref(5,'K. P. O’Keeffe, Beyond 11/16, arXiv:2610.21271v2, Theorem 1, strict lower examples (30 Nov 2026).','https://arxiv.org/html/2610.21271v2')
ref(6,'K. P. O’Keeffe, The critical connectivity of Kuramoto networks is 0.6929077…, arXiv:2612.25900v1 (2026).','https://arxiv.org/html/2612.25900v1')
ref(7,'M. P. Allen, Spin Dynamics for the Lebwohl–Lasher Model, equations (1) and (2), preprint (2005).','https://arxiv.org/pdf/cond-mat/0509271')
ref(8,'A. Eriksson et al., Rotation Averaging and Strong Duality, CVPR 2018, §2, equations (4)–(8).','https://openaccess.thecvf.com/content_cvpr_2018/papers/Eriksson_Rotation_Averaging_and_CVPR_2018_paper.pdf#page=3')
end()
doc.canvas.save()

# Kernel Bisimilarity Reflection for Countable Quantum Effects

Date: 2026-11-26. Status: a complete mathematical proof draft with an informal audit of the proof chain. The scope and status of the accompanying Lean development are recorded separately in [Formalization coverage](formalization.md). This note does not claim that every result below has been formalized, or that these results are the first proofs in the literature.

Conclusion: the countable extension suggested in the source paper holds for finite-dimensional Hilbert spaces, finitely supported effect subdistributions, and ordinary kernel bisimilarity. The same conclusion holds for labelled systems with finite nondeterministic choices.

## 1. Objects and scope

Let \(H=\mathbb C^d\), where \(1\le d<\infty\), and write

\[
\mathcal E(H)=\{E=E^*:0\preceq E\preceq I\},\qquad
\mathcal D(H)=\{\rho=\rho^*\succeq0:\operatorname{tr}\rho=1\}.
\]

Let \(L\subseteq\mathcal E(H)\) be an at most countable effect subalgebra: it contains \(0,I\), is closed under complements \(E\mapsto I-E\), and contains every defined partial sum \(E+F\preceq I\) of its elements. Closure under arbitrary real convex combinations, topological limits, or infinite sums is not required.

For any set \(X\), define the finitely supported effect **subdistributions** by

\[
D_LX=\left\{\Delta:X\to L:
\operatorname{supp}\Delta\text{ is finite},\quad
\sum_{x\in X}\Delta(x)\preceq I\right\}.
\]

Pushforward along a function \(f:X\to Y\) is defined by

\[
(D_Lf)(\Delta)(y)=\sum_{x:f(x)=y}\Delta(x).
\]

The sum has only finitely many nonzero terms, and its value belongs to \(L\). Write \(D=D_{[0,1]}\) for the probabilistic subdistribution functor. We consider the two functors

\[
F_L=D_L,\qquad\text{or}\qquad
F_L(X)=\bigl(\mathcal P_f(D_LX)\bigr)^{Act},
\]

where \(\mathcal P_f\) is the finite-powerset functor. Write \(G\) for the corresponding probabilistic functor, replacing \(D_L\) with \(D\). The main theorem allows any label set \(Act\); the local corollary in Section 6 additionally requires at most countably many labels.

A system is a coalgebra \(c:X\to F_LX\). For \(c:X\to F_LX\) and \(e:Y\to F_LY\), specified states \(x,y\) are kernel bisimilar if and only if there are a common target coalgebra and two morphisms

\[
(X,c)\xrightarrow{f}(Z,h)\xleftarrow{g}(Y,e),
\qquad f(x)=g(y).
\]

A morphism satisfies \(h\circ f=F_Lf\circ c\). This is the common-target cospan semantics. We do not replace it with Aczel--Mendler bisimilarity, weak bisimilarity, or a semantics taking convex closures of transitions.

These objects correspond to Definitions 3, 10, and 12 of [Ceragioli et al., *A Coalgebraic Model of Quantum Bisimulation*](https://arxiv.org/html/2509.20933v1), EPTCS 429 (2025), pp. 249--269, [DOI: 10.4204/EPTCS.429.14](https://doi.org/10.4204/EPTCS.429.14). The discussion after Theorem 9 in Section 4.2 suggests a countable extension. The following argument supplies a self-contained proof under the stated assumptions.

## 2. A common full-rank separator for countably many effects

**Lemma 1.** For every at most countable set \(S\subseteq\mathcal E(H)\), there is a state \(\rho_*\in\mathcal D(H)\), with \(\rho_*\succ0\), such that

\[
\forall E,F\in S,\qquad
\operatorname{tr}(E\rho_*)=\operatorname{tr}(F\rho_*)
\iff E=F.
\]

For \(d\ge2\), the full-rank states with this property form a relatively dense \(G_\delta\) set whose complement has zero \((d^2-1)\)-dimensional Lebesgue measure.

**Proof.** In the real affine space

\[
\mathcal A=\{\rho=\rho^*:\operatorname{tr}\rho=1\},
\]

the full-rank state space \(\mathcal D_{++}(H)\) is a nonempty open set. For \(E\ne F\), put \(A=E-F\ne0\) and consider

\[
Z_A=\{\rho\in\mathcal D_{++}(H):\operatorname{tr}(A\rho)=0\}.
\]

If \(A=cI\), then \(c\ne0\) and \(\operatorname{tr}(A\rho)=c\), so \(Z_A=\varnothing\). Otherwise write

\[
A=A_0+\frac{\operatorname{tr}A}{d}I,\qquad
\operatorname{tr}A_0=0,\quad A_0\ne0.
\]

Along the direction \(A_0\) in \(\mathcal A\), the slope of \(\rho\mapsto\operatorname{tr}(A\rho)\) is

\[
\operatorname{tr}(AA_0)=\operatorname{tr}(A_0^2)>0.
\]

Thus the functional is nonconstant on \(\mathcal A\), and its zero set is a proper affine hyperplane. Its intersection with \(\mathcal D_{++}(H)\) may be empty, but is always relatively closed, null, and of empty relative interior.

Since \(S\times S\) is at most countable, the union of all these bad sets is still null. It cannot cover any nonempty open subset of \(\mathcal D_{++}(H)\). Choosing \(\rho_*\) outside the union proves separation and relative density. The good set is a countable intersection of relatively open sets, so it is also \(G_\delta\). In particular, \(\rho_*\) can be chosen arbitrarily close to \(I/d\).

When \(d=1\), the unique density operator is \(1\), and the Born map is the identity on scalar effects. The claim follows directly. This completes the proof.

The lemma only requires \(S\) to be countable. Closure under complements and partial sums is needed for the subsequent functorial argument.

## 3. A separator induces an injective natural transformation

Apply Lemma 1 to \(L\) and define

\[
m:L\to[0,1],\qquad m(E)=\operatorname{tr}(E\rho_*).
\]

This map is injective and preserves zero, the unit, complements, and all defined finite partial sums. For every set \(X\), define

\[
\alpha_X:D_LX\to DX,\qquad
\alpha_X(\Delta)(x)=m(\Delta(x)).
\]

**Injectivity.** If \(\alpha_X(\Delta)=\alpha_X(\Theta)\), then injectivity of \(m\) gives \(\Delta(x)=\Theta(x)\) for every \(x\).

**Naturality.** For every \(f:X\to Y\) and \(y\in Y\), linearity over finite sums gives

\[
\begin{aligned}
\alpha_Y(D_Lf(\Delta))(y)
&=m\left(\sum_{x:f(x)=y}\Delta(x)\right)\\
&=\sum_{x:f(x)=y}m(\Delta(x))\\
&=(Df)(\alpha_X(\Delta))(y).
\end{aligned}
\]

Hence \(\alpha:D_L\Rightarrow D\) is a componentwise injective natural transformation. No finiteness assumption on \(X\) is used.

For labelled nondeterministic systems, define

\[
\beta_X(T)(a)=\{\alpha_X(\Delta):\Delta\in T(a)\}.
\]

An injective function induces an injective direct-image map on finite subsets, and passing to functions indexed by labels preserves injectivity. Consequently

\[
\beta:\bigl(\mathcal P_fD_L\bigr)^{Act}
\Rightarrow\bigl(\mathcal P_fD\bigr)^{Act}
\]

is also a componentwise injective natural transformation. No convex closure of transition sets is taken.

## 4. Injective natural transformations reflect kernel bisimilarity

The following direct proof of the reflection principle, corresponding to Theorem 8 of the source paper, does not assume that every probabilistic behaviour in the common target has an effect-valued preimage.

**Lemma 2.** Let \(\eta:F\Rightarrow G\) be a componentwise injective natural transformation of endofunctors on sets. If specified states of two \(F\)-coalgebras are kernel bisimilar after transformation, they are kernel bisimilar before transformation.

**Proof.** Write the original systems as \(c:X\to FX\) and \(e:Y\to FY\). Suppose that the transformed systems have a common target

\[
(X,\eta_Xc)\xrightarrow f(Z,h)\xleftarrow g(Y,\eta_Ye),
\qquad f(x_0)=g(y_0).
\]

On \(\operatorname{im}f\cup\operatorname{im}g\), prescribe

\[
h'(f(x))=Ff(c(x)),\qquad
h'(g(y))=Fg(e(y)).
\]

If \(f(x)=g(y)=z\), naturality and the morphism equations give

\[
\eta_Z(Ff(c(x)))
=Gf(\eta_Xc(x))
=h(z)
=Gg(\eta_Ye(y))
=\eta_Z(Fg(e(y))).
\]

Injectivity of \(\eta_Z\) identifies the two candidate values. The same argument handles multiple preimages from a single source, so the prescription is well-defined.

For every \(z\in Z\setminus(\operatorname{im}f\cup\operatorname{im}g)\), set

\[
h'(z)=Ff(c(x_0))\in FZ.
\]

The specified state \(x_0\) supplies this default value. For our concrete functors one could also use the zero subdistribution or the empty transition set at every label.

This defines \(h':Z\to FZ\) satisfying

\[
h'f=Ff\,c,\qquad h'g=Fg\,e.
\]

The original maps \(f,g\) are now morphisms to a common \(F\)-coalgebra and still satisfy \(f(x_0)=g(y_0)\). This completes the proof.

Neither map must be surjective. The equality \(\eta_Zh'=h\) is only needed on the union of their images, rather than on all of \(Z\). No finite-carrier assumption is used.

Conversely, every natural transformation preserves kernel bisimilarity: transform the common target structure \(h'\) to \(\eta_Zh'\).

## 5. Main theorem

**Theorem.** Fix a finite-dimensional \(H\) and an at most countable effect subalgebra \(L\). There is a full-rank density operator \(\rho_*\), depending only on \(L\), such that any two \(F_L\)-systems from Section 1 and any specified states \(x,y\) satisfy

\[
\boxed{
x\sim_k y
\iff x\sim_k^{\rho_*}y
\iff \forall\rho\in\mathcal D(H),\ x\sim_k^{\rho}y.
}
\]

The superscript \(\rho\) means that kernel bisimilarity is compared in the probabilistic systems obtained by Born instantiation at \(\rho\).

**Proof.** Lemma 1 supplies a separator. Section 3 supplies an injective natural transformation, and Lemma 2 gives reflection under this particular instantiation. For every other \(\rho\), the Born map need not be injective, but still induces a natural transformation, hence preserves kernel bisimilarity. The condition quantified over all \(\rho\) includes \(\rho_*\). These implications establish all three equivalences.

For fixed \(L\), the same \(\rho_*\) works simultaneously for every system and pair of states. Carriers need not be finite or countable. The conclusion concerns exact mathematical behaviour; it does not imply that one physical measurement can distinguish arbitrary effects.

## 6. A countable reachable part suffices

**Closure lemma.** The effect subalgebra generated by a countable set \(S\) is at most countable. Starting from \(L_0=S\cup\{0,I\}\), repeatedly adjoin all complements and all defined binary partial sums. Each stage is countable, and the union of countably many stages is countable and closed under these operations.

**Local corollary.** Consider systems over all of \(\mathcal E(H)\) for finite-dimensional \(H\). Assume that the label set is at most countable, each state has finitely many nondeterministic choices for each label, and every subdistribution has finite support. Then, for any specified roots \(x,y\),

\[
x\sim_k y\iff\forall\rho,\ x\sim_k^\rho y.
\]

The complete models need not use countably many effects. The same conclusion holds for unlabelled \(D_{\mathcal E(H)}\)-systems.

**Proof.** Form the disjoint union \(U\) of the two systems. Let \(V\subseteq U\) be the closure of the two roots under reachability along nonzero effect weights. Each state has at most countably many immediate successors. Thus \(V\) is a union of countably many countable depth layers, and is countable. The weights occurring in transitions from \(V\) are also countable. The set \(V\) is closed under transition support, hence is a subcoalgebra.

The closure lemma places these weights in a countable subalgebra \(L\); choose its separator \(\rho_*\). Suppose the two roots are kernel bisimilar in the original probabilistic systems for every \(\rho\). At \(\rho_*\), take common-target morphisms \(f:X\to Z\), \(g:Y\to Z\) with \(f(x)=g(y)\). First combine them into the **single** morphism \(h_U=[f,g]:U\to Z\), and then restrict it to \(h_V:V\to Z\). This map still identifies the roots.

Apply the direct reflection construction of Section 4 to the \(L\)-valued structure on \(V\), using the same \(h_V\) as both cospan legs. The construction retains the underlying maps and rebuilds only the target structure. It therefore gives a single \(L\)-coalgebra morphism \(h_V\) identifying the roots. Inclusion \(L\hookrightarrow\mathcal E(H)\) preserves this morphism, so it can also be regarded as an \(\mathcal E(H)\)-valued morphism.

Set \(R=\ker h_V\). Then \(xRy\), and a quotient morphism \(q_V:V\to V/R\) exists. To verify that its coalgebra structure is well-defined, factor \(h_V\) into the surjection \(q_V\) followed by an injection \(j_0\). When \(vRw\), the morphism equation gives \(Fj_0Fq_Vc_V(v)=Fj_0Fq_Vc_V(w)\). The concrete functors preserve injections, so \(Fj_0\) can be cancelled.

Extend \(R\) to an equivalence relation \(R'\) on \(U\) by making each state outside \(V\) a singleton class, and write \(q_U\) for the quotient map. For the inclusions \(\iota:V\hookrightarrow U\) and \(j:V/R\hookrightarrow U/R'\), we have \(q_U\iota=jq_V\). Define

\[
\overline c([u])=F(q_U)c_U(u).
\]

For equivalent representatives in \(V\), the subcoalgebra property gives

\[
F(q_U)c_U(\iota v)=F(j)F(q_V)c_V(v),
\]

whose right-hand side depends only on \([v]_R\). Each class outside \(V\) has one representative. Hence \(\overline c\) is well-defined and \(q_U\) is a morphism. Composing \(q_U\) with the two original summand inclusions gives a common target identifying the roots. The opposite implication follows from preservation.

The separator in this corollary may depend on the reachable parts of the specified roots. The corollary does not assert that one state separates all of \(\mathcal E(H)\).

## 7. Audit of dependencies on the source paper

| Step | Audit result |
| --- | --- |
| Support in Definition 3 | Finite support is retained; total weight may be less than the unit. |
| Finite-effect separation lemma | Section 2 directly extends separation to countable families. |
| Natural transformation in Theorem 2 | An effect morphism suffices; injectivity passes coordinatewise, without a finite-carrier assumption. |
| Reflection in Theorem 8 | Section 4 gives a direct construction covering nonsurjective cospans and extra target states. |
| Quantifiers in Theorem 9 | The universal input condition permits selecting \(\rho_*\); no exchange of \(\forall\rho\exists\text{witness}\) is required. |
| Nondeterminism in Definition 12 | Ordinary finite transition sets are used; the finite-powerset construction preserves injectivity. |
| Source cross-reference | Reflection corresponds to Theorem 8; the reference to Theorem 7 near Theorem 9 alone does not provide that step. |

The informal audit checked separation, naturality, the common-target construction, nondeterminism, and the local corollary. None of these arguments relies on numerical sampling. See [Formalization coverage](formalization.md) for the exact boundary between the mathematical manuscript and the Lean development.

## 8. Literature status and further work

At the time of this check, the [arXiv version record](https://arxiv.org/abs/2509.20933) listed only v1, dated 2025-09-25. Theorem 5.5 and Lemma B.7 of [Tedeschi's 2026 doctoral thesis](https://etd.adm.unipi.it/theses/available/etd-01272026-162712/unrestricted/thesis.pdf) retain finiteness assumptions in the related results. Its conditional effects should not be identified with the effects used here. A check of the group's [2026 follow-up paper](https://arxiv.org/html/2604.23756v1) did not locate an existing proof of this extension.

This limited search does not establish novelty. The supported description is a complete proof draft of the countable extension suggested in the source paper, without a priority claim.

The accompanying note, [Explicit separators and computability boundaries](separating-state-boundaries.md), addresses effective construction and precision: algebraic matrix entries admit an explicit computable separator; arbitrary countability does not ensure a computable separator; and an infinite family cannot have a uniform positive probability gap.

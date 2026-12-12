# Research Targets Related to Quantum Model Checking: Initial Screening

Search date: 2026-11-26 (Asia/Tokyo). Research background: quantum model checking, as specified by the user.

Subsequent progress: the user selected B for the first investigation. A [complete proof draft of countable bisimilarity reflection](countable-bisimulation-proof.md) and a note on [separator constructions and boundaries](separating-state-boundaries.md) are now available. The following sections preserve the initial screening judgments and problem statements. Consult those later notes for the mathematical results and [Formalization coverage](formalization.md) for the scope of Lean verification. Novelty remains unconfirmed.

This is an initial selection of topics, not an exhaustive systematic review. It distinguishes explicit literature problems, extensions suggested by their authors, and working hypotheses proposed for this project. An assessment that a question remained open means that the checked source left it unresolved and the search did not locate a subsequent solution; it is not a guarantee about all literature. No numerical experiments had been performed at the screening stage.

## Initial priorities

| Target | Status | Connection to the research direction | First deliverable | Initial recommendation |
| --- | --- | --- | --- | --- |
| A. Weak termination for a given input | Explicit open problem in the literature | Directly concerns quantum program verification and scheduler synthesis | Rigorously checked scheduler witnesses and a classification of restricted models | Main experimental direction |
| B. Bisimilarity reflection for countable effects | Extension explicitly suggested by the authors | Directly concerns quantum protocol equivalence | Proof audit and a restricted extension | A short theoretical investigation first; subsequently selected |
| C. A quadratic quantum Wielandt bound | Formal conjecture | Adjacent to matrix products, reachable spaces, and matrix product states | Exact lengths and growth patterns in special matrix families | Longer-term candidate |

These priorities are project judgments, not guarantees about difficulty or publication prospects. All three can begin with classical computation and theoretical analysis.

## A. Does a given input admit an almost-surely terminating scheduler?

**Literature problem.** Given a finite-dimensional nondeterministic quantum program, a finite action set \(\Sigma\), a fixed two-outcome loop measurement, and an input density operator \(\rho\), decide whether

\[
\exists\sigma\in\Sigma^\omega:\quad TP_\sigma(\rho)=1.
\]

Xu, Fu, Jiang, Deng, and Li, *Termination and Universal Termination Problems for Nondeterministic Quantum Programs*, TOSEM 2024, Section 3.3, Problem 3.12 (p. 14), explicitly leave this question for future work on pp. 15 and 33 (Section 8). The same paper treats termination under all schedulers and universal termination over all inputs; these different quantifiers must be kept separate. [Publication DOI](https://doi.org/10.1145/3691632); [author manuscript](https://scai.sufe.edu.cn/_upload/article/files/e9/ac/80b9a26a4999a4464ef7a1b16703/95568cca-6f75-4feb-8b05-53b8fe49f139.pdf).

**Motivation.** The question directly concerns program termination and controller synthesis. Restricting dimension, action count, or operator structure could identify decidable subclasses. The general problem requires an algorithm or an undecidability argument; one successful instance cannot resolve it.

**Proposed entry point: ultimately periodic witnesses.** In a precisely specified model class, first investigate the implication

\[
\exists\sigma:\ TP_\sigma(\rho)=1
\quad\Longrightarrow\quad
\exists u\in\Sigma^*,\ v\in\Sigma^+:\ TP_{uv^\omega}(\rho)=1.
\]

This is a proposed working hypothesis for this project. **It has not been verified as a formal conjecture in the literature, and its novelty needs a targeted check.** Schedulers have the action-sequence semantics of the cited paper; they cannot be replaced without proof by feedback controllers observing the complete quantum state.

**Initial experiment design, not yet executed.**

1. Start with \(d=3,4\), two actions, and a continuation projector of rank at least two. Use exactly representable algebraic operators. A single qubit with a rank-one continuation projector can serve as a calibration case, but removes much of the state structure.
2. Enumerate bounded-length prefixes \(u\) and nonempty periods \(v\). Specify the order of measurement and action in every iteration, and construct the corresponding completely positive, trace-nonincreasing continuation operators.
3. For fixed \(u,v\), regard the unnormalized density operator after the prefix as a vector in operator space. Check whether it has zero component in every spectral subspace of the period superoperator corresponding to an eigenvalue of modulus one. This is not a direct projection of a state vector in the original Hilbert space. A period superoperator with spectral radius strictly below one gives a sufficient certificate, but that condition is not necessary for a particular initial state.
4. Convert floating-point discoveries into algebraic calculations, verified spectral bounds, or invariant-subspace certificates. Preserve the exact operators, initial state, scheduler, and verification procedure.

**Limits of the conclusion.** A rigorously checked successful period proves that the instance has a terminating scheduler. Failure to find a period within a finite length bound does not prove that no period exists. A counterexample to the working hypothesis must establish both a successful infinite scheduler and failure of every ultimately periodic scheduler. Also, \(\sup_\sigma TP_\sigma(\rho)=1\) does not imply that some scheduler attains one.

**First milestone.** Establish a collection of small instances with rigorous conclusions, then decide whether to focus on periodic witnesses or a decision procedure for a restricted operator class. The complete general problem should not be treated as a short-term deliverable.

## B. Does bisimilarity reflection extend from finite effect algebras to countable ones?

**Expectation in the literature.** Ceragioli, Di Lavore, Lomurno, and Tedeschi, *A Coalgebraic Model of Quantum Bisimulation*, EPTCS 429 (2025), pp. 249--269, explicitly suggest a countably infinite extension after Lemma 1 and Theorem 9 in Section 4.2. [Original Section 4.2](https://arxiv.org/html/2509.20933v1#S4.SS2); [publication DOI](https://doi.org/10.4204/EPTCS.429.14).

Retain a finite-dimensional Hilbert space and the paper's finitely supported distribution semantics. Let \(\mathbb L\) be a countable subalgebra of quantum effects. The proposed statement is

\[
\bigl(\forall\rho,\ x\sim_k^\rho y\bigr)
\Longrightarrow
x\sim_k y,
\]

where the conclusion compares states of the original \(D_{\mathbb L}\)-coalgebras and \(\sim_k^\rho\) compares their probabilistic instantiations at \(\rho\). The relation is the paper's kernel bisimilarity. Instantiation replaces an effect \(E\) with its Born probability \(\operatorname{tr}(E\rho)\). An extension to labelled nondeterministic quantum transition systems must retain the relevant finite-choice assumptions.

**Initial proof-audit route.** In the finite case, the crucial fact is the existence of a density operator distinguishing all distinct effects simultaneously. For countable \(\mathbb L\), consider avoiding all sets

\[
\{\rho:\operatorname{tr}[(E-F)\rho]=0\},\qquad E\ne F.
\]

Inside the full-rank states in finite dimension, these sets are sections of proper affine hyperplanes or empty sets. A countable union of null sets suggests a direct extension of the separation lemma. At the screening stage this was a proposed proof route; it has since been developed in the [complete proof note](countable-bisimulation-proof.md). The audit checks closure of the effect subalgebra, injectivity of the natural transformation, and any remaining finiteness assumptions in the reflection theorem.

**Literature recheck.** The group's 2026 doctoral thesis, *Verifying Quantum Protocols via Quantum Probabilities*, was also checked. Its related finite-case results do not supply an answer to this countable extension. [Doctoral thesis](https://etd.adm.unipi.it/theses/available/etd-01272026-162712/unrestricted/thesis.pdf).

**Initial milestone.** Write out the separator lemma and the extension of Theorem 9, recording exactly where countability is used. Finite random sampling cannot verify a countably infinite statement. A direct extension may be a useful mathematical supplement; its publication value would require a separate assessment. Computability of the separator and finite-precision stability do not follow from existence alone. The later [boundary note](separating-state-boundaries.md) addresses those distinctions.

## C. The quantum Wielandt conjecture: a quadratic bound for exact-length products

Let \(S=\{A_1,\ldots,A_r\}\subset M_D(\mathbb C)\), and assume that products of some common length span the full matrix space. Define

\[
V_k=\operatorname{span}\{A_{i_k}\cdots A_{i_1}\},\qquad
\ell(S)=\min\{k:V_k=M_D(\mathbb C)\}.
\]

The conjecture asks for a constant \(C\), independent of \(D,S\), such that \(\ell(S)\le CD^2\) for every family satisfying this assumption. Michalek and Shitov give an \(O(D^2\log D)\) bound; Conjecture 6 in Section 4 of Ekblad's 2025 manuscript still states the quadratic conjecture. [2018 source](https://arxiv.org/abs/1809.04387); [2025 source, Section 4](https://arxiv.org/html/2504.21638v2#S4).

**Two different lengths.** For \(D\ge2\), Ekblad proves that the primitivity index, the number of iterations required for a primitive completely positive map to send every nonzero positive semidefinite input to a positive definite output, is at most \(2(D-1)^2\). This is not the length at which all exact-length Kraus words span \(M_D\); that length can be larger. The primitivity-index result therefore does not settle the conjecture above. [Main result and Section 4](https://arxiv.org/html/2504.21638v2).

**Connection to model checking.** Subspace propagation and matrix-algebra algorithms are reusable, but \(V_k\) is a space of operators whose words have length exactly \(k\). It is not the cumulative reachable space up to depth \(k\), and it does not directly bound termination probabilities.

**Initial experiment design, not yet executed.**

1. Start with \(D=2\) through \(6\) and two or three small integer or rational matrices. Search sparse, shift, block, and nearly periodic families.
2. Use the recurrence \(V_{k+1}=\operatorname{span}\{A_iX:X\in V_k\}\), maintaining an exact linear basis at each step instead of explicitly enumerating all words.
3. Compute \(\ell(S)\) exactly, seek large-length instances, and try to extend them to families growing with \(D\). Floating-point rank is a screening tool, not final evidence.
4. If the full matrix space has not been reached by the chosen cutoff, record the result as unconfirmed within that cutoff. Do not assume that it is a difficult instance satisfying the conjecture's premise.

Random continuous matrices typically span the full space quickly. A 2024 generic quantum Wielandt result already gives logarithmic lengths in generic position, so untargeted random sampling is unlikely to reach the worst case. [Jia and Capel, Quantum 2024](https://quantum-journal.org/papers/q-2024-05-02-1331/).

**Limits of the conclusion.** A large example in one fixed dimension cannot disprove an \(O(D^2)\) claim with an unspecified constant. A counterexample requires a growing-dimensional family for which \(\ell(S)/D^2\) is unbounded. More realistic initial outcomes are bounds for special matrix classes, exact extremal data, and interpretable constructions with long lengths.

## Duplicate targets excluded during screening

- The claim that every general quantum Markov decision process has an optimal memoryless scheduler already has counterexamples; an optimal scheduler may not exist at all. [Ying and Ying, *Reachability Analysis of Quantum Markov Decision Processes*](https://arxiv.org/abs/1406.6146).
- Uniform scheduler synthesis when every input separately admits termination, in the TOSEM 2024 model, is already treated by that paper and is distinct from Problem 3.12. [Original paper](https://doi.org/10.1145/3691632).
- Completeness of linear ranking supermartingales for finite expected termination of programs without nondeterministic choices is covered by Theorem 5.2 of POPL 2018; it should not be repackaged as a conjecture. [Li and Ying source](https://opus.lib.uts.edu.au/bitstream/10453/134380/1/popl18-p47.pdf).

## Proposed sequence at the screening stage

The initial proposal was to audit B first while specifying a small model class for A, with A as an experimental direction and C retained for longer-term structural searches. The user subsequently selected B, whose results are linked at the beginning of this note. Before implementing another target, repeat a focused literature check on its exact statement, especially the ultimately periodic working hypothesis in A.

Experimental artifacts should retain the exact model, quantifiers and semantics, search bounds, random seed if used, candidate witnesses, and independent verification results. Searches that find no counterexample should also record their limitations.

## Search record

Web searches located original papers, author manuscripts, and publication pages, with particular attention to developments from 2024 to 2026. Conclusions were checked against primary material rather than automatically generated summaries on aggregators. Representative queries were:

- `"quantum model checking" "open problems"`
- `"quantum model checking" conjecture`
- `"Termination and Universal Termination Problems for Nondeterministic Quantum Programs"`
- `"Termination Problems" "Problem 3.12"`
- `"A Coalgebraic Model of Quantum Bisimulation" countable 2026`
- `quantum Wielandt conjecture 2025 2026 quadratic bound primitivity`

Direct browser retrieval of the TOSEM author PDF timed out. The statement of Problem 3.12 and the future-work passages were cross-checked against search-tool excerpts indexed to pp. 14, 15, and 33 of the author manuscript. The other main candidates were checked using their arXiv HTML originals. This record preserves that retrieval limitation; work on A should download and inspect the relevant proof pages before relying on them.

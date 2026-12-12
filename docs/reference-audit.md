# Reference coverage and source checks

The bibliography contains 15 works. Every entry is cited at a relevant point in the manuscript. References support background, attribution, and standard mathematical ingredients; the countable extension and its additional propositions retain their explicit proofs.

| BibTeX key | Role in the manuscript | Source checked |
| --- | --- | --- |
| `ceragioli2025coalgebraic` | Immediate finite-effect predecessor; countable-extension question; Theorem 8 for cospan reflection | [Published proceedings](https://doi.org/10.4204/EPTCS.429.14), [author manuscript](https://arxiv.org/abs/2509.20933) |
| `tedeschi2026thesis` | Conditional effects and symbolic verification context | [University of Pisa thesis record](https://etd.adm.unipi.it/t/etd-01272026-162712/) |
| `ceragioli2026verification` | Distinct scheduler-based quantum-process semantics | [Original preprint](https://arxiv.org/abs/2604.23756) |
| `watrous2018theory` | Density matrices, quantum effects, and the Born pairing | [Cambridge book](https://doi.org/10.1017/9781316848142), [author's book page](https://cs.uwaterloo.ca/~watrous/TQI/) |
| `foulis1994effect` | Effect algebras, partial addition, and operator effects | [Publisher record](https://doi.org/10.1007/BF02283036) |
| `rutten2000universal` | General coalgebraic treatment of transition systems | [Author's institutional repository](https://ir.cwi.nl/pub/48), [journal DOI](https://doi.org/10.1016/S0304-3975(00)00056-6) |
| `bartels2004hierarchy` | Injective changes of transition type and cocongruences | [Journal record](https://doi.org/10.1016/j.tcs.2004.07.019), [author-hosted conference version](https://www.cs.uni-salzburg.at/~anas/assets/papers/CMCS03-Hierarchy.pdf) |
| `feng2013modelchecking` | Quantum Markov-chain model checking as related verification work | [Journal record](https://doi.org/10.1016/j.jcss.2013.04.002), [author manuscript](https://arxiv.org/abs/1205.2187) |
| `feng2014symbolic` | Symbolic bisimulation for quantum processes | [Author's publication bibliography](https://basics.sjtu.edu.cn/~yuxin/publications/deng-bib.html), [original manuscript](https://arxiv.org/abs/1202.3484) |
| `ceragioli2024effects` | Effect subdistributions and effect-labelled transition systems preceding the coalgebraic paper | [Published paper and metadata](https://drops.dagstuhl.de/entities/document/10.4230/LIPIcs.CONCUR.2024.16) |
| `demoura2021lean4` | Lean 4 proof assistant | [Publisher record](https://doi.org/10.1007/978-3-030-79876-5_37) |
| `mathlib2020` | Mathematical-library attribution and background | [Publisher record](https://doi.org/10.1145/3372885.3373824), [authors' paper](https://leanprover-community.github.io/papers/mathlib-paper.pdf) |
| `oxtoby1980` | Measure/category background for avoiding countably many exceptional hyperplanes | [Second-edition publisher record](https://doi.org/10.1007/978-1-4684-9339-9) |
| `weihrauch2000` | Approximation-based computability and real-number computation | [Publisher record](https://doi.org/10.1007/978-3-642-56999-9) |
| `lindemann1882` | Transcendence of pi in the explicit algebraic-entry construction | [Original article's publisher record](https://doi.org/10.1007/BF01446522) |

## Attribution boundaries

The categorical reflection lemma is an existing result, explicitly attributed to Theorem 8 of Ceragioli et al. The discussion of Bartels et al. concerns the cocongruence mechanism; the manuscript does not import an unrestricted Aczel–Mendler reflection theorem. Quantum Markov-chain model checking and symbolic process bisimulation are related settings, not definitions of the kernel equivalence used here.

The 2020 mathlib paper identifies the library and its development. The exact Lean 4 implementation used for this project is specified separately by `formal/lean-toolchain`, the pinned mathlib commit, and `formal/lake-manifest.json`.

Lindemann is cited only for transcendence. The computability discussion uses the standard framework of computable analysis and does not attribute the project's collision construction to that reference. Bibliographic verification is not a proof of research priority.

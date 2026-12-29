# Reordering excursions in data words: a palette proof for two variables with successor

**Independent preprint · 2026-12-29** · [Yuanhongde Wang](https://orcid.org/0009-0002-0915-1481) · [Paper (PDF)](paper/main.pdf) · [LaTeX](paper/main.tex)

[Zenodo DOI](https://doi.org/10.5281/zenodo.25754196)

[Bojańczyk et al., TOCL 12(4), article 27, author version §10, p. 22](https://www.labri.fr/perso/anca/Publications/bdmss11.pdf#page=22). An alternative proof of the known finite-word NEXPTIME upper bound ([Niewerth, Theorem 12.2](https://www.theoinf.uni-bayreuth.de/pool/documents/Other/Data_Definition_Languages_for_XML_Repository_Management_Systems_thesis.pdf#page=183)), not a first solution. Reordering whole subruns at three equal states gives a bounded coloring before counting. The paper proves NEXPTIME-completeness of satisfiability with data equality and immediate successor on finite words and separately on omega-words, and NP-completeness of weak data automaton nonemptiness in both cases. No position order, class successor or arbitrary regular class constraints. No priority claim.

[Bojańczyk 等，TOCL 12(4) 第 27 篇，作者版 §10 第 22 页](https://www.labri.fr/perso/anca/Publications/bdmss11.pdf#page=22)。有限词 NEXPTIME 上界是[已知定理（Niewerth 定理 12.2）](https://www.theoinf.uni-bayreuth.de/pool/documents/Other/Data_Definition_Languages_for_XML_Repository_Management_Systems_thesis.pdf#page=183)的另一证明，不是首次解题。以同一状态的三处切口重排整段路径，先给数据类着色再计数。纸面分别证明数据相等与直接后继下二变量逻辑在有限词、ω 词上的可满足性为 NEXPTIME 完全，以及对应弱数据自动机非空性为 NP 完全。不含位置序、类内后继或任意正则类条件。不主张优先权。

## Verification

Lean 4.36.0 with prebuilt Mathlib, one module, eight standard-axiom checks. Excursions.optimal_palette derives finite coloring from numerical optimality, orientation and symmetry. Cyclic gains and two cap inequalities are checked. The run-to-record reduction, infinite palette, counting certificate and complexity results are paper proofs. Python tests cover cuts, histograms and marker alignment.

[Lean source](Key.lean) · [Reproduction log](VERIFICATION.txt). The manuscript is not an end-to-end Lean proof. This AI-assisted preprint has not been peer reviewed. The venues cited below are sources of the questions, not publication venues for this work. No priority claim is made.

## Problem sources and related work

- [Bojańczyk, David, Muscholl, Schwentick and Segoufin, ACM TOCL 12(4), 27:1–27:26 (2011), §10, author p. 22, unnumbered conjecture](https://www.labri.fr/perso/anca/Publications/bdmss11.pdf#page=22)
- [Two-variable logic on data words, journal record](https://doi.org/10.1145/1970398.1970403)
- [LICS 2006, 7–16, final discussion](https://www.labri.fr/perso/anca/Publications/bmssd06.pdf#page=10)
- [Niewerth and Schwentick, ICDT 2011, §3](https://doi.org/10.1145/1938551.1938571)
- [Niewerth, TU Dortmund dissertation (2015), Theorem 12.2 and Algorithm 11](https://www.theoinf.uni-bayreuth.de/pool/documents/Other/Data_Definition_Languages_for_XML_Repository_Management_Systems_thesis.pdf#page=183)
- [Kara, Schwentick and Tan, LATA 2012, full version §§3, 5–6](https://arxiv.org/pdf/1110.1221)

## Reproduce

Use the pinned Lean toolchain via elan, Python 3.10+ for any finite tests, and Tectonic for the PDF.

```sh
lake update
lake exe cache get
sh verify.sh
tectonic --untrusted paper/main.tex
```

## Citation and rights

See [citation metadata](CITATION.cff) and the [license](LICENSE). Copyright © 2026 Yuanhongde Wang. All rights reserved.

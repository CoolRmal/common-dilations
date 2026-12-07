# A common set of dilations for invariant measures

For each positive ε there is one set of integers of natural density at least
1 − ε whose dilations send every nonatomic circle probability invariant
under some integer multiplication p ≥ 2 to Haar probability in the weak
limit. The same lower bound holds in every positive prefix. This answers
Question 5.5 of [Badea and Grivaux](https://doi.org/10.19086/da.124611)
negatively. Density one is impossible even for a fixed p.

The revised [manuscript](paper/common-dilations.tex) and the Lean proof use
universal weights on finite digit words. These weights control the total
probability of failed periodic tests.

[Challenge.lean](Challenge.lean) states the two targets using only Mathlib.
[Solution.lean](Solution.lean) imports the proofs from
[CommonDilations/Main.lean](CommonDilations/Main.lean).

~~~sh
lake exe cache get
lake build
~~~

The preliminary local Comparator run accepted both targets in Lean, con-ron
and NanoDa. The [Palomar preflight workflow](.github/workflows/preflight.yml)
checks the public commit.

This contribution is primarily AI-generated and has had no human review.
See [formalization.yaml](formalization.yaml) for provenance.

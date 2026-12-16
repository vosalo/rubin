# Mixing SFT reconstruction

[Paper (PDF)](shift-reconstruction-topological.pdf) · [LaTeX source](shift-reconstruction.tex) · [Lean entry point](Rubin.lean) · [Main Lean proof](Rubin/ReconstructionAssembly.lean)

## First-order periodic-orbit recognition

[Paper (PDF)](first-order-mixing-sfts.pdf) · [LaTeX source](first-order-mixing-sfts.tex) · [Lean statement for subshifts](Rubin/FirstOrderSFTAssembly.lean) · [First-order sentence](Rubin/FirstOrderSFT.lean)

For each sufficiently large degree \(m\), a pure-group \(\exists\forall\) sentence recognizes whether \(m\) is the number of orbits of some least period. The same sentence family works for all nontrivial mixing SFTs and their finite-index automorphism subgroups. Elementary equivalence forces the two least-period orbit sequences to agree eventually, and the paper also defines the kernels of the corresponding orbit actions by parameter-free formulas. The argument leaves general equal-tail pairs undecided. Flip-conjugate systems have isomorphic automorphism groups.

The Lean development checks the sentence, its algebraic reduction, and the parts of the finite-witness construction listed below. The main reduction takes the needed dynamical inputs as hypotheses. An end-to-end derivation from mixing and finite type remains open in the formalization.

| Module | Checked result |
| --- | --- |
| [FirstOrderSFT.lean](Rubin/FirstOrderSFT.lean) | The actual first-order sentence, its realization, the finite obstruction, and recognition assuming the construction interface. The table is indexed by the alternating subgroup and the finite pigeonhole argument uses the symmetric target. |
| [FirstOrderSFTAssembly.lean](Rubin/FirstOrderSFTAssembly.lean) | Alternating-group rigidity, selection of finitely many ordered stages, and recognition on the symbolic automorphism group under explicit split-action and missing-degree hypotheses. |
| [FirstOrderAlternatingLaws.lean](Rubin/FirstOrderAlternatingLaws.lean) | Independence of high orbit coordinates under the finite group hypotheses and an \(S_m\)-law attaining any prescribed value in \(A_{m+1}\). |
| [FirstOrderAlternatingWidth.lean](Rubin/FirstOrderAlternatingWidth.lean) | Block-diagonal word evaluation, the batch-size bound, and the fixed-length word template under layer decomposition and padding hypotheses. |
| [FirstOrderPeriodic.lean](Rubin/FirstOrderPeriodic.lean) and [FirstOrderUniformBound.lean](Rubin/FirstOrderUniformBound.lean) | Finite-index exponent correction and the quantitative passage from \(J\) orbit-level factors to \(4Jk\) point-level factors, where \(k\) depends on the finite perfect section group. |
| [FirstOrderLocalCommutation.lean](Rubin/FirstOrderLocalCommutation.lean) | Brix–Bruce's coordinate window calculation, its change-site identity, the shift-equivariance bridge, and the finite-group obstruction from a centerless simple perfect normal subgroup. |
| [FirstOrderMarkers.lean](Rubin/FirstOrderMarkers.lean) | Nearest-marker cells, grouped slot permutations, evenness for odd-order translations, and the exact near/far residual in an independent-label skew product. |

The six-layer permutation decomposition, the geometric padding of triples, and the SFT results giving the actual sections, relative extensions, and deep-run decomposition are supplied in the paper. The parameter-free kernel definition by compactness is also a paper result.

The new files use Lean 4.35.0 and Mathlib revision
`56a005855ea17e0b0958f73ec801ae140b0a1679`. Compilation used the
AgentFormers Lean workstation.

## Lean proof status

The paper proves reconstruction from the central quotients and gives an exact spatiality corollary for finite-index subgroups of derived terms. The current Lean result is conditional. `ReconstructionAssembly.conditional_reconstruction_mixing_sft_infinite` proves that an ambient extension of a suitably marked map implements the given quotient isomorphism. Its inputs still include the marked map, transport and uniqueness of markings, and the ambient extension.

The checked modules cover finite perfect lifting, the algebraic part of relative extension, the reduction to a periodic orbit kernel, conditional identification of its permutation action, finite-type compactness, chart gluing, bounded periodic closing, periodic density, and the correction of quotient representatives. The main geometric obligations include the embedding and extension inputs for subsystem copies, the exclusion argument for extraneous finite actions, construction of the marked charts, and the controlled radius estimate that gives the ambient extension. See [Brix–Bruce, version 1](https://arxiv.org/abs/2611.30772v1), especially Sections 2–7.

## Brix–Bruce's proof

Theorem 7.11 starts with an isomorphism of finite-index subgroups of the original automorphism groups. Its conclusion includes an implementing flip conjugacy and a shift-valued character. The character and sign are unique, and the conjugacy is unique up to a power of the target shift.

| Checked module | Step in the paper | Scope |
| --- | --- | --- |
| [BrixBruceBridge.lean](Rubin/BrixBruceBridge.lean) | Theorem 7.11 | `BrixBruceBridge.conditional_existence` derives the flip and defining identity from the marked defect on the nondense sets and the extension principle of Theorem 7.1. It constructs the character and the corrected homomorphism, then proves the explicit finite-index bound before invoking the extension. |
| [BrixBruce.lean](Rubin/BrixBruce.lean) and [BrixBruceNormalization.lean](Rubin/BrixBruceNormalization.lean) | Theorem 7.11 | The exact conclusion is stated, including all three uniqueness claims. Lean derives the ambient flip and its defining identity from the normalized partial map, its finite-index range, and the quantified extension principle from Theorem 7.1. Lean also checks the shift-power, density, and fixed-implementation uniqueness steps. |
| [BrixBruceCharacter.lean](Rubin/BrixBruceCharacter.lean) | Theorem 7.11 | Given the pointwise defect from marked uniqueness, the exponent is additive by centrality and faithfulness. Two implementations differing by a shift have the same sign and character. |
| [BrixBruceFiniteIndex.lean](Rubin/BrixBruceFiniteIndex.lean) | Theorem 7.11 | A positive shift power belongs to the source group. Correcting by the character preserves the shift saturation. If the corrected homomorphism sends this source power to the signed target power, its range has index at most the original target index times the exponent. The proof exhibits the cyclic coset representatives. |
| [BrixBruceControlledWords.lean](Rubin/BrixBruceControlledWords.lean) | Lemma 7.3 | Conditional label permutations implement intersections through commutators. Literal words in fixed generators satisfy the dyadic quadratic bound, including both sides for three-cycles. The SFT sweepers and their transport properties are inputs. |
| [BrixBruceWordOmission.lean](Rubin/BrixBruceWordOmission.lean) | §7.4 | Two points of period at most \(n\) omit a common word among more than \(2n\) distinct writer words. The composition of the three local controls gives the radius estimate once the writers and the bound of Lemma 7.10 are supplied. |
| [BrixBruceFlipCounting.lean](Rubin/BrixBruceFlipCounting.lean) | Lemma 5.2 | A reversal of an odd periodic orbit has a fixed point. The half-window observation is injective on common fixed points of the reversal and the odd shift power. The asymptotic counting comparison and the Boyle–Krieger criterion remain open. |
| [BrixBruceFiberProduct.lean](Rubin/BrixBruceFiberProduct.lean), [BrixBrucePeriodicCollision.lean](Rubin/BrixBrucePeriodicCollision.lean), and [BrixBruceWindowRecoding.lean](Rubin/BrixBruceWindowRecoding.lean) | Proposition 2.9 | The fiber-product proof detects collisions on periodic points. The mixing-SFT specialization constructs the common higher-block recoding from a finite forbidden list and the centered local rule of the given sliding block code. |

The Mathlib-dependent files were checked in AgentFormers with Lean 4.35.0. `BrixBruce.lean` and its dependencies were rechecked against the full `ShiftModel.lean`. The character, word-omission, and flip-counting modules were checked with the local Lean standard library. None requires an axiom beyond Lean's standard foundations.

### Dependencies of the final proof

1. Corollary 3.9 recognizes the long periodic-orbit actions. Lemma 3.4 starts that recognition by constructing split alternating actions, using the periodic-count estimate, Boyle's relative embedding theorem, and Nasu's masking lemma. The relative ambient extension of Theorem 2.6 is a separate input to Lemma 2.11 and the stabilizer argument.
2. Theorems 4.1 and 5.7 identify equivariant orbit and subsystem markings. Theorem 6.8 constructs the marked map on points with nondense orbit and proves its uniqueness up to shift.
3. In §7.5, marked uniqueness gives the character. Multiplying the original isomorphism by the inverse shift powers produces an exact intertwiner on points with nondense orbit. The cyclic index calculation supplies the finite-index image required for Theorem 7.1.
4. Theorem 7.1 extends the map to an ambient flip conjugacy. The geometric ingredients are the parallel-edge construction and writers, the separated-configuration argument, and the radius estimate of Lemmas 7.8–7.10. Bounded periodic closing and window stabilization are already checked.
5. Theorem 7.11 compares the induced orbit bijections using Corollary 3.9. Lemma 5.2 makes their relative flip a shift power. Infinite order then identifies the sign and the character.

## Checking

The Lean sources are plain text. The Mathlib-dependent modules were checked in AgentFormers with Lean 4.35.0 and Mathlib revision `56a005855ea17e0b0958f73ec801ae140b0a1679`. The checkout contains the paper and source files. Mathlib remains in the remote checking environment.

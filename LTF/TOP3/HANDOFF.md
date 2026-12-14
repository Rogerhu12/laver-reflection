# TOP-3: full transfer, critical sequence and high sign

Owner: T3-R. Branch: `integration/TOP-3`. Assignment: T18–T29.

## Read and checked baseline

The starting revision is `c28bca64892ab7a1ceb7cb9462b22888b868ab88`.
The root README, live queue, H6 and L1 task descriptions, the exact
`SUPPLY.Output.implementationLower` consumer and workflow have been read.
The queue claim is `3489f21f64c7629bb1c2c1f7c3385faa05fc4cd2`.
This package uses only public project names and sources.

The H6 rank and table obstructions remain in force. Existing critical
sequence and atomic-transfer regressions in the concrete H6 interpretation
do not establish the required new rank and full-table construction.
The final target and the eight-input lower consumer are unchanged.

## Current declarations

`Exchange.atoms`, `away` and `binder` are in the namespace `LTF.TOP3`
(the file is `Exchange.lean`). They concern an arbitrary relation and the
same source and target assignments. The binder step retains explicit
source assignment-update and target counterexample inputs. It has no
restriction to externally standard syntax or Boolean formulas.

The target counterexample property `Counter` is not yet proved for the
common TOP-1 witnesses. It is a remaining mathematical obligation, not a
replacement completion criterion. Full-language induction will use the
same TOP-2 language and satisfaction tables at each internal width; the
target assignment must be chosen before the formula.

These initial declarations are submitted for GitHub Actions and are not
claimed checked until their exact revision passes. Compilation, complete
audit and both kernel replays use the existing default workflow.

## Active work and remaining obligations

1. Finish the full-language induction and connect the exact TOP-2 table
   declarations after their checked revision is available.
2. Construct the critical sequence on the same TOP-1 witnesses and
   discharge every set-existence and movement input.
3. Check the fixed H6 reading against the new representation and establish
   the exact high sign in the original context and at Reading.height.
4. Combine the exact inputs and check the actual lower consumer.

TOP-3 and the repository's final equivalence remain open.

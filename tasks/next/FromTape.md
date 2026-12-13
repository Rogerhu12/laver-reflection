# B4 · Import a proof from the independent checker

## Problem

Supply `LTF.I.Direct.Recode independent implementation`, the conversion needed to derive the independent reflection sentence from the implementation's reflection sentence.

## Acceptance

The sequent is in PA with empty context. Its hypotheses describe the given accepted trace, formula and instance in their actual slots. Its conclusion supplies a checked implementation translation and a proof of its output on the same closed instance. Cover arbitrary internal codes, the fixed period branch and the ordinary branch. Identify any rule that is missing by its exact premise and conclusion.

## Sources

`LTF/Integration/Compare.lean`, `LTF/I/Endpoint.lean`, `LTF/I/Translate.lean`, `LTF/B/Predicate.lean`, `LTF/B/Theory.lean`.

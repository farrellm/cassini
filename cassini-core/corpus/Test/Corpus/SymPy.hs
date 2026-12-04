-- | SymPy's adapter (DESIGN.md §7.8).
--
-- SymPy's tests are Python asserts, so its corpus is generated:
-- @corpus/tools/generate_sympy.py@, run under SymPy, holds inputs chosen
-- from @sympy/polys/tests@, each cited by its test function, and writes each
-- as a FullForm WL call with SymPy's answer as its expected output. The
-- output is vendored under @corpus/vendor/sympy/@ (BSD, D26). A case whose
-- answer SymPy writes in a normal form WL does not share is marked
-- @semantic@ in the index and compared by @Equal@. SymPy emits no WL
-- messages, so none are compared.
module Test.Corpus.SymPy (source) where

import Test.Corpus.Case (Source (..), Syntax (..), loadIndex)

-- | The corpus, under @corpus/vendor/sympy/cases@.
source :: Source
source = Source {srcName = "sympy", srcDir = "corpus/vendor/sympy/cases", srcLoad = loadIndex, srcSyntax = FullFormInputs, srcMessages = False}

-- | Gröbner bases in lex (DESIGN.md §6.1, §8.5): by Buchberger's algorithm,
-- the two ideals whose cost turns on criterion B, one row for each side of
-- its "fussy" form; and by conversion, one it does not finish.
-- @Test.Ideals@ in @cassini-slow@ checks both answers, and holds the larger
-- ideals under a timeout.
module Bench.Groebner (benchmarks) where

import Cassini.Algebra.Rational (Q)
import Cassini.Groebner (groebnerBasis)
import Cassini.Groebner.Convert (groebnerBasisByConversion)
import Cassini.Poly.Multi (Lex, Multi)
import Cassini.Poly.Multi qualified as Multi
import Test.Inputs (cyclic, katsura)
import Test.Tasty.Bench (Benchmark, bench, bgroup, env, nf)

benchmarks :: Benchmark
benchmarks =
  bgroup
    "Groebner"
    [ -- Slower without criterion B
      basis groebnerBasis "cyclic-5 in lex" "abcde" (cyclic "abcde"),
      -- Slower where criterion B ignores the sugar
      basis groebnerBasis "katsura-4 in lex" "abcde" (katsura "abcde"),
      basis groebnerBasisByConversion "katsura-5 in lex by conversion" "abcdef" (katsura "abcdef")
    ]

-- | The reduced basis of an ideal in the given variables, by the given
-- function.
basis :: (NFData b) => (Multi.Vars Char -> [Multi Char Lex Q] -> b) -> String -> [Char] -> [Multi Char Lex Q] -> Benchmark
basis solve name vs ideal = env (pure ideal) $ \fs -> bench name (nf (solve (Multi.vars vs)) fs)

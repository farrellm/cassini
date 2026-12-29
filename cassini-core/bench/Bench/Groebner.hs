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
      basis "cyclic-5 in lex" "abcde" (cyclic "abcde"),
      -- Slower where criterion B ignores the sugar
      basis "katsura-4 in lex" "abcde" (katsura "abcde"),
      env (pure (katsura "abcdef" :: [Multi Char Lex Q])) $ \fs ->
        bench "katsura-5 in lex by conversion" (nf (groebnerBasisByConversion (Multi.vars "abcdef")) fs)
    ]

-- | The reduced basis of an ideal in the given variables.
basis :: String -> [Char] -> [Multi Char Lex Q] -> Benchmark
basis name vs ideal = env (pure ideal) $ \fs -> bench name (nf (groebnerBasis (Multi.vars vs)) fs)

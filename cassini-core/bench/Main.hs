-- | The aggregate benchmark suite (DESIGN.md §8.1). Compiled with @-O2@ and
-- @-with-rtsopts=-T@, so allocation and peak memory are reported beside time.
module Main (main) where

import Bench.Core qualified
import Bench.EndToEnd qualified
import Bench.Eval qualified
import Bench.Groebner qualified
import Bench.Integrate qualified
import Bench.Pattern qualified
import Bench.Poly qualified
import Bench.Simplify qualified
import Bench.Summation qualified
import Bench.Trig qualified
import Test.Tasty.Bench (defaultMain)

main :: IO ()
main = defaultMain [Bench.Core.benchmarks, Bench.Eval.benchmarks, Bench.Pattern.benchmarks, Bench.Simplify.benchmarks, Bench.Trig.benchmarks, Bench.Poly.benchmarks, Bench.Summation.benchmarks, Bench.Integrate.benchmarks, Bench.Groebner.benchmarks, Bench.EndToEnd.benchmarks]

-- 'compareCanonical', for "Cassini.Core.Expr.Internal"'s 'Ord' instance
-- (DESIGN.md §3.5). Must agree with the module exactly.
module Cassini.Core.Order (compareCanonical) where

import {-# SOURCE #-} Cassini.Core.Expr.Internal (Expr)

compareCanonical :: Expr -> Expr -> Ordering

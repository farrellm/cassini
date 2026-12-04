-- The default rung, for "Cassini.Poly.Multi"'s 'GcdDomain' instance, which
-- must sit with the type (DESIGN.md §2.4). Must agree with the module.
module Cassini.Poly.GCD (gcdMulti) where

import Cassini.Algebra.Class (UnitNormal)
import {-# SOURCE #-} Cassini.Poly.Multi (Multi)
import Cassini.Poly.Multi.Internal (MonomialOrder)

gcdMulti :: (Ord v, MonomialOrder ord, Eq a, UnitNormal a) => Multi v ord a -> Multi v ord a -> Multi v ord a

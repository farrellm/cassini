-- The polynomial type, for "Cassini.Poly.GCD"'s boot file (DESIGN.md §2.4).
-- Must agree with the module.
module Cassini.Poly.Multi (Multi) where

type role Multi representational nominal representational

data Multi (v :: Type) (ord :: Type) (a :: Type)

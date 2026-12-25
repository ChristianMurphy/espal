/-
Copyright (c) 2026 Christian Murphy. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Murphy
-/
module

public import EspalQuery.Prepared
public import EspalQuery.Syntax
public import EspalQuery.Wire

/-!
# espal-query

Espal's query layer, on [lean-linq](https://github.com/palladin/lean-linq)'s query core. A
lean-linq query is prepared for Postgres once, and each request fills its parameters.
-/

module

import EspalCore
meta import EspalCore

/-!
Tests for `Tenant`. A tenant is never empty, and its statement sets `espal.tenant` for one
transaction. `postgres-test` checks the setting against a row-level security policy.
-/

open Espal

namespace TenantTests

#guard (Tenant.ofString? "acme").map (·.id) == some "acme"

/-! Postgres reads the setting as the empty text after a transaction, so the empty text names no
tenant. A space is a tenant like any other text. -/

#guard (Tenant.ofString? "").isNone

#guard (Tenant.ofString? " ").isSome

def acme : Tenant :=
  ⟨"acme", by decide⟩

#guard acme != ⟨"globex", by decide⟩

/-! The tenant travels as a parameter, and the third argument keeps the setting to the
transaction. -/

#guard acme.statement == ⟨"select set_config('espal.tenant', $1, true)", #["acme"]⟩

#guard acme.statement.sql == s!"select set_config('{Tenant.setting}', $1, true)"

end TenantTests

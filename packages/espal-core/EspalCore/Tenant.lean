/-
Copyright (c) 2026 Christian Murphy. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Murphy
-/
module

public import EspalCore.Effect

/-!
# Tenants

A `Tenant` names whose rows a request may touch. A database client that runs a request for a
tenant sends `Tenant.statement` first in each transaction. A row-level security policy then
compares a row's tenant with the setting:

```sql
create policy notes_tenant on notes
  using (tenant = current_setting('espal.tenant', true))
  with check (tenant = current_setting('espal.tenant', true))
```

The setting lasts for one transaction. Requests share a session, so a setting that lasted longer
would apply one request's tenant to another's statements. After a transaction, Postgres reads
the setting as the empty text, which is why a `Tenant` is never empty. A request with no tenant
sends no setting, and the policy shows it no rows.

Postgres skips every policy for a superuser and for a role with `bypassrls`. It also skips them
for the table's owner unless the table has `force row level security`. Connect as a role that
is none of these.
-/

@[expose] public section

namespace Espal

/-- Whose rows a request may touch. -/
structure Tenant where
  /-- The tenant's identifier, as the policy compares it. -/
  id : String
  /-- The identifier isn't empty, so it differs from a session's value after a transaction. -/
  nonempty : id ≠ ""
  deriving Repr

instance : DecidableEq Tenant := fun a b =>
  if h : a.id = b.id then
    isTrue
      (match a, b, h with
      | ⟨_, _⟩, ⟨_, _⟩, rfl => rfl)
  else isFalse fun e => h (e ▸ rfl)

/-- The tenant that `id` names, or `none` for the empty text. -/
def Tenant.ofString? (id : String) : Option Tenant :=
  if nonempty : id ≠ "" then some ⟨id, nonempty⟩ else none

/-- The setting that holds the tenant, which a policy reads with `current_setting`. -/
def Tenant.setting : String :=
  "espal.tenant"

/-- Sets the tenant for the transaction it runs in. A client sends it before the statements of a
request for this tenant. -/
def Tenant.statement (tenant : Tenant) : Statement :=
  ⟨"select set_config('espal.tenant', $1, true)", #[tenant.id]⟩

end Espal

# The tenant setting in espal-postgres, 5 December 2026

These runs compare `espal-postgres` with and without a tenant. With one, each query runs in a transaction that begins with `select set_config('espal.tenant', $1, true)`. The setting and the query travel before one sync, and that path sends each SQL text unprepared. Without a tenant, each session prepares the query once, as the [earlier runs](../2026-11-23-cloud-4vcpu/README.md) measured.

## Setup

The runs used a shared 4-vCPU cloud VM, an Intel Xeon at 2.30 GHz with 15 GB of memory. Postgres 16.15 ran pinned to CPU 2 with its default settings. Each client ran pinned to CPUs 0 and 1. The `world` table held 10,000 rows and had no row-level security policy, and each query looked one row up by primary key. So the runs measure the setting and the unprepared path, and leave out the cost of a policy.

The client is `lake exe postgres-bench` in `tests/`, on Lean 4.36.0, through the pool's read-only sessions with the default time limit.

`run.py` ran five sets of five-second runs. Each set ran both variants in every shape, in an order that alternated between sets, since a shared VM drifts. It also read how busy CPU 2 was during each run, which is Postgres's CPU time. `raw/` holds each set and `raw/summary.txt`.

## Queries per second

Each cell gives the median of five sets, with the range in brackets.

| Variant | One query in flight | One connection, 256 in flight | Four connections, 256 in flight |
|---|---|---|---|
| No tenant | 7,994 (7,819 to 8,190) | 21,651 (21,030 to 22,369) | 49,627 (43,081 to 52,707) |
| Tenant | 5,702 (5,093 to 6,556) | 20,620 (20,591 to 22,640) | 37,981 (36,309 to 38,899) |

Within each set, the tenant variant reached this share of the other's rate.

| Shape | Lowest | Highest |
|---|---|---|
| One query in flight | 64% | 80% |
| One connection, 256 in flight | 94% | 101% |
| Four connections, 256 in flight | 74% | 88% |

## CPU per query

Each cell gives the median client CPU, then the median Postgres CPU.

| Variant | One query in flight | One connection, 256 in flight | Four connections, 256 in flight |
|---|---|---|---|
| No tenant | 124.2 µs, 32.4 µs | 67.1 µs, 17.5 µs | 38.4 µs, 16.7 µs |
| Tenant | 153.4 µs, 75.1 µs | 74.3 µs, 34.3 µs | 47.8 µs, 25.5 µs |

These set the client's cost beside the 360 µs that Std.Http spends on a request in the [HTTP spike](../../http/2026-10-18-cloud-4vcpu/README.md).

## What the numbers say

- **Four connections.** Postgres spends 25.5 µs of CPU on a query for a tenant, up from 16.7 µs. Its one core was 97 to 99 percent busy with a tenant, so Postgres sets the rate, which falls by 12 to 26 percent.
- **One query in flight.** Each query waits on Postgres, whose CPU per query more than doubles. The rate falls by 20 to 36 percent.
- **One connection with 256 in flight.** The connection's reader task limits this shape with or without a tenant, and the rates are within 6 percent of each other.

## What follows

Postgres parses and plans both texts on every query for a tenant. Preparing the setting and the query once per session, as single statements are today, is the next thing to try. These runs don't separate the cost of the second statement from the cost of parsing.
